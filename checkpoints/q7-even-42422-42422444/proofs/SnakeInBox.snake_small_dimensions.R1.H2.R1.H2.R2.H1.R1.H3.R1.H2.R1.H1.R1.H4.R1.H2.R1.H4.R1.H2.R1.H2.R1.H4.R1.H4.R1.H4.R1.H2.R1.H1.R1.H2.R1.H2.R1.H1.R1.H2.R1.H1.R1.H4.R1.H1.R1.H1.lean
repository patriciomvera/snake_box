import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1
import Mathlib
namespace Q7.Orbit333356
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem balance (w : List Nat) (bounds : ∀ x ∈ w, x < 64)
    (pairs : paired w) : 2 * w.countP odd6 = w.length := by
  match w with
  | [] => simp
  | [_] => exact False.elim pairs
  | x :: y :: xs =>
    have ih := balance xs (fun z hz => bounds z (by simp [hz])) pairs.2
    have f := flip x y (bounds x (by simp)) pairs.1
    cases ex : odd6 x <;> cases ey : odd6 y <;>
      simp [ex,ey] at f ⊢ <;> omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
-- true indexes odd holes (the two even ports).
def fstPort (b : Bool) : Nat := if b then 0 else 31
def sndPort (b : Bool) : Nat := if b then 48 else 47
def common (b : Bool) : List Nat := if b then [16,32] else [15,63]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [23,27,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [39,43,45,46]
def region (b : Bool) := common b ++ exclL b ++ exclR b
def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
def outside (b : Bool) := (columns b).filter (fun x => !(region b).contains x)
def missing (w l : List Nat) := (l.filter (fun x => !w.contains x)).length

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem balanceBoth (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w) (b : Bool) : missing w (columns b) = 8 := by
  have no : (columns b).Nodup := List.nodup_range.sublist List.filter_sublist
  have bal := balance w bounds pairs
  have cnt : w.countP (fun x => odd6 x == b) = 24 := by
    have splitCount (l : List Nat) :
        l.countP odd6 + l.countP (fun x => !odd6 x) = l.length := by
      induction l with
      | nil => simp
      | cons x xs ih => cases e : odd6 x <;> simp [e] <;> omega
    have := splitCount w
    cases b
    · simp; change w.countP (fun x => !odd6 x) = 24; omega
    · simp; change w.countP odd6 = 24; omega
  have eq : ((columns b).filter w.contains).length = w.countP (fun x => odd6 x == b) := by
    rw [List.countP_eq_length_filter]
    apply Nat.le_antisymm
    · apply List.Nodup.length_le_of_subset (no.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem] at hx ⊢
      exact ⟨hx.2,hx.1.2⟩
    · apply List.Nodup.length_le_of_subset (nd.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem,List.mem_range] at hx ⊢
      exact ⟨⟨bounds x hx.1,hx.2⟩,hx.1⟩
  have part := partition (columns b) w (fun _ => true)
  have trivialFilter (l : List Nat) : l.filter (fun _ => true) = l := by
    induction l with
    | nil => rfl
    | cons x xs ih => simp [ih]
  simp only [List.countP_eq_length_filter, trivialFilter] at part
  have total : (columns b).length = 32 := by cases b <;> decide
  unfold missing
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem missing_append (w a b : List Nat) :
    missing w (a++b) = missing w a + missing w b := by simp [missing,List.filter_append]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem demand (w ns : List Nat) (x : Nat) (nsOk : ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y)
    (degree : w.countP (adjacent x) ≤ 2) : 4 ≤ missing w ns := by
  have part := partition ns w (adjacent x)
  have all (l : List Nat) (h : ∀ y ∈ l, adjacent x y) : l.countP (adjacent x) = l.length := by
    induction l with
    | nil => rfl
    | cons y ys ih =>
      simp [h y (by simp),ih (fun z hz => h z (by simp [hz]))]
  have sub := subsetCount ns w (adjacent x) nsOk.1
  rw [all ns nsOk.2.2,all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1),
    all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at part
  rw [all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at sub
  unfold missing; omega

-- A reusable local statement. The two lists of six distinct neighbors
-- certify the decomposition directly, without choosing a cube isometry.
def neighborhood (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y
instance (x ns) : Decidable (neighborhood x ns) := by unfold neighborhood; infer_instance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem exclusive_demand (w : List Nat) (x y : Nat) (shared left right : List Nat)
    (nx : neighborhood x (shared ++ left)) (ny : neighborhood y (shared ++ right))
    (dx : w.countP (adjacent x) ≤ 2) (dy : w.countP (adjacent y) ≤ 2) :
    4 - missing w shared ≤ missing w left ∧
    4 - missing w shared ≤ missing w right := by
  have a := demand w _ x nx dx
  have c := demand w _ y ny dy
  rw [missing_append] at a c
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pair_geometry (b : Bool) :
    odd6 (fstPort b) = odd6 (sndPort b) ∧
    (List.range 6).countP (fstPort b ^^^ sndPort b).testBit = 2 ∧
    (common b).length = 2 ∧ (exclL b).length = 4 ∧ (exclR b).length = 4 ∧
    (region b).Nodup ∧
    neighborhood (fstPort b) (common b ++ exclL b) ∧
    neighborhood (sndPort b) (common b ++ exclR b) := by
  cases b <;> decide

structure PoolCut (w : List Nat) (b : Bool) : Prop where
  eight : missing w (columns b) = 8
  left : 4 - missing w (common b) ≤ missing w (exclL b)
  right : 4 - missing w (common b) ≤ missing w (exclR b)
  outer : missing w (outside b) ≤ missing w (common b)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,31,47,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs b
  obtain ⟨_,_,_,_,_,_,nx,ny⟩ := pair_geometry b
  obtain ⟨dl,dr⟩ := exclusive_demand w _ _ _ _ _ nx ny
    (degree _ (by cases b <;> decide)) (degree _ (by cases b <;> decide))
  have sub : region b ++ outside b ⊆ columns b := by cases b <;> decide
  have nod : (region b ++ outside b).Nodup := by cases b <;> decide
  have bound : missing w (region b ++ outside b) ≤ missing w (columns b) := by
    apply List.Nodup.length_le_of_subset (nod.sublist List.filter_sublist)
    intro x hx
    obtain ⟨m,u⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub m,u⟩
  simp only [region,missing_append] at bound
  exact ⟨eight,dl,dr,by omega⟩
end Q7.Orbit333356
namespace Q7.Orbit333356
abbrev Path := Fin 52 → Bool × Fin 64
abbrev pack (x : Fin 64) := x.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_lt (x : Fin 64) : pack x < 64 := x.isLt
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_injective : Function.Injective pack := fun _ _ e => Fin.ext e
abbrev col (p : Path) (i : Fin 52) := pack (p i).2
abbrev Good (p : Path) := Function.Injective p ∧ ∀ i j,
  ((p i).1=(p j).1 ∧ adjacent (col p i) (col p j)) ∨ ((p i).1≠(p j).1 ∧ (p i).2=(p j).2) ↔
  i.val+1=j.val ∨ j.val+1=i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adj_pack (x y : Fin 64) : adjacent (pack x) (pack y) ↔ adjacent (pack x) (pack y) := Iff.rfl
def Ports (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47) :=
  [col p ⟨a,by omega⟩,col p ⟨a+1+b+1,by omega⟩,
   col p ⟨a+1+b+1+c,by omega⟩,col p ⟨a+1+b+1+c+1+d+1,by omega⟩]

def side (p : Path) (k l m n : Nat) (i : Nat) :=
  if i ≤ k ∨ (l < i ∧ i ≤ m) ∨ n < i then (p 0).1 else !(p 0).1


def Shape (p : Path) (a b c d e : Nat) :=
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sides (p : Path) (a b c d e : Nat) (_ : a+b+c+d+e=47) (sh : Shape p a b c d e) :
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val := sh
structure Cuts where
  k : Nat
  l : Nat
  m : Nat
  n : Nat
  kl : k+1 < l
  lm : l+1 < m
  mn : m+1 < n
  hi : n < 51

def Cuts.cross (t : Cuts) (i : Nat) := i=t.k ∨ i=t.l ∨ i=t.m ∨ i=t.n
def Cuts.rank (t : Cuts) (i : Nat) :=
  if i ≤ t.k then i else if i ≤ t.l then i-1 else if i ≤ t.m then i-2 else if i ≤ t.n then i-3 else i-4

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem step (t : Cuts) (p : Path) (ord : Good p)
    (sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val)
    (i j : Fin 52) (ij : i.val+1=j.val) :
    (t.cross i.val ∧ t.rank i.val = t.rank j.val ∧ col p i = col p j ∧ (p i).1 ≠ (p j).1) ∨
    (¬t.cross i.val ∧ t.rank i.val + 1 = t.rank j.val ∧ adjacent (col p i) (col p j)) := by
  have a := t.kl
  have b := t.lm
  have c := t.mn
  have dh : (p i).1 ≠ (p j).1 ↔ t.cross i.val := by
    rw [sh,sh]
    unfold side Cuts.cross
    split <;> split <;> simp <;> omega
  rcases (ord.2 i j).mpr (Or.inl ij) with h | h
  · have nc := mt dh.mpr (fun z => z h.1)
    refine Or.inr ⟨nc,?_,(adj_pack _ _).mpr h.2⟩
    unfold Cuts.cross at nc
    unfold Cuts.rank
    repeat' first | omega | split
  · have cr := dh.mp h.1
    refine Or.inl ⟨cr,?_,congrArg pack h.2,h.1⟩
    unfold Cuts.cross at cr
    unfold Cuts.rank
    repeat' first | omega | split

def Cuts.pick (t : Cuts) (i : Fin 48) : Fin 52 :=
  ⟨if i.val ≤ t.k then i.val else if i.val+1 ≤ t.l then i.val+1 else
    if i.val+2 ≤ t.m then i.val+2 else if i.val+3 ≤ t.n then i.val+3 else i.val+4,
    by repeat' first | omega | split⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.right (t : Cuts) (i : Fin 48) : t.rank (t.pick i) = i.val := by
  unfold pick rank
  simp only
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.bound (t : Cuts) (i : Fin 52) : t.rank i.val < 48 := by
  have := t.kl; have := t.lm; have := t.mn; have := t.hi
  unfold rank
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.fiber (t : Cuts) (i j : Fin 52) (le : i.val < j.val) :
    t.rank i.val = t.rank j.val → i.val+1=j.val := by
  have := t.kl; have := t.lm; have := t.mn
  unfold rank
  repeat' first | omega | split | intro

structure Trace (t : Cuts) (p : Path) : Prop where
  ord : Good p
  sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val

variable {t : Cuts} {p : Path}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.same (h : Trace t p) (i j : Fin 52) :
    col p i = col p j ↔ t.rank i.val = t.rank j.val := by
  have f : ∀ u v : Fin 52, u.val + 1 = v.val →
      (col p u = col p v ↔ t.rank u.val = t.rank v.val) := by
    intro u v uv
    rcases step t p h.ord h.sh u v uv with a|a
    · exact iff_of_true a.2.2.1 a.2.1
    · have ne : col p u ≠ col p v := by
        intro eq
        have ad := a.2.2
        rw [eq, adjacent,Nat.xor_self] at ad
        contradiction
      exact iff_of_false ne (by have := a.2.1; omega)
  constructor
  · intro eq
    by_cases s : (p i).1 = (p j).1
    · rw [h.ord.1 (Prod.ext s (pack_injective eq))]
    rcases (h.ord.2 i j).mp (Or.inr ⟨s,pack_injective eq⟩) with a|a
    · exact (f i j a).mp eq
    · exact ((f j i a).mp eq.symm).symm
  · intro e
    by_cases l : i.val < j.val
    · exact (f i j (t.fiber i j l e)).mpr e
    by_cases g : j.val < i.val
    · exact ((f j i (t.fiber j i g e.symm)).mpr e.symm).symm
    rw [show i=j from Fin.ext (by omega)]

def walk (t : Cuts) (p : Path) := List.ofFn fun i : Fin 48 => col p (t.pick i)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.mem (h : Trace t p) (x : Nat) : x ∈ walk t p ↔ ∃ i, col p i = x := by
  rw [walk,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩; exact ⟨_,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨⟨_,t.bound i⟩,(h.same _ _).mpr (t.right _)⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.nd (h : Trace t p) : (walk t p).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt eq
  simp only [walk,List.getElem_ofFn] at eq
  have e := (h.same _ _).mp eq
  rw [t.right,t.right] at e
  exact Nat.ne_of_lt lt e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem paired_fn {n : Nat} (f : Fin n → Nat) (even : n%2 = 0)
    (adj : ∀ i j, i.val+1=j.val → adjacent (f i) (f j)) : paired (List.ofFn f) := by
  match n with
  | 0 => simp [paired]
  | 1 => omega
  | n+2 =>
    rw [List.ofFn_succ,List.ofFn_succ,paired]
    exact ⟨adj 0 (Fin.succ 0) rfl,paired_fn _ (by omega) (fun i j e =>
      adj i.succ.succ j.succ.succ (by simp; omega))⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.pairs (h : Trace t p) : paired (walk t p) := by
  apply paired_fn _ (by decide)
  intro i j ij
  have r := t.right j
  have pos : 0 < (t.pick j).val := by
    apply Classical.byContradiction; intro e
    rw [show (t.pick j).val=0 by omega] at r
    simp [Cuts.rank] at r
    omega
  let v : Fin 52 := ⟨(t.pick j).val - 1,by omega⟩
  have ev : v.val+1=(t.pick j).val := by simp [v]; omega
  rcases step t p h.ord h.sh v (t.pick j) ev with a|a
  · have ne : (t.pick j).val ≠ 0 := by omega
    have pick_first : ∀ u : Fin 52, t.rank u.val = j.val → (t.pick j).val ≤ u.val := by
      intro u
      unfold Cuts.rank Cuts.pick
      simp only
      repeat' first | omega | split | intro
    have := pick_first v (a.2.1.trans r)
    omega
  · have eq := (h.same v (t.pick i)).mpr (by rw [t.right]; have := a.2.1; omega)
    rw [← eq]
    exact a.2.2

def Double (p : Path) (x : Nat) := ∃ i j : Fin 52, i.val+1=j.val ∧
  col p i = x ∧ col p j = x ∧ (p i).1 ≠ (p j).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.doubled (h : Trace t p) (i : Fin 52) (cr : t.cross i.val) : Double p (col p i) := by
  have b : i.val < 51 := by
    have := t.kl; have := t.lm; have := t.mn; have := t.hi
    unfold Cuts.cross at cr
    omega
  let j : Fin 52 := ⟨i.val+1,by omega⟩
  rcases step t p h.ord h.sh i j rfl with a|a
  · exact ⟨i,j,rfl,rfl,a.2.2.1.symm,a.2.2.2⟩
  · exact (a.1 cr).elim

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.degree (h : Trace t p) (x : Nat) (dbl : Double p x) :
    (walk t p).countP (adjacent x) ≤ 2 := by
  obtain ⟨i,j,ij,ci,cj,ne⟩ := dbl
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(j.val+1)%52,by omega⟩
  rw [List.countP_eq_length_filter]
  suffices sub : (walk t p).filter (adjacent x) ⊆ [col p l,col p r] from
    (h.nd.sublist List.filter_sublist).length_le_of_subset sub
  intro y mem
  obtain ⟨m,a⟩ := List.mem_filter.mp mem
  obtain ⟨v,rfl⟩ := (h.mem y).mp m
  have sep : col p v ≠ x := by
    intro eq
    rw [eq,adjacent,Nat.xor_self] at a
    contradiction
  have vi : v ≠ i := fun e => sep (e ▸ ci)
  have vj : v ≠ j := fun e => sep (e ▸ cj)
  have close : ∀ u, col p u = x → (p u).1 = (p v).1 →
      u.val+1=v.val ∨ v.val+1=u.val := by
    intro u c s
    rw [← c] at a
    exact (h.ord.2 u v).mp (Or.inl ⟨s,(adj_pack _ _).mp a⟩)
  by_cases si : (p i).1 = (p v).1
  · have := close i ci si
    have eq : v = l := Fin.ext (by simp [l]; omega)
    exact List.mem_cons.mpr (Or.inl (congrArg (col p) eq))
  · have sj : (p j).1 = (p v).1 := by
      cases e : (p i).1 <;> cases f : (p j).1 <;> cases g : (p v).1 <;> simp_all
    have := close j cj sj
    have eq : v = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show j.val+1<52 by omega)]; omega)
    simp [eq]

def cutsOf (a b c d e : Nat) (len : a+b+c+d+e=47) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) :
    Cuts := ⟨a,a+b+1,a+b+c+2,a+b+c+d+3,by omega,by omega,by omega,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem port_double {a b c d e : Nat} {len : a+b+c+d+e=47} {hb : 2≤b} {hc : 2≤c} {hd : 2≤d}
    (h : Trace (cutsOf a b c d e len hb hc hd) p) (x : Nat)
    (hx : x ∈ Ports p a b c d e len) : Double p x := by
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false] at hx
  have after : ∀ i : Fin 52, i.val = a+1+b+1 ∨ i.val = a+1+b+1+c+1+d+1 → Double p (col p i) := by
    intro i e1
    let j : Fin 52 := ⟨i.val-1,by omega⟩
    have cr : (cutsOf a b c d e len hb hc hd).cross j.val := by
      simp only [Cuts.cross,cutsOf,j]
      rcases e1 with e1|e1
      · right; left; omega
      · right; right; right; omega
    rcases step _ _ h.ord h.sh j i (by simp [j]; omega) with g|g
    · rw [← g.2.2.1]; exact h.doubled j cr
    · exact (g.1 cr).elim
  rcases hx with rfl|rfl|rfl|rfl
  · exact h.doubled _ (Or.inl rfl)
  · exact after _ (Or.inl rfl)
  · apply h.doubled; right; right; left; simp [cutsOf]; omega
  · exact after _ (Or.inr rfl)

end Q7.Orbit333356
namespace Cert333356
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

def pos (i : Nat) := 2^(2*i)
def neg (i : Nat) := 2^(2*i+1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem resolve (f : Nat → Bool) (a b i : Nat) (u : Valid f a) (v : Valid f b) :
    Valid f ((a ^^^ pos i) ||| (b ^^^ neg i)) := by
  obtain ⟨x,hx,ex⟩ := u
  obtain ⟨y,hy,ey⟩ := v
  by_cases h : 2*i=x
  · by_cases g : 2*i+1=y
    · subst x y
      rw [show 2*i/2=i by omega,show 2*i%2=0 by omega] at ex
      rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega] at ey
      simp_all
    · exact ⟨y,by simp [Nat.testBit_or,Nat.testBit_xor,neg,g,hy],ey⟩
  · exact ⟨x,by simp [Nat.testBit_or,Nat.testBit_xor,pos,h,hx],ex⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem empty (f : Nat → Bool) (h : Valid f 0) : False := by
  obtain ⟨k,hk,_⟩ := h
  simp at hk
end Cert333356
namespace Cert333356
open Q7.Orbit333356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,31,47,48]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

structure Model (f : Assignment) : Prop where
  port : ∀ x s, x ∈ ports → s < 2 → f (slot x s) = true
  sep : ∀ x, x < 64 → x ∉ ports → f (slot x 0) = true → f (slot x 1) = true → False
  upper : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 2 else 3) → f (slot x s) = true →
    (∀ y ∈ ns, f (slot y s) = true) → False
  lower : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 6 else 5) → f (slot x s) = true →
    (s = 0 ∧ f (endpoint x) = true) ∨ ∃ y ∈ ns, f (slot y s) = true
  bit : ∀ x i, x < 64 → i < 6 → f (endpoint x) = true → f (digit x i) = true
  conflict : ∀ k, k < 12 → f (193+2*k) = true → f (194+2*k) = true → False
  limit : ∀ b xs cs, xs.Nodup → cs.Nodup → xs ⊆ outside b → cs ⊆ common b →
    xs.length + cs.length = 3 → (∀ y ∈ cs, present f y) → ∃ x ∈ xs, present f x

def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

namespace Model
variable {f : Assignment} (m : Model f)
include m
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pinC (x s : Nat) (h : x ∈ ports ∧ s < 2) : Valid f (pos (slot x s)) :=
  posOk (m.port x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sepC (x : Nat) (h : x < 64 ∧ x ∉ ports) : Valid f (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : f (slot x 0)
  · exact right (negOk (m.sep x h.1 h.2 a))
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem upC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 2 else 3)) :
    Valid f (neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · apply right
    apply Classical.byContradiction
    intro no
    apply m.upper x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a
    intro y hy
    exact Classical.byContradiction (fun ne => no (anyOk (g:=fun z => neg (slot z s)) hy (negOk ne)))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem lowC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 6 else 5)) :
    Valid f (neg (slot x s) ||| (if s = 0 then pos (endpoint x) else 0) |||
      lits (fun y => pos (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · rcases m.lower x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a with ⟨rfl,b⟩|⟨y,hy,b⟩
    · exact left (right (posOk b))
    · exact right (anyOk (g:=fun z => pos (slot z s)) hy (posOk b))
  exact left (left (negOk a))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bitC (x i : Nat) (h : x < 64 ∧ i < 6) : Valid f (neg (endpoint x) ||| pos (digit x i)) := by
  by_cases a : f (endpoint x)
  · exact right (posOk (m.bit x i h.1 h.2 a))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem conC (k : Nat) (h : k < 12) : Valid f (neg (193+2*k) ||| neg (194+2*k)) := by
  by_cases a : f (193+2*k)
  · exact right (negOk (m.conflict k h a))
  exact left (negOk a)
def both (x : Nat) := pos (slot x 0) ||| pos (slot x 1)
def regionList (b : Bool) : List Nat :=
  if b then [7,11,13,14,19,21,22,25,26,28,35,37,38,41,42,44,55,59,61,62]
  else [3,5,6,9,10,12,17,18,20,24,33,34,36,40,51,53,54,57,58,60]
def which (s t x : Nat) := if x = 16 ∨ x = 15 then s else t
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem poolC (b : Bool) (xs cs : List Nat) (s t : Nat)
    (h : xs.Nodup ∧ cs.Nodup ∧ xs ⊆ regionList b ∧ cs ⊆ common b ∧
      xs.length + cs.length = 3 ∧ s<2 ∧ t<2) :
    Valid f (lits both xs ||| lits (fun y => neg (slot y (which s t y))) cs) := by
  obtain ⟨nx,nc,xo,cc,len,hs,ht⟩ := h
  have sub : regionList b ⊆ outside b := by cases b <;> decide
  by_cases a : ∀ y ∈ cs, f (slot y (which s t y)) = true
  · have pc : ∀ y ∈ cs, present f y := by
      intro y hy
      have e := a y hy
      have dy : which s t y < 2 := by unfold which; split <;> assumption
      rcases (show which s t y = 0 ∨ which s t y = 1 by omega) with g|g
      · rw [g] at e; exact Or.inl e
      · rw [g] at e; exact Or.inr e
    obtain ⟨x,hx,p⟩ := m.limit b xs cs nx nc (fun _ h => sub (xo h)) cc len pc
    apply left
    apply anyOk hx
    exact p.elim (fun u => left (posOk u)) (fun u => right (posOk u))
  · apply right
    apply Classical.byContradiction
    intro no
    apply a
    intro y hy
    exact Classical.byContradiction (fun ne =>
      no (anyOk (g:=fun z => neg (slot z (which s t z))) hy (negOk ne)))
end Model
end Cert333356
namespace Q7.Orbit333356
open Cert333356
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

structure Physical (t : Cuts) (p : Path) : Prop extends Trace t p where
  dbl : ∀ x ∈ ports, Double p x
  only : ∀ i : Fin 52, t.cross i.val → col p i ∈ ports

variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physical {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : Ports p a b c d e len = ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x (portsEq.symm ▸ hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  rw [←portsEq]
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.endLayer (h : Physical t p) : layer p 51 = 0 := by
  have e := h.sh 51
  rw [side,if_pos (by right; right; exact t.hi)] at e
  exact if_pos e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.both (h : Physical t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
    Seen p x s := by
  obtain ⟨i,j,_,a,b,c⟩ := h.dbl x hx
  have ne := mt (layer_eq p i j).mp c
  have := layer_lt p i
  have := layer_lt p j
  by_cases g : layer p i = s
  · exact ⟨i,a,g⟩
  exact ⟨j,b,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.sameCol (h : Physical t p) (i j : Fin 52) (eq : col p i = col p j) (ne : i ≠ j) :
    col p i ∈ ports := by
  have dif : (p i).1 ≠ (p j).1 := fun e => ne (h.ord.1 (Prod.ext e (pack_injective eq)))
  have cross : ∀ u v : Fin 52, u.val+1=v.val → col p u = col p v → col p u ∈ ports := by
    intro u v uv e
    rcases step _ _ h.ord h.sh u v uv with g|g
    · exact h.only u g.1
    · have := (h.toTrace.same u v).mp e
      have := g.2.1
      omega
  rcases (h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective eq⟩) with a|a
  · exact cross i j a eq
  · rw [eq]; exact cross j i a eq.symm

def color (p : Path) (i : Fin 52) : Bool := odd6 (col p i) != (p i).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flipSix (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.opp (h : Physical t p) : odd6 (col p 0) ≠ odd6 (col p 51) := by
  have flip : ∀ i j : Fin 52, i.val+1=j.val → color p j = !(color p i) := by
    intro i j ij
    unfold color
    rcases (h.ord.2 i j).mpr (Or.inl ij) with ⟨s,a⟩|⟨s,a⟩
    · have e := flipSix _ _ (col_lt p i) ((adj_pack _ _).mpr a)
      rw [s]
      revert e
      change (odd6 (col p i) != odd6 (col p j)) = true → _
      cases odd6 (col p i) <;> cases odd6 (col p j) <;> cases (p j).1 <;> decide
    · rw [show col p i = col p j from congrArg pack a,Bool.eq_not_of_ne s]
      cases odd6 (col p j) <;> cases (p j).1 <;> decide
  have parity : ∀ n (hn : n < 52), color p ⟨n,hn⟩ =
      if n%2=0 then color p 0 else !(color p 0) := by
    intro n
    induction n with
    | zero => intro; rfl
    | succ n ih =>
      intro hn
      rw [flip ⟨n,by omega⟩ ⟨n+1,hn⟩ rfl,ih]
      split <;> split <;> first | omega | simp
  have e : color p 51 = !(color p 0) := parity 51 (by decide)
  have s : (p 51).1 = (p 0).1 := (layer_eq p 51 0).mp (by rw [h.endLayer];simp [layer])
  intro eq
  unfold color at e
  rw [eq,s] at e
  exact (Bool.not_eq_self _).mp e.symm

open scoped Classical
noncomputable def assign (p : Path) (n : Nat) : Bool := by
  classical
  exact decide (if n ≤ 128 then Seen p ((n-1)%64) ((n-1)/64)
                else if n ≤ 192 then EndAt p (n-129)
                else ∃ x i, EndAt p x ∧ i < 6 ∧ digit x i = n)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,if_pos (by omega),show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem atEnd {x : Nat} (hx : x < 64) : assign p (endpoint x) = true ↔ EndAt p x := by
  unfold assign endpoint
  rw [decide_eq_true_eq,if_neg (by omega),if_pos (by omega),show 129+x-129=x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bits {x i : Nat} (hx : x < 64) (hi : i < 6) (a : assign p (endpoint x) = true) :
    assign p (digit x i) = true := by
  have lo : 192 < digit x i := by unfold digit; omega
  unfold assign
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)]
  exact ⟨x,i,(atEnd hx).mp a,hi,rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.conflict (h : Physical t p) (k : Nat) (_ : k < 12)
    (a : assign p (193+2*k) = true) (b : assign p (194+2*k) = true) : False := by
  unfold assign at a b
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)] at a b
  obtain ⟨x,i,ex,hi,dx⟩ := a
  obtain ⟨y,j,ey,hj,dy⟩ := b
  unfold digit at dx dy
  have eq : odd6 x = odd6 y ∧ i = j := by
    cases px : odd6 x <;> cases py : odd6 y <;>
      cases bx : x.testBit i <;> cases byy : y.testBit j <;>
      simp only [px,py,bx,byy,Bool.toNat_false,Bool.toNat_true] at dx dy <;> simp <;> omega
  have xy : x = y := by
    have neq := h.opp
    rcases ex with rfl|rfl <;> rcases ey with rfl|rfl <;> first | rfl | exact (neq eq.1).elim | exact (neq eq.1.symm).elim
  rw [xy,eq.2] at dx
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.present_iff (h : Physical t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ walk t p := by
  rw [present, cell hx (by decide),cell hx (by decide), h.toTrace.mem]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adjBound {x y : Nat} (bx : x < 64) (a : adjacent x y) : y < 64 := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => decide ((i.val ^^^ k) < 64)) = true := by decide
  have g := List.all_eq_true.mp (all ⟨x,bx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp [← Nat.xor_assoc] at g
  exact g

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.upper (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 2 else 3)
    (a : assign p (slot x s)) (all : ∀ y ∈ ns, assign p (slot y s) = true) : False := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have close : ∀ j : Fin 52, (i.val+1=j.val ∨ j.val+1=i.val) →
      col p j ∈ [col p l,col p r] := by
    intro j e
    rcases e with e|e
    · have g : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)]; omega)
      simp [g]
    · have g : j=l := Fin.ext (by simp [l]; omega)
      simp [g]
  have sub : ns ⊆ [col p l,col p r] := by
    intro y hy
    have adj := n.2 y hy
    obtain ⟨j,cj,lj⟩ := (cell (adjBound bx adj) bs).mp (all y hy)
    rw [← ci,← cj] at adj
    rw [← cj]
    exact close j ((h.ord.2 i j).mp (Or.inl ⟨(layer_eq p i j).mp (li.trans lj.symm),
      (adj_pack _ _).mp adj⟩))
  split at sz
  · rename_i hit
    have hp : x ∈ ports := List.contains_iff_mem.mp hit
    have xx : x ∉ ns := by
      intro hx
      have ad := n.2 x hx
      rw [adjacent,Nat.xor_self] at ad; contradiction
    have ox : x ∈ [col p l,col p r] := by
      obtain ⟨j,cj,lj⟩ := h.both x (1-s) hp (by omega)
      have dif : (p i).1 ≠ (p j).1 := by
        intro e
        have := (layer_eq p i j).mpr e
        omega
      rw [← cj]
      exact close j ((h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective (ci.trans cj.symm)⟩))
    have b := (List.nodup_cons.mpr ⟨xx,n.1⟩).length_le_of_subset (List.cons_subset.mpr ⟨ox,sub⟩)
    simp [sz] at b
  · have b := n.1.length_le_of_subset sub
    simp [sz] at b

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.lower (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 6 else 5)
    (a : assign p (slot x s)) :
    (s = 0 ∧ assign p (endpoint x) = true) ∨ ∃ y ∈ ns, assign p (slot y s) = true := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  by_cases lo : i = 0
  · subst i
    exact Or.inl ⟨by simpa [layer] using li.symm,(atEnd bx).mpr (Or.inl ci)⟩
  by_cases hi : i = 51
  · subst i
    exact Or.inl ⟨li.symm.trans h.endLayer,(atEnd bx).mpr (Or.inr ci)⟩
  right
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨i.val+1,by omega⟩
  have le : l.val+1=i.val := by simp [l]; omega
  have re : i.val+1=r.val := rfl
  have lr : col p l ≠ col p r := by
    intro eq
    have := t.fiber l r (by omega) ((h.toTrace.same l r).mp eq)
    omega
  apply Classical.byContradiction
  intro no
  have near : ∀ j : Fin 52, i.val+1=j.val ∨ j.val+1=i.val →
      (col p j = x ∧ x ∈ ports) ∨ (adjacent x (col p j) = true ∧ col p j ∉ ns) := by
    intro j ij
    rcases (h.ord.2 i j).mpr ij with ⟨sl,adj⟩|⟨dif,eq⟩
    · right
      refine ⟨ci ▸ (adj_pack _ _).mpr adj,?_⟩
      intro mem
      exact no ⟨_,mem,(cell (col_lt p j) bs).mpr ⟨j,rfl,((layer_eq p i j).mpr sl).symm.trans li⟩⟩
    · have same : col p i = col p j := congrArg pack eq
      exact Or.inl ⟨same.symm.trans ci,ci ▸ h.sameCol i j same (by omega)⟩
  have six : ∀ y, adjacent x y → y ∉ ns → ns.length ≤ 5 := by
    intro y ad ny
    have b := sixCap (x:=x) (List.nodup_cons.mpr ⟨ny,n.1⟩) (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact ad
      exact n.2 _ m)
    simp at b
    omega
  have u := near l (Or.inr le)
  have v := near r (Or.inl re)
  simp only [pin,List.contains_iff_mem] at sz
  rcases u with ⟨u,hp⟩|⟨u,nu⟩ <;> rcases v with ⟨v,hq⟩|⟨v,nv⟩
  · exact lr (u.trans v.symm)
  · rw [if_pos hp] at sz; have := six _ v nv; omega
  · rw [if_pos hq] at sz; have := six _ u nu; omega
  · have nd : (col p l :: col p r :: ns).Nodup :=
      List.nodup_cons.mpr ⟨by simp [lr,nu],List.nodup_cons.mpr ⟨nv,n.1⟩⟩
    have b := sixCap (x:=x) nd (by
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl|rfl|m
      · exact u
      · exact v
      exact n.2 _ m)
    simp at b
    split at sz <;> omega
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 31 47 48 = [3,3,3,3,5,6] := by decide

-- A pair of ports has a two-column intersection. If k of these are occupied,
-- at most 2-k columns can be missing outside the two neighborhoods.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.limit (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b)
    (b : Bool) (xs cs : List Nat) (nx : xs.Nodup) (nc : cs.Nodup)
    (xo : xs ⊆ outside b) (cc : cs ⊆ common b)
    (len : xs.length + cs.length = 3) (pc : ∀ y ∈ cs, present (assign p) y) :
    ∃ x ∈ xs, present (assign p) x := by
  apply Classical.byContradiction
  intro no
  let w := walk t p
  have xm : xs.length ≤ missing w (outside b) := by
    apply nx.length_le_of_subset
    intro x hx
    have o := xo hx
    have bx := List.mem_range.mp (List.mem_filter.mp (List.mem_filter.mp o).1).1
    have nw : x ∉ w := fun yes => no ⟨x,hx,(h.present_iff bx).mpr yes⟩
    exact List.mem_filter.mpr ⟨o,by simp [nw]⟩
  let vacant := (common b).filter (fun x => !w.contains x)
  have nd : (common b).Nodup := by cases b <;> decide
  have both : (cs ++ vacant).Nodup := by
    refine List.nodup_append.mpr ⟨nc,nd.sublist List.filter_sublist,?_⟩
    intro x hx y hy e
    subst y
    have bx : x<64 := List.mem_range.mp ((show common b ⊆ List.range 64 by cases b <;> decide) (cc hx))
    have mem : x ∈ w := (h.present_iff bx).mp (pc x hx)
    have miss := (List.mem_filter.mp hy).2
    simp [mem] at miss
  have sub : cs ++ vacant ⊆ common b := by
    intro x hx
    exact (List.mem_append.mp hx).elim (fun u => cc u) (fun u => (List.mem_filter.mp u).1)
  have sum := both.length_le_of_subset sub
  rw [List.length_append,show (common b).length = 2 by cases b <;> decide] at sum
  change cs.length + missing w (common b) ≤ 2 at sum
  have bound : missing w (outside b) ≤ missing w (common b) := (cut b).outer
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.limit cut⟩
  · intro x s hx hs
    have bx : x<64 := by
      simp [ports] at hx;omega
    exact (cell bx hs).mpr (h.both x s hx hs)
  · intro x bx out a b
    obtain ⟨i,ci,li⟩ := (cell bx (by decide)).mp a
    obtain ⟨j,cj,lj⟩ := (cell bx (by decide)).mp b
    apply out
    rw [← ci]
    exact h.sameCol i j (ci.trans cj.symm) (by intro e; subst j;omega)
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physicalSet {p : Path} {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x ((portsEq x).mpr hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  apply (portsEq _).mp
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridgeSet (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,31,47,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit333356
open Q7.Orbit333356 Cert333356



namespace ReplayFast

def Sat (f : Nat → Bool) (m : Nat) : Prop :=
  ∃ i, m.testBit i = true ∧ f (i / 2) = (i % 2 == 0)

def merge (x y k : Nat) : Nat :=
  (x ^^^ (2 ^ (2 * k))) ||| (y ^^^ (2 ^ (2 * k + 1)))

theorem merge_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) :
    Sat f (merge x y k) := by
  obtain ⟨i, h, e⟩ := a
  obtain ⟨j, g, d⟩ := b
  by_cases u : 2 * k = i
  · by_cases v : 2 * k + 1 = j
    · subst i j
      have e' : f k = true := by simpa [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using e
      have d' : f k = false := by
        have h1 : (2 * k + 1) / 2 = k := by omega
        have h2 : (2 * k + 1) % 2 = 1 := by omega
        rw [h1, h2] at d
        exact d
      rw [e'] at d'; cases d'
    · refine ⟨j, ?_, d⟩
      simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, v, g]
  · refine ⟨i, ?_, e⟩
    simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, u, h]

theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) : Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i, a, _⟩ := h
  simp at a

def evenMask (n : Nat) : Nat := (4 ^ n - 1) / 3

theorem evenMask_succ (n : Nat) : evenMask (n + 1) = 1 + 4 * evenMask n := by
  have hdiv : ∀ t, 3 ∣ (4 ^ t - 1) := by
    intro t
    induction t with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      have hgk : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      refine ⟨4 * q + 1, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm]
      omega
  unfold evenMask
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMask n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMask n) / 2 = 2 * evenMask n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMask n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMask n) / 2 / 2 = evenMask n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

def res (mask x y : Nat) : Nat :=
  let m := (x &&& (y >>> 1)) &&& mask
  if m != 0 then
    let p := m ^^^ (m &&& (m - 1))
    (x ^^^ p) ||| (y ^^^ (p * 2))
  else
    let m2 := ((x >>> 1) &&& y) &&& mask
    if m2 != 0 then
      let p := m2 ^^^ (m2 &&& (m2 - 1))
      (y ^^^ p) ||| (x ^^^ (p * 2))
    else
      x ||| y

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Sat f x) (b : Sat f y) :
    Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact merge_sound a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact merge_sound b a (j / 2)
    · exact or_sound a

/-- Compact sparse clause decoder: packs 13-bit literal indices (supports up to 4,096 vars). -/
def mkLits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 8191)) ||| mkLits n (v >>> 13)

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def lf (v : Nat) : Store4 := .tip (mkLits 64 v)

def get4 : Store4 → Nat → Nat
  | .tip v, _ => v
  | .node a b c d, i =>
    let r := i % 4; let q := i / 4
    if r < 2 then if r == 0 then get4 a q else get4 b q
    else if r == 2 then get4 c q else get4 d q

def put4 : Nat → Store4 → Nat → Nat → Store4
  | 0, _, _, x => .tip x
  | n + 1, .tip v, i, x =>
    let t := Store4.tip v; let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n t q x) t t t else .node t (put4 n t q x) t t
    else
      if r == 2 then .node t t (put4 n t q x) t else .node t t t (put4 n t q x)
  | n + 1, .node a b c d, i, x =>
    let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n a q x) b c d else .node a (put4 n b q x) c d
    else
      if r == 2 then .node a b (put4 n c q x) d else .node a b c (put4 n d q x)

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Sat f x) :
    Good4 f (put4 n s i x) := by
  induction n generalizing s i with
  | zero => intro _; exact hx
  | succ n ih =>
    cases s with
    | tip v =>
      have hv : Good4 f (.tip v) := h
      have t := ih hv (i / 4)
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first | exact t (k / 4) | exact hv 0)
    | node a b c d =>
      have ha : Good4 f a := fun j => by
        have := h (4 * j); simpa [get4, show (4 * j) % 4 = 0 by omega, show (4 * j) / 4 = j by omega] using this
      have hb : Good4 f b := fun j => by
        have := h (4 * j + 1); simpa [get4, show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 1) / 4 = j by omega] using this
      have hc : Good4 f c := fun j => by
        have := h (4 * j + 2); simpa [get4, show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 2) / 4 = j by omega] using this
      have hd : Good4 f d := fun j => by
        have := h (4 * j + 3); simpa [get4, show (4 * j + 3) % 4 = 3 by omega, show (4 * j + 3) / 4 = j by omega] using this
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first
        | exact ih ha (i / 4) (k / 4) | exact ih hb (i / 4) (k / 4)
        | exact ih hc (i / 4) (k / 4) | exact ih hd (i / 4) (k / 4)
        | exact ha (k / 4) | exact hb (k / 4) | exact hc (k / 4) | exact hd (k / 4))

def Claims4 (f : Nat → Bool) : Store4 → Prop
  | .tip m => Sat f m
  | .node a b c d => Claims4 f a ∧ Claims4 f b ∧ Claims4 f c ∧ Claims4 f d

theorem init4 {s : Store4} {f : Nat → Bool} (h : Claims4 f s) : Good4 f s := by
  induction s with
  | tip m => exact fun _ => h
  | node a b c d iha ihb ihc ihd =>
    obtain ⟨ha, hb, hc, hd⟩ := h; intro i; rw [get4]
    split <;> split
    · exact iha ha _
    · exact ihb hb _
    · exact ihc hc _
    · exact ihd hd _

inductive Prog where
  | w4 : Nat → Nat → Nat → Nat → Prog
  | seq : Prog → Prog → Prog

def stepTok (depth : Nat) (mask : Nat) (st : Store4 × Nat) (tok : Nat) : Store4 × Nat :=
  let tag := tok &&& 3
  let slot := tok >>> 2
  if tag == 0 then st
  else if tag == 1 then (st.1, get4 st.1 slot)
  else if tag == 2 then (st.1, res mask st.2 (get4 st.1 slot))
  else (put4 depth st.1 slot st.2, st.2)

def stepWord (depth : Nat) (mask : Nat) (st : Store4 × Nat) (w : Nat) : Store4 × Nat :=
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  stepTok depth mask st (w >>> 15)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Sat f (runProg depth (evenMask n) st p).2 := by
  induction p generalizing st with
  | w4 a b c d =>
    unfold runProg; dsimp only
    have h1 := stepWord_sound depth n hs ha a
    have h2 := stepWord_sound depth n h1.1 h1.2 b
    have h3 := stepWord_sound depth n h2.1 h2.2 c
    exact stepWord_sound depth n h3.1 h3.2 d
  | seq p q ihp ihq =>
    unfold runProg
    have h1 := ihp hs ha
    exact ihq h1.1 h1.2

/-- Chunked splice: transfers ONLY the changed live slots between independent kernel theorems,
    resetting Lean's WHNF cache so peak RAM stays flat across arbitrary numbers of chunks! -/
def fits4 (s : Store4) : List (Nat × Nat) → Bool
  | [] => true
  | (i, v) :: t => (get4 s i == mkLits 64 v) && fits4 s t

def carry4 (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i, v) :: t => put4 depth (carry4 depth s t) i (mkLits 64 v)

theorem splice4 {f : Nat → Bool} {depth n : Nat} {s : Store4} (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth s a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hs
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact r i

theorem finish_prog {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = 0) : False := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact refute h

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h


-- A source-format decoder only: returns the existing certified Prog, preserving each w4.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s34424 : Store4 := (node (node (node (node (node (node (lf 17314136068) (lf 3440993) (lf 81370840088596) (lf 17314136068)) (node (lf 57727649128457) (lf 927851485340483656) (lf 57727649128457) (lf 57727649128457)) (node (lf 121509793800333) (lf 837764099294461982) (lf 121509793800333) (lf 121509793800333)) (node (lf 138553767592108) (lf 88520752676886) (lf 138553767592108) (lf 138553767592108))) (node (node (lf 1155085) (lf 963877532305375248) (lf 9224281846451064619030) (lf 1155085)) (node (lf 64324987412501) (lf 5829855753602429288464) (lf 64324987412501) (lf 64324987412501)) (node (lf 134704738771155) (lf 7896125290236420390952) (lf 134704738771155) (lf 134704738771155)) (node (lf 1144050661371592886) (lf 111055641034785) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 7674638256168252833928) (lf 878300893987373086) (lf 1098989367538040870) (lf 7674638256168252833928)) (node (lf 4094009373) (lf 7379409281792660979736) (lf 4094009373) (lf 4094009373)) (node (lf 14564270233) (lf 9371864822732938641460) (lf 14564270233) (lf 14564270233)) (node (lf 1056881) (lf 74770146426888) (lf 1056881) (lf 1056881))) (node (node (lf 4093878293) (lf 810743601377476654) (lf 4093878293) (lf 4093878293)) (node (lf 46734143692805) (lf 9150296715071022415900) (lf 46734143692805) (lf 46734143692805)) (node (lf 17114587343) (lf 88519813414920) (lf 17114587343) (lf 17114587343)) (node (lf 3326245) (lf 882782497476739084) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4630683653) (lf 3375481) (lf 9224254823753788719124) (lf 4630683653)) (node (lf 3288702989) (lf 963882483530252364) (lf 3288702989) (lf 3288702989)) (node (lf 14966972559) (lf 927843788423544862) (lf 14966972559) (lf 14966972559)) (node (lf 1974481) (lf 111061479538724) (lf 1974481) (lf 1974481))) (node (node (lf 112711552868493) (lf 878300893584719896) (lf 111055640870948) (lf 112711552868493)) (node (lf 34638307680279) (lf 6346391609265000529936) (lf 34638307680279) (lf 34638307680279)) (node (lf 8117540287063797563540) (lf 7600842279266732589100) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2056315) (lf 1098993765584617505) (lf 2056315) (lf 2056315))) (node (node (lf 954862087519273109) (lf 1116982328389730334) (lf 111055641034802) (lf 954862087519273109)) (node (lf 4228309023) (lf 7895981166252251250712) (lf 4228309023) (lf 4228309023)) (node (lf 138003676356811) (lf 7822338321638029361206) (lf 138003676356811) (lf 138003676356811)) (node (lf 3514795) (lf 1125974681820905480) (lf 3514795) (lf 3514795))) (node (node (lf 4228112407) (lf 878301994975412276) (lf 4228112407) (lf 4228112407)) (node (lf 5839118407) (lf 7379472334386467536924) (lf 5839118407) (lf 5839118407)) (node (lf 1827037) (lf 882794047046451212) (lf 1827037) (lf 1827037)) (node (lf 3277107) (lf 675618014128947214) (lf 3277107) (lf 3277107)))) (node (node (node (lf 2617434119) (lf 3473789) (lf 82466727821334) (lf 2617434119)) (node (lf 1450033) (lf 1144027565989544014) (lf 1450033) (lf 1450033)) (node (lf 14027448465) (lf 6715389554328785485864) (lf 14027448465) (lf 14027448465)) (node (lf 1675407238955171892) (lf 10805100582) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 43433863667727) (lf 734173611149213724) (lf 111057654333476) (lf 43433863667727)) (node (lf 1515577) (lf 7379481334988652527632) (lf 1515577) (lf 1515577)) (node (lf 135804250415315) (lf 9371846803936382615596) (lf 135804250415315) (lf 135804250415315)) (node (lf 2072701) (lf 7231754255613330292744) (lf 2072701) (lf 2072701))) (node (node (lf 118208171548823) (lf 918841537642201128) (lf 1108019656671526962) (lf 118208171548823)) (node (lf 516153) (lf 918836588766134296) (lf 516153) (lf 516153)) (node (lf 8389369933) (lf 1135026965348057178) (lf 8389369933) (lf 8389369933)) (node (lf 3178773) (lf 9076743914961557405704) (lf 3178773) (lf 3178773))) (node (node (lf 270365) (lf 1135006073083625524) (lf 270365) (lf 270365)) (node (lf 118760746287240) (lf 7527091322972686172188) (lf 118760746287240) (lf 118760746287240)) (node (lf 1990819) (lf 882783596853862414) (lf 1990819) (lf 1990819)) (node (lf 3293509) (lf 1107963581578133518) (lf 3293509) (lf 3293509)))) (node (node (node (lf 84122371432581) (lf 878294295977984016) (lf 945838390623223830) (lf 84122371432581)) (node (lf 11879686289) (lf 1135024766928781398) (lf 11879686289) (lf 11879686289)) (node (lf 981902380739748034) (lf 7527091329569755938856) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 69827109511223) (lf 10805379122) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 82209907356971112272592904) (lf 927831143905607708) (lf 135247849472038) (lf 82209907356971112272592904)) (node (lf 12416622745) (lf 6346382606463792283672) (lf 12416622745) (lf 12416622745)) (node (lf 8120901719) (lf 9298239972726016966702) (lf 8120901719) (lf 8120901719)) (node (lf 2089087) (lf 7748299118475156291592) (lf 2089087) (lf 2089087))) (node (node (lf 119307280507029) (lf 102266125443116) (lf 1108000964973576262) (lf 119307280507029)) (node (lf 2105535) (lf 7896161310237346398232) (lf 2105535) (lf 2105535)) (node (lf 6376087631) (lf 8855392031758801862734) (lf 6376087631) (lf 6376087631)) (node (lf 3375389) (lf 76968364376076) (lf 3375389) (lf 3375389))) (node (node (lf 3154452519) (lf 109963646361672) (lf 3154452519) (lf 3154452519)) (node (lf 44535388921925) (lf 7822338307344378200092) (lf 44535388921925) (lf 44535388921925)) (node (lf 66528037642313) (lf 882786895388745748) (lf 66528037642313) (lf 66528037642313)) (node (lf 3162451) (lf 9076473705580984451092) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 1335435) (lf 3539297) (lf 81368558485524) (lf 1335435)) (node (lf 101166882300040) (lf 963880284506996808) (lf 101166882300040) (lf 101166882300040)) (node (lf 1695823) (lf 7822194193255813709854) (lf 1695823) (lf 1695823)) (node (lf 17114456239) (lf 88520752939030) (lf 17114456239) (lf 17114456239))) (node (node (lf 42334217707533) (lf 1116982327450206224) (lf 9224317875248083648534) (lf 42334217707533)) (node (lf 93091568025198314593222676) (lf 7600743184681767469072) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 121510330785941) (lf 9298086847040151207976) (lf 121510330785941) (lf 121510330785941)) (node (lf 113643749955258445950812216) (lf 10805379142) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 46731190542357) (lf 900809546275553310) (lf 1098993765584617510) (lf 46731190542357)) (node (lf 12685107373) (lf 6715371531134182948888) (lf 12685107373) (lf 12685107373)) (node (lf 6241869907) (lf 9371900851529957670964) (lf 6241869907) (lf 6241869907)) (node (lf 2105585) (lf 945830694041714696) (lf 2105585) (lf 2105585))) (node (node (lf 85837127663781805736230924) (lf 918829992434565166) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1459212463857246212) (lf 837761900136955932) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 778333) (lf 1098966828892192776) (lf 778333) (lf 778333)) (node (lf 3162411) (lf 7748542315054057996300) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13221568645) (lf 3473785) (lf 1107966880113016852) (lf 13221568645)) (node (lf 11068316686594672459788) (lf 1117004868713644108) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 5436465225) (lf 1080966175754420254) (lf 5436465225) (lf 5436465225)) (node (lf 16846332147) (lf 17247830052) (lf 16846332147) (lf 16846332147))) (node (node (lf 7526974222789667537028) (lf 900809545872900120) (lf 137447141163044) (lf 7526974222789667537028)) (node (lf 65424633258007) (lf 7526983229984559317008) (lf 65424633258007) (lf 65424633258007)) (node (lf 9003002018649834291348) (lf 7822230229749414133804) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 140204713140467) (lf 134151224066152) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 17044108140551) (lf 774711505823563816) (lf 135247849635890) (lf 17044108140551)) (node (lf 8523341855) (lf 6715425574329711493144) (lf 8523341855) (lf 8523341855)) (node (lf 1126021967399051474) (lf 1144024268998164552) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3211529) (lf 74773770420232) (lf 3211529) (lf 3211529))) (node (node (lf 6375858207) (lf 900827139937992756) (lf 6375858207) (lf 6375858207)) (node (lf 1646665) (lf 8043555121041219354652) (lf 1646665) (lf 1646665)) (node (lf 1826977) (lf 909815644810723340) (lf 1826977) (lf 1826977)) (node (lf 3424565) (lf 78067876003854) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1122313) (lf 3383707) (lf 82470351699990) (lf 1122313)) (node (lf 7583703087) (lf 981901280086278228) (lf 7583703087) (lf 7583703087)) (node (lf 16174948553) (lf 9371720700947792756776) (lf 16174948553) (lf 16174948553)) (node (lf 139104933028053) (lf 141300800765990) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 96217938927759) (lf 774708756574732316) (lf 1098993765584617508) (lf 96217938927759)) (node (lf 8120639543) (lf 981886983012565008) (lf 8120639543) (lf 8120639543)) (node (lf 122609976631447) (lf 9371864818334892130348) (lf 122609976631447) (lf 122609976631447)) (node (lf 114852675792889672658288700) (lf 639585917232857096) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 117658348617879) (lf 963862690173468712) (lf 1107993268392083524) (lf 117658348617879)) (node (lf 499761) (lf 981886983549435928) (lf 499761) (lf 499761)) (node (lf 14832853197) (lf 8855365006862502707272) (lf 14832853197) (lf 14832853197)) (node (lf 3277079) (lf 639588115450806284) (lf 3277079) (lf 3277079))) (node (node (lf 1319069) (lf 900819991971561526) (lf 1319069) (lf 1319069)) (node (lf 50033081294923) (lf 927843788289327132) (lf 50033081294923) (lf 50033081294923)) (node (lf 1876165) (lf 909805195020738574) (lf 1876165) (lf 1876165)) (node (lf 3490121) (lf 9002956941965119864846) (lf 3490121) (lf 3490121)))) (node (node (node (lf 92919001391241) (lf 878300893047848976) (lf 882787995034877974) (lf 92919001391241)) (node (lf 16174686353) (lf 1080983770423492698) (lf 16174686353) (lf 16174686353)) (node (lf 1744981) (lf 963872586113663016) (lf 1744981) (lf 1744981)) (node (lf 69826975031351) (lf 107762944622660) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 79724190736521) (lf 981874339434151964) (lf 945863679390810150) (lf 79724190736521)) (node (lf 16711622809) (lf 7379400274593406222360) (lf 16711622809) (lf 16711622809)) (node (lf 5973385241) (lf 7896026217641687826484) (lf 5973385241) (lf 5973385241)) (node (lf 14093889002893308837950) (lf 9224038644374604775432) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 101715094446217) (lf 918828892922937388) (lf 137447141605446) (lf 101715094446217)) (node (lf 2105533) (lf 8043744270026546003992) (lf 2105533) (lf 2105533)) (node (lf 8523604055) (lf 9298239994716249522262) (lf 8523604055) (lf 8523604055)) (node (lf 3490077) (lf 1098955282677268492) (lf 3490077) (lf 3490077))) (node (node (lf 3691372583) (lf 116560716128340) (lf 3691372583) (lf 3691372583)) (node (lf 12249052440094493409292) (lf 8855364982673246896156) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 16980517093) (lf 909815645347594260) (lf 16980517093) (lf 16980517093)) (node (lf 3342675) (lf 81368558370836) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 872488965) (lf 3457393) (lf 1098959680723894292) (lf 872488965)) (node (lf 101166882300040) (lf 1117002669690388552) (lf 101166882300040) (lf 101166882300040)) (node (lf 12322848423588720623630) (lf 6715425577628246376478) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 139654084542638) (lf 1107967980363235350) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 9887797121270329483268) (lf 878287699444989976) (lf 3355754532) (lf 9887797121270329483268)) (node (lf 1098981675520925844) (lf 5829873768000938803216) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 134704738771141) (lf 9371900844932887904296) (lf 134704738771141) (lf 134704738771141)) (node (lf 136905775554745) (lf 135250735710278) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10182981046451145187332) (lf 927831144039825438) (lf 135247849914406) (lf 10182981046451145187332)) (node (lf 12685058205) (lf 7895963151853741735960) (lf 12685058205) (lf 12685058205)) (node (lf 6107586635) (lf 918836590779400246) (lf 6107586635) (lf 6107586635)) (node (lf 3260675) (lf 74770146443272) (lf 3260675) (lf 3260675))) (node (node (lf 121508719730829) (lf 963865988708352046) (lf 121508719730829) (lf 121508719730829)) (node (lf 7822338331541218279556) (lf 7822176177757792567324) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 761945) (lf 666609719321985036) (lf 761945) (lf 761945)) (node (lf 3326251) (lf 666610812726706190) (lf 3326251) (lf 3326251)))) (node (node (node (lf 882786900221427845) (lf 3219847) (lf 945837292588253204) (lf 882786900221427845)) (node (lf 1433647) (lf 954876381639639118) (lf 1433647) (lf 1433647)) (node (lf 7583965261) (lf 7600959365160463040542) (lf 7583965261) (lf 7583965261)) (node (lf 16846315731) (lf 135247849357345) (lf 16846315731) (lf 16846315731))) (node (node (lf 7527046286980976582788) (lf 954852741401444376) (lf 107759119400996) (lf 7527046286980976582788)) (node (lf 135802102669463) (lf 9297870661063897497616) (lf 135802102669463) (lf 135802102669463)) (node (lf 65426781003847) (lf 7822239236948668891180) (lf 65426781003847) (lf 65426781003847)) (node (lf 139105067229371) (lf 141303753916520) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 30238650327047) (lf 878300894658461736) (lf 1107996566926999602) (lf 30238650327047)) (node (lf 17114325179) (lf 7822230218754297856024) (lf 17114325179) (lf 17114325179)) (node (lf 1810525) (lf 981897980947415118) (lf 1810525) (lf 1810525)) (node (lf 3293453) (lf 7748515291257270468616) (lf 3293453) (lf 3293453))) (node (node (lf 122608365592727) (lf 954862087988478004) (lf 122608365592727) (lf 122608365592727)) (node (lf 57729259970569) (lf 837768497206820892) (lf 57729259970569) (lf 57729259970569)) (node (lf 1777873) (lf 1098966829160628236) (lf 1777873) (lf 1777873)) (node (lf 3408193) (lf 78072305205262) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13745036271621) (lf 3506559) (lf 882787994900414486) (lf 13745036271621)) (node (lf 3288670225) (lf 1135023667417153620) (lf 3288670225) (lf 3288670225)) (node (lf 1728595) (lf 7379508369780556333096) (lf 1728595) (lf 1728595)) (node (lf 139104664330421) (lf 17247830054) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 783713206245908618) (lf 878300893853155356) (lf 137447141605412) (lf 783713206245908618)) (node (lf 3825541145) (lf 8043681215233716191248) (lf 3825541145) (lf 3825541145)) (node (lf 999917878962176150) (lf 8043744281021662281772) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 139105067245789) (lf 9002650693891923230728) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 13745439023113) (lf 1116985077504344104) (lf 9002956971651933814852) (lf 13745439023113)) (node (lf 1056825) (lf 7896107267041817853976) (lf 1056825) (lf 1056825)) (node (lf 16980353237) (lf 8855401035659521736776) (lf 16980353237) (lf 16980353237)) (node (lf 3473689) (lf 666609714020384780) (lf 3473689) (lf 3473689))) (node (node (lf 24741763391493) (lf 954870335600754742) (lf 24741763391493) (lf 24741763391493)) (node (lf 120410416455883) (lf 1116994972639232028) (lf 120410416455883) (lf 120410416455883)) (node (lf 860199) (lf 1098966829294845966) (lf 860199) (lf 860199)) (node (lf 3293515) (lf 675621310382129172) (lf 3293515) (lf 3293515)))) (node (node (node (lf 756688309946753156) (lf 900809545336029200) (lf 9076680872263355498518) (lf 756688309946753156)) (node (lf 1482805) (lf 1144034165206794330) (lf 1482805) (lf 1482805)) (node (lf 46734814781461) (lf 7822320299542938452008) (lf 46734814781461) (lf 46734814781461)) (node (lf 136905775538359) (lf 945863679390810145) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 114908697059465) (lf 1134996726765027356) (lf 111055641034790) (lf 114908697059465)) (node (lf 137451705696443) (lf 7895909108658213191704) (lf 137451705696443) (lf 137451705696443)) (node (lf 14564384981) (lf 963872586918969396) (lf 14564384981) (lf 14564384981)) (node (lf 17114816735) (lf 7231799291609604079624) (lf 17114816735) (lf 17114816735))) (node (node (lf 7969822190145161576584) (lf 954870334929666092) (lf 1107996566927245386) (lf 7969822190145161576584)) (node (lf 2105521) (lf 6346391615862070296604) (lf 2105521) (lf 2105521)) (node (lf 8523603999) (lf 725157614459142152) (lf 8523603999) (lf 8523603999)) (node (lf 3473695) (lf 76970511876108) (lf 3473695) (lf 3473695))) (node (node (lf 26940786663461) (lf 119859855179866) (lf 26940786663461) (lf 26940786663461)) (node (lf 112713566560397) (lf 9371900838335818137628) (lf 112713566560397) (lf 112713566560397)) (node (lf 16174915757) (lf 88520618999828) (lf 16174915757) (lf 16174915757)) (node (lf 3359063) (lf 1098959680723779604) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1409392645) (lf 3178869) (lf 7453367392674450538516) (lf 1409392645)) (node (lf 2441260) (lf 927853684363739212) (lf 2441260) (lf 2441260)) (node (lf 14027448463) (lf 837769596852682782) (lf 14027448463) (lf 14027448463)) (node (lf 1657395039200673840) (lf 107762944606244) (lf 1657395039200673840) (lf 1657395039200673840))) (node (node (lf 112710479093899) (lf 774708756306296856) (lf 134148203528228) (lf 112710479093899)) (node (lf 1499191) (lf 7526974222785304559632) (lf 1499191) (lf 1499191)) (node (lf 121510330671253) (lf 9371909852132142661672) (lf 121510330671253) (lf 121510330671253)) (node (lf 1153058410315284664) (lf 1098989370558283850) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 117110136316053) (lf 963877533244899358) (lf 909834881834975282) (lf 117110136316053)) (node (lf 16980091037) (lf 7379472332187444281368) (lf 16980091037) (lf 16980091037)) (node (lf 138003542139091) (lf 7822320307239519846454) (lf 138003542139091) (lf 138003542139091)) (node (lf 3326211) (lf 945830694041731080) (lf 3326211) (lf 3326211))) (node (node (lf 990895282853224588) (lf 1116988376039227438) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 47834058006599) (lf 9371702679952213475356) (lf 47834058006599) (lf 47834058006599)) (node (lf 1056857) (lf 141296639705100) (lf 1056857) (lf 1056857)) (node (lf 3457327) (lf 9076464695083194810382) (lf 3457327) (lf 3457327)))) (node (node (node (lf 4764803079) (lf 3375485) (lf 1098959680724336660) (lf 4764803079)) (node (lf 11142112670088899641358) (lf 981897981551394894) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 7583965201) (lf 8855337962174994251806) (lf 7583965201) (lf 7583965201)) (node (lf 66528305913909) (lf 10804936742) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 43432789811215) (lf 1080953530968047640) (lf 134148203790372) (lf 43432789811215)) (node (lf 1107989974287310998) (lf 7895963147455695224848) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 103367511432038939215151174) (lf 918836590108311596) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1144052860663513274) (lf 5460866824533992112136) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 10256632915856673923078) (lf 107214867333160) (lf 1126015363751493682) (lf 10256632915856673923078)) (node (lf 12819226783) (lf 7822239225953552613400) (lf 12819226783) (lf 12819226783)) (node (lf 6241869853) (lf 981902378993926230) (lf 6241869853) (lf 6241869853)) (node (lf 3440913) (lf 1107960283043250184) (lf 3440913) (lf 3440913))) (node (node (lf 999903581619609742) (lf 981883685752750132) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 119310502109321) (lf 7896017197248293535772) (lf 119310502109321) (lf 119310502109321)) (node (lf 1990885) (lf 78067741761550) (lf 1990885) (lf 1990885)) (node (lf 3522881) (lf 1098956382189010958) (lf 3522881) (lf 3522881)))) (node (node (node (lf 40134926016521) (lf 734172510832263184) (lf 82470351716374) (lf 40134926016521)) (node (lf 11879702697) (lf 1080981569252753494) (lf 11879702697) (lf 11879702697)) (node (lf 185823505580115) (lf 8043591156435308150824) (lf 185823505580115) (lf 185823505580115)) (node (lf 9298262528114529304756) (lf 10805100594) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 927837191354310794) (lf 900809546141335580) (lf 111055640870950) (lf 927837191354310794)) (node (lf 12416639145) (lf 8855391997673941401616) (lf 12416639145) (lf 12416639145)) (node (lf 1108007568553951382) (lf 981886985025830958) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16980549853) (lf 666607514191822856) (lf 16980549853) (lf 16980549853))) (node (node (lf 84628054252200188107210760) (lf 783720904101576748) (lf 945866977925742662) (lf 84628054252200188107210760)) (node (lf 1564861) (lf 9371846792941266337816) (lf 1564861) (lf 1564861)) (node (lf 16980353181) (lf 9371900864724097204300) (lf 16980353181) (lf 16980353181)) (node (lf 3244315) (lf 9002677717688710758412) (lf 3244315) (lf 3244315))) (node (node (lf 1315079681179164676) (lf 1080963977066709046) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 927853687049044106) (lf 7822320292945868685340) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 8121098345) (lf 141297176576020) (lf 8121098345) (lf 8121098345)) (node (lf 3457357) (lf 675621312663830548) (lf 3457357) (lf 3457357)))) (node (node (node (lf 900812294652559497) (lf 927831143100301328) (lf 1098960780235685910) (lf 900812294652559497)) (node (lf 33538661834773) (lf 1144050655733727352) (lf 33538661834773) (lf 33538661834773)) (node (lf 102762974726248130400632852) (lf 9298059825442386935848) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140204310192311) (lf 1098986069003108385) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 114910844559497) (lf 878296495940796446) (lf 135247849635878) (lf 114910844559497)) (node (lf 1548349) (lf 9371648634557661675544) (lf 1548349) (lf 1548349)) (node (lf 14564368585) (lf 7896107282434980642868) (lf 14564368585) (lf 14564368585)) (node (lf 9445881521099733975230) (lf 675614717875765256) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 18925436956) (lf 1080958479508570156) (lf 9076897078030818508882) (lf 18925436956)) (node (lf 1728707) (lf 7526983236581629083676) (lf 1728707) (lf 1728707)) (node (lf 14967070879) (lf 74769341095944) (lf 14967070879) (lf 14967070879)) (node (lf 3195173) (lf 76970511974412) (lf 3195173) (lf 3195173))) (node (node (lf 57727112241161) (lf 138550948683900) (lf 57727112241161) (lf 57727112241161)) (node (lf 14027432133) (lf 9298239962830412316700) (lf 14027432133) (lf 14027432133)) (node (lf 138554573095116) (lf 1107974028952256532) (lf 138554573095116) (lf 138554573095116)) (node (lf 3539287) (lf 882786895388786708) (lf 3539287) (lf 3539287)))))) (node (node (node (node (node (lf 1138821) (lf 3473761) (lf 1098959680723795988) (lf 1138821)) (node (lf 89462576903014139050622984) (lf 954873083104755784) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 13758931085) (lf 7379472335485979164702) (lf 13758931085) (lf 13758931085)) (node (lf 17114734799) (lf 882787994900373526) (lf 17114734799) (lf 17114734799))) (node (node (lf 15944059559941) (lf 981874338628845584) (lf 945838392099880982) (lf 15944059559941)) (node (lf 31339638464533) (lf 6346364587667236257808) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311307530389) (lf 8043699242826365239336) (lf 119311307530389) (lf 119311307530389)) (node (lf 1144050111280234678) (lf 111061479538758) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 1220629) (lf 819744752982736926) (lf 1107996566926999590) (lf 1220629)) (node (lf 8389107757) (lf 7895918115857467949080) (lf 8389107757) (lf 8389107757)) (node (lf 16711884953) (lf 7896161325630509187124) (lf 16711884953) (lf 16711884953)) (node (lf 2105599) (lf 882780298319003656) (lf 2105599) (lf 2105599))) (node (node (lf 6241361941) (lf 819750800632234030) (lf 6241361941) (lf 6241361941)) (node (lf 46734412128261) (lf 9371657643955939688476) (lf 46734412128261) (lf 46734412128261)) (node (lf 14966972575) (lf 909815644542287880) (lf 14966972575) (lf 14966972575)) (node (lf 3424553) (lf 882782499758440460) (lf 3424553) (lf 3424553)))) (node (node (node (lf 4630814725) (lf 3408249) (lf 945837291111759892) (lf 4630814725)) (node (lf 4094009381) (lf 981896879892283468) (lf 4094009381) (lf 4094009381)) (node (lf 999913480378728590) (lf 954865386187816990) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 1974449) (lf 115454224138273) (lf 1974449) (lf 1974449))) (node (node (lf 112711552835717) (lf 819744752580083736) (lf 6979731492) (lf 112711552835717)) (node (lf 65425170161715) (lf 6641539514444890226704) (lf 65425170161715) (lf 65425170161715)) (node (lf 9003002018649834406036) (lf 6715425585324827770924) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 69827377979483) (lf 1098993768604794962) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 954862087250813060) (lf 1134996726899245086) (lf 115454224416818) (lf 954862087250813060)) (node (lf 8523341879) (lf 8043555118842196099096) (lf 8523341879) (lf 8523341879)) (node (lf 138003407855819) (lf 8043699250522946633782) (lf 138003407855819) (lf 138003407855819)) (node (lf 3547567) (lf 882780298319118344) (lf 3547567) (lf 3547567))) (node (node (lf 6375596055) (lf 102266662314036) (lf 6375596055) (lf 6375596055)) (node (lf 47834057990151) (lf 7527046286976412385308) (lf 47834057990151) (lf 47834057990151)) (node (lf 1827033) (lf 76970511835148) (lf 1827033) (lf 1827033)) (node (lf 3309875) (lf 7453160223793056235534) (lf 3309875) (lf 3309875)))) (node (node (node (lf 4764917767) (lf 3506557) (lf 82468069998614) (lf 4764917767)) (node (lf 3288719405) (lf 963886879429279828) (lf 3288719405) (lf 3288719405)) (node (lf 14027432137) (lf 7527046293573482151976) (lf 14027432137) (lf 14027432137)) (node (lf 139104933028083) (lf 8657616934) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 9961593105864873598982) (lf 878288799225069596) (lf 1098989367538040868) (lf 9961593105864873598982)) (node (lf 3825655861) (lf 7822203192758487072784) (lf 3825655861) (lf 3825655861)) (node (lf 119311441748119) (lf 7822338316140471222316) (lf 119311441748119) (lf 119311441748119)) (node (lf 68727732084797) (lf 630578721601978376) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 118209782161559) (lf 927833893154439208) (lf 1126034055449444402) (lf 118209782161559)) (node (lf 516145) (lf 927843788020891672) (lf 516145) (lf 516145)) (node (lf 6241755165) (lf 1144034164602814554) (lf 6241755165) (lf 6241755165)) (node (lf 3277077) (lf 1098953083654569992) (lf 3277077) (lf 3277077))) (node (node (lf 270361) (lf 1144013272338382900) (lf 270361) (lf 270361)) (node (lf 118761216090248) (lf 7822239228152575868956) (lf 118761216090248) (lf 118761216090248)) (node (lf 1597603) (lf 882794047180668942) (lf 1597603) (lf 1597603)) (node (lf 3342661) (lf 7748542316153569624078) (lf 3342661) (lf 3342661)))) (node (node (node (lf 92918464454789) (lf 774708755769425936) (lf 82470351814678) (lf 92918464454789)) (node (lf 16174686381) (lf 1144031964036055126) (lf 16174686381) (lf 16174686381)) (node (lf 1089988771796639938) (lf 7822239234749645635624) (lf 1089988771796639938) (lf 1089988771796639938)) (node (lf 66528440148023) (lf 17247830066) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 82209907429036952849072140) (lf 954852741669879836) (lf 137447141163046) (lf 82209907429036952849072140)) (node (lf 16711622837) (lf 6420169582758764707864) (lf 16711622837) (lf 16711622837)) (node (lf 5973401625) (lf 837769598329077812) (lf 5973401625) (lf 5973401625)) (node (lf 14093889002893577470014) (lf 666607518621007880) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 101715094462601) (lf 107214867365932) (lf 1126015363751493702) (lf 101715094462601)) (node (lf 1548473) (lf 8855392002071987912728) (lf 1548473) (lf 1548473)) (node (lf 8523604059) (lf 9298239990318203011150) (lf 8523604059) (lf 8523604059)) (node (lf 3391773) (lf 76969169682444) (lf 3391773) (lf 3391773))) (node (node (lf 30239321546759) (lf 109964250529864) (lf 30239321546759) (lf 30239321546759)) (node (lf 51132458688581) (lf 7896125283639350624284) (lf 51132458688581) (lf 51132458688581)) (node (lf 66528037642281) (lf 882794047583322132) (lf 66528037642281) (lf 66528037642281)) (node (lf 3227987) (lf 81366410887188) (lf 3227987) (lf 3227987))))) (node (node (node (node (lf 1597579) (lf 3285391) (lf 909808493555761172) (lf 1597579)) (node (lf 12349472937) (lf 981894680869027912) (lf 12349472937) (lf 12349472937)) (node (lf 43435743043599) (lf 837765198806106142) (lf 43435743043599) (lf 43435743043599)) (node (lf 17047617742) (lf 88520753217558) (lf 17047617742) (lf 17047617742))) (node (node (lf 24740957888517) (lf 1134996725959720976) (lf 1107967979624923158) (lf 24740957888517)) (node (lf 134702859460757) (lf 7822104113566684741648) (lf 134702859460757) (lf 134702859460757)) (node (lf 134704470319301) (lf 7896161319033439420456) (lf 134704470319301) (lf 134704470319301)) (node (lf 113643749955258445145505848) (lf 17247830086) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 29138736029701) (lf 900827138461597726) (lf 1108000964973576230) (lf 29138736029701)) (node (lf 12685107357) (lf 837761899868520472) (lf 12685107357) (lf 12685107357)) (node (lf 6241869899) (lf 9371909858729212428340) (lf 6241869899) (lf 6241869899)) (node (lf 3162371) (lf 74773770305544) (lf 3162371) (lf 3162371))) (node (node (lf 103914386137229) (lf 927837191689322542) (lf 103914386137229) (lf 103914386137229)) (node (lf 117111747322053) (lf 7379454319987958022172) (lf 117111747322053) (lf 117111747322053)) (node (lf 778329) (lf 639588115115261964) (lf 778329) (lf 778329)) (node (lf 3244331) (lf 1098955282677825548) (lf 3244331) (lf 3244331)))) (node (node (node (lf 10000375941) (lf 3506553) (lf 7748542319452104507412) (lf 10000375941)) (node (lf 11879686285) (lf 1135019267223158860) (lf 11879686285) (lf 11879686285)) (node (lf 7583965263) (lf 1116994972773449758) (lf 7583965263) (lf 7583965263)) (node (lf 16443662547) (lf 134148203511841) (lf 16443662547) (lf 16443662547))) (node (node (lf 7527046280383705464964) (lf 900827138058944536) (lf 107756837699620) (lf 7527046280383705464964)) (node (lf 65424633159703) (lf 7822131135164449013776) (lf 65424633159703) (lf 65424633159703)) (node (lf 1761367) (lf 7896017206044386557996) (lf 1761367) (lf 1761367)) (node (lf 140204713140443) (lf 141303619682408) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 30238650343447) (lf 878296496611885096) (lf 945866977925742642) (lf 30238650343447)) (node (lf 12819325111) (lf 837768496938385432) (lf 12819325111) (lf 12819325111)) (node (lf 1126021967399051466) (lf 963882482926272588) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 3326217) (lf 1098953083654127624) (lf 3326217) (lf 3326217))) (node (node (lf 86441664369572614550765582) (lf 918833290969448500) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 57729259987013) (lf 9371720694350722990108) (lf 57729259987013) (lf 57729259987013)) (node (lf 1810649) (lf 76972793536524) (lf 1810649) (lf 1810649)) (node (lf 3359031) (lf 78072305188878) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13745036271623) (lf 3408255) (lf 1098960780235407382) (lf 13745036271623)) (node (lf 3288703017) (lf 1080980469741125716) (lf 3288703017) (lf 3288703017)) (node (lf 14027399313) (lf 7527055300772736909352) (lf 14027399313) (lf 14027399313)) (node (lf 139104933028021) (lf 115459526115366) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 113810124972175) (lf 878296495806578716) (lf 1108000964973576228) (lf 113810124972175)) (node (lf 3825639465) (lf 7600959357463881646096) (lf 3825639465) (lf 3825639465)) (node (lf 135804116164759) (lf 7896161321232462676012) (lf 135804116164759) (lf 135804116164759)) (node (lf 14020102025499227422780) (lf 639585918575034376) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 117659959230615) (lf 981877088682983464) (lf 7748542345840383574084) (lf 117659959230615)) (node (lf 499745) (lf 1144016570135068696) (lf 499745) (lf 499745)) (node (lf 16980353243) (lf 7896161336625625464904) (lf 16980353243) (lf 16980353243)) (node (lf 3375385) (lf 639588116256112652) (lf 3375385) (lf 3375385))) (node (node (lf 1319065) (lf 918834390481076278) (lf 1319065) (lf 1319065)) (node (lf 181424653697099) (lf 954865386053599260) (lf 181424653697099) (lf 181424653697099)) (node (lf 16443547845) (lf 945844441963970574) (lf 16443547845) (lf 16443547845)) (node (lf 3539273) (lf 9076743918260092289038) (lf 3539273) (lf 3539273)))) (node (node (node (lf 110511187435657) (lf 819744752043212816) (lf 7453367393773962166294) (lf 110511187435657)) (node (lf 168228903354419) (lf 1117012565295038554) (lf 168228903354419) (lf 168228903354419)) (node (lf 48933972369477) (lf 981886984623177768) (lf 48933972369477) (lf 48933972369477)) (node (lf 7986667575) (lf 107760797139012) (lf 7986667575) (lf 7986667575))) (node (node (lf 97316511015053) (lf 981891931620196380) (lf 107759119400998) (lf 97316511015053)) (node (lf 9150418326558640242840) (lf 7526974227183351070744) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 8120901705) (lf 9371765743541136310324) (lf 8120901705) (lf 8120901705)) (node (lf 17114816759) (lf 675614713312362504) (lf 17114816759) (lf 17114816759))) (node (node (lf 119307280490633) (lf 918841537910636588) (lf 1108019656671526982) (lf 119307280490633)) (node (lf 1515697) (lf 8855401009271242670104) (lf 1515697) (lf 1515697)) (node (lf 6376054815) (lf 88520619204628) (lf 6376054815) (lf 6376054815)) (node (lf 3359007) (lf 1107962482066227212) (lf 3359007) (lf 3359007))) (node (node (lf 3154436103) (lf 117660227756118) (lf 3154436103) (lf 3154436103)) (node (lf 114912724082885) (lf 7896161312436369653788) (lf 114912724082885) (lf 114912724082885)) (node (lf 16175112397) (lf 945837291111456788) (lf 16175112397) (lf 16175112397)) (node (lf 3391829) (lf 909808493555646484) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1409359877) (lf 3482023) (lf 1107966880112853012) (lf 1409359877)) (node (lf 101166882300040) (lf 1135017068199903304) (lf 101166882300040) (lf 101166882300040)) (node (lf 12322848423588720590862) (lf 837768497341038622) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 17047339182) (lf 10804838436) (lf 17047339182) (lf 17047339182))) (node (node (lf 9887797121271134789636) (lf 734173610880778264) (lf 107756703236132) (lf 9887797121271134789636)) (node (lf 134152768102548) (lf 6198808649475800924176) (lf 134152768102548) (lf 134152768102548)) (node (lf 119311307415701) (lf 8043744278822639026216) (lf 119311307415701) (lf 119311307415701)) (node (lf 136905775325369) (lf 141303753916486) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10182981059645553156100) (lf 954852741804097566) (lf 137447141605414) (lf 10182981059645553156100)) (node (lf 16980091061) (lf 9371702677753190219800) (lf 16980091061) (lf 16980091061)) (node (lf 8255135827) (lf 954865387798429750) (lf 8255135827) (lf 8255135827)) (node (lf 3285391) (lf 882780298319020040) (lf 3285391) (lf 3285391))) (node (node (lf 846764701413179532) (lf 963877534318641198) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 8412634141899923931268) (lf 7895963154052764991516) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 761937) (lf 675616912134291468) (lf 761937) (lf 761937)) (node (lf 3391789) (lf 666610813532012558) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1006706695) (lf 3244411) (lf 9002956945263654748180) (lf 1006706695)) (node (lf 3288719399) (lf 954876383787122766) (lf 3288719399) (lf 3288719399)) (node (lf 5436448785) (lf 7822320294045380313118) (lf 5436448785) (lf 5436448785)) (node (lf 2007157) (lf 135250735710244) (lf 2007157) (lf 2007157))) (node (node (lf 1171471) (lf 954870333587488792) (lf 1098986069003108388) (lf 1171471)) (node (lf 135802505322647) (lf 7379454313390888255504) (lf 135802505322647) (lf 135802505322647)) (node (lf 47834326425623) (lf 7896026213243641315372) (lf 47834326425623) (lf 47834326425623)) (node (lf 139105067032763) (lf 141304022384744) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 47830836371463) (lf 819747502097350696) (lf 1126010965704917042) (lf 47830836371463)) (node (lf 12819292335) (lf 7896017195049270280216) (lf 12819292335) (lf 12819292335)) (node (lf 6241869909) (lf 963886880972783700) (lf 6241869909) (lf 6241869909)) (node (lf 3244303) (lf 882780300735184904) (lf 3244303) (lf 3244303))) (node (node (lf 855771900802154638) (lf 954870335466537012) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 57729796874249) (lf 7379508363183486566428) (lf 57729796874249) (lf 57729796874249)) (node (lf 1777825) (lf 1107974028415385612) (lf 1777825) (lf 1777825)) (node (lf 3440961) (lf 1107963581577871374) (lf 3440961) (lf 3440961)))) (node (node (node (lf 40133852209157) (lf 3539327) (lf 82468070014998) (lf 40133852209157)) (node (lf 7583703081) (lf 1144030864524427348) (lf 7583703081) (lf 7583703081)) (node (lf 50033618231379) (lf 7527082322370501181480) (lf 50033618231379) (lf 50033618231379)) (node (lf 9298276040563618513108) (lf 137449758998566) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 927828394321764490) (lf 819744752848519196) (lf 1126034055449444388) (lf 927828394321764490)) (node (lf 8120639529) (lf 8855337954478412857360) (lf 8120639529) (lf 8120639529)) (node (lf 9076798002144061571222) (lf 9371909854331165917228) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 139105067245757) (lf 9076437670186895654920) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 84626873552489231146975240) (lf 1134999476013858856) (lf 9076743947946906239044) (lf 84626873552489231146975240)) (node (lf 401441) (lf 8043681219631762702360) (lf 401441) (lf 401441)) (node (lf 14832803997) (lf 9298122893429356281928) (lf 14832803997) (lf 14832803997)) (node (lf 3490073) (lf 7231790286609372577804) (lf 3490073) (lf 3490073))) (node (node (lf 29139809902597) (lf 963870386754863158) (lf 29139809902597) (lf 29139809902597)) (node (lf 120410282221707) (lf 1135009371148746780) (lf 120410282221707) (lf 120410282221707)) (node (lf 974919) (lf 1107974028549603342) (lf 974919) (lf 974919)) (node (lf 3342667) (lf 675621310516346900) (lf 3342667) (lf 3342667)))) (node (node (node (lf 900803498022609028) (lf 900827137522073616) (lf 9224254824853300346902) (lf 900803498022609028)) (node (lf 31339638579237) (lf 1117024659922944112) (lf 31339638579237) (lf 31339638579237)) (node (lf 64327135158293) (lf 7896107275837910876200) (lf 64327135158293) (lf 64327135158293)) (node (lf 140204444672215) (lf 945863682545041476) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 114910844559503) (lf 1144003926019784732) (lf 115454224416806) (lf 114910844559503)) (node (lf 137451705696443) (lf 8043483061248158040088) (lf 137451705696443) (lf 137451705696443)) (node (lf 14564384969) (lf 981886985428484148) (lf 14564384969) (lf 14564384969)) (node (lf 17114816703) (lf 675614715594063880) (lf 17114816703) (lf 17114816703))) (node (node (lf 7969822190145161560200) (lf 963864889196724268) (lf 9224480033421971603530) (lf 7969822190145161560200)) (node (lf 9445588753034933305504) (lf 6420178592157042720796) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14967070935) (lf 725160912994074632) (lf 14967070935) (lf 14967070935)) (node (lf 3490079) (lf 76972793577484) (lf 3490079) (lf 3490079))) (node (node (lf 31338833174565) (lf 131953878917232) (lf 31338833174565) (lf 31338833174565)) (node (lf 14832738507) (lf 8855401011470265925660) (lf 14832738507) (lf 14832738507)) (node (lf 16980418765) (lf 1098959680723755028) (lf 16980418765) (lf 16980418765)) (node (lf 3424599) (lf 1107966880112738324) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 2483134469) (lf 3309941) (lf 7748515297854340235284) (lf 2483134469)) (node (lf 2441262) (lf 954875282128011340) (lf 2441262) (lf 2441262)) (node (lf 14966972619) (lf 7379517371482252951582) (lf 14966972619) (lf 14966972619)) (node (lf 1657395039200477232) (lf 4697915425) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 112711552835723) (lf 878296495538143256) (lf 135247849373732) (lf 112711552835723)) (node (lf 31339772796967) (lf 7822122127965194256400) (lf 31339772796967) (lf 31339772796967)) (node (lf 134705007206549) (lf 9371927866530652176424) (lf 134705007206549) (lf 134705007206549)) (node (lf 9445854497302812229816) (lf 1107996569813041226) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 117110136348821) (lf 981874339568369694) (lf 107759119401010) (lf 117110136348821)) (node (lf 9298010295745849426076) (lf 7527046284777389129752) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 138003542139083) (lf 7896107283534492270646) (lf 138003542139083) (lf 138003542139083)) (node (lf 3350935) (lf 74773770321928) (lf 3350935) (lf 3350935))) (node (node (lf 8117414157133615890572) (lf 1135002774548742190) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 43435608825863) (lf 6641602571436743295004) (lf 43435608825863) (lf 43435608825863)) (node (lf 729121) (lf 88520081588236) (lf 729121) (lf 729121)) (node (lf 3522863) (lf 675618011847245838) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1543626759) (lf 3391869) (lf 9076897043945958047764) (lf 1543626759)) (node (lf 11879702671) (lf 1080977171206242382) (lf 11879702671) (lf 11879702671)) (node (lf 14027448525) (lf 7896125284738862252062) (lf 14027448525) (lf 14027448525)) (node (lf 68727329169461) (lf 8657453094) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 43433863553039) (lf 1116982327987077144) (lf 135247849635876) (lf 43433863553039)) (node (lf 135252279746710) (lf 9297915697060171284496) (lf 135252279746710) (lf 135252279746710)) (node (lf 103366625961301253300994070) (lf 963872586382098476) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1144052860663316666) (lf 630578717038575624) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 10256777031044749778950) (lf 900812295390167080) (lf 134148204068914) (lf 10256777031044749778950)) (node (lf 17114325167) (lf 7896026202248525037592) (lf 17114325167) (lf 17114325167)) (node (lf 6241820749) (lf 1144031965579558998) (lf 6241820749) (lf 6241820749)) (node (lf 3457297) (lf 909801898499457032) (lf 3457297) (lf 3457297))) (node (node (lf 8191210140627843072142) (lf 981891933230809140) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 118761216090308) (lf 8043591149838238384156) (lf 118761216090308) (lf 118761216090308)) (node (lf 1876163) (lf 88520215789582) (lf 1876163) (lf 1876163)) (node (lf 3547567) (lf 882783596988366862) (lf 3547567) (lf 3547567)))) (node (node (node (lf 40134926082057) (lf 734173610343907344) (lf 1107967979624382486) (lf 40134926082057)) (node (lf 11879702673) (lf 1080981571400237142) (lf 11879702673) (lf 11879702673)) (node (lf 185823505596499) (lf 9371756729744811786280) (lf 185823505596499) (lf 185823505596499)) (node (lf 2023543) (lf 17247551538) (lf 2023543) (lf 2023543))) (node (node (lf 1187857) (lf 900827138327379996) (lf 115454224252966) (lf 1187857)) (node (lf 12416639129) (lf 9298239956233342550032) (lf 12416639129) (lf 12416639129)) (node (lf 1777753) (lf 7600959373956556062766) (lf 1777753) (lf 1777753)) (node (lf 16980549821) (lf 666607514997129224) (lf 16980549821) (lf 16980549821))) (node (node (lf 84628054252200188107194376) (lf 810742501865848876) (lf 111057654333510) (lf 84628054252200188107194376)) (node (lf 1564857) (lf 7822347312344609701912) (lf 1564857) (lf 1564857)) (node (lf 9298154428528259072156) (lf 8043744298613848326220) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3277083) (lf 9076464693983683182604) (lf 3277083) (lf 3277083))) (node (node (lf 1315079681447600132) (lf 1116992774085738550) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 981896882577490058) (lf 7896107269240841109532) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 7584161865) (lf 88520618459156) (lf 7584161865) (lf 7584161865)) (node (lf 3359055) (lf 7748308132271480815636) (lf 3359055) (lf 3359055)))) (node (node (node (lf 9597722763) (lf 954852740864573456) (lf 1107967979624644630) (lf 9597722763)) (node (lf 64325524299827) (lf 1144052854756982908) (lf 64325524299827) (lf 64325524299827)) (node (lf 102762974726246480931749908) (lf 9371846801737359360040) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1144050661371822294) (lf 1098986072023400516) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 7674566190327676371080) (lf 783715955963707422) (lf 137447141326886) (lf 7674566190327676371080)) (node (lf 4094074925) (lf 6346391613663047041048) (lf 4094074925) (lf 4094074925)) (node (lf 16711885013) (lf 9371846808334429126708) (lf 16711885013) (lf 16711885013)) (node (lf 1056895) (lf 9076473698983914684424) (lf 1056895) (lf 1056895))) (node (node (lf 18925436958) (lf 1116987276527599660) (lf 9224480037820018114642) (lf 18925436958)) (node (lf 1613893) (lf 7600770212876601507868) (lf 1613893) (lf 1613893)) (node (lf 14967038159) (lf 74775448043528) (lf 14967038159) (lf 14967038159)) (node (lf 3227941) (lf 76972793675788) (lf 3227941) (lf 3227941))) (node (node (lf 26940786647049) (lf 139650460311678) (lf 26940786647049) (lf 26940786647049)) (node (lf 114912724033677) (lf 6641584558137745408030) (lf 114912724033677) (lf 114912724033677)) (node (lf 138554573095084) (lf 1125988427461771284) (lf 138554573095084) (lf 138554573095084)) (node (lf 3318163) (lf 81368558387220) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 1335429) (lf 3490145) (lf 1107966880112754708) (lf 1335429)) (node (lf 89464347826477860678582280) (lf 954873085252239432) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 14832738445) (lf 7527046288075924013086) (lf 14832738445) (lf 14832738445)) (node (lf 17114734767) (lf 882794047717539862) (lf 17114734767) (lf 17114734767))) (node (node (lf 24740957921293) (lf 981891930814890000) (lf 9002956946363166375958) (lf 24740957921293)) (node (lf 64324987297813) (lf 837753103238496272) (lf 64324987297813) (lf 64324987297813)) (node (lf 121510330785989) (lf 9371864816135868874792) (lf 121510330785989) (lf 121510330785989)) (node (lf 2039929) (lf 111059332055110) (lf 2039929) (lf 2039929))) (node (node (lf 15944596496389) (lf 102265521422366) (lf 1126010965704917030) (lf 15944596496389)) (node (lf 8389107741) (lf 6346436649659320827928) (lf 8389107741) (lf 8389107741)) (node (lf 9150562459341049888920) (lf 8043735278220454035508) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 2105597) (lf 74771488604168) (lf 2105597) (lf 2105597))) (node (node (lf 4093878285) (lf 102266259660846) (lf 4093878285) (lf 4093878285)) (node (lf 1459208065542299652) (lf 6346436651858344083484) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 17114587295) (lf 74773770280968) (lf 17114587295) (lf 17114587295)) (node (lf 3506473) (lf 76972793839628) (lf 3506473) (lf 3506473)))) (node (node (node (lf 9463472261) (lf 3424633) (lf 81370840350740) (lf 9463472261)) (node (lf 3020201997) (lf 981896882039767116) (lf 3020201997) (lf 3020201997)) (node (lf 1712209) (lf 963872585442574366) (lf 1712209) (lf 1712209)) (node (lf 16174948529) (lf 6979616801) (lf 16174948529) (lf 16174948529))) (node (node (lf 112711552966797) (lf 102265521373208) (lf 134148203626532) (lf 112711552966797)) (node (lf 30239992635415) (lf 837756401773428752) (lf 30239992635415) (lf 30239992635415)) (node (lf 9002984002601856041108) (lf 837768498280562732) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 207816020156506) (lf 1108000967859552338) (lf 207816020156506) (lf 207816020156506))) (node (node (lf 954862087519248516) (lf 1135014319085289502) (lf 6979895346) (lf 954862087519248516)) (node (lf 4228243487) (lf 9371720692151699734552) (lf 4228243487) (lf 4228243487)) (node (lf 9224371956933029675210) (lf 963880283903017032) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3358983) (lf 74771488718856) (lf 3358983) (lf 3358983))) (node (node (lf 4228112399) (lf 107214867431476) (lf 4228112399) (lf 4228112399)) (node (lf 5302181895) (lf 7822194192156302082076) (lf 5302181895) (lf 5302181895)) (node (lf 1827025) (lf 88520081850380) (lf 1827025) (lf 1827025)) (node (lf 3326259) (lf 9076473702282449567758) (lf 3326259) (lf 3326259)))) (node (node (node (lf 4765048839) (lf 3539325) (lf 909809593067274262) (lf 4765048839)) (node (lf 3288719401) (lf 963886881576763476) (lf 3288719401) (lf 3288719401)) (node (lf 16174948557) (lf 7822194198753371848744) (lf 16174948557) (lf 16174948557)) (node (lf 139104664576213) (lf 111055640772641) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 87420906365067) (lf 756694358065217564) (lf 1126010965704917028) (lf 87420906365067)) (node (lf 3825655849) (lf 7527082309176361648144) (lf 3825655849) (lf 3825655849)) (node (lf 135804250415255) (lf 7896125292435443646508) (lf 135804250415255) (lf 135804250415255)) (node (lf 14020102025499227619420) (lf 5534662808028219293704) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 118209782210711) (lf 954855490918711336) (lf 909834881834991684) (lf 118209782210711)) (node (lf 516129) (lf 954865385785163800) (lf 516129) (lf 516129)) (node (lf 8389369885) (lf 1117024661466447984) (lf 8389369885) (lf 8389369885)) (node (lf 3293461) (lf 1107960283043528712) (lf 3293461) (lf 3293461))) (node (node (lf 270353) (lf 1144021519816441908) (lf 270353) (lf 270353)) (node (lf 972891882211803272) (lf 900822190525055004) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 133056209371298) (lf 78070023462926) (lf 133056209371298) (lf 133056209371298)) (node (lf 3424585) (lf 9224281842053018107918) (lf 3424585) (lf 3424585)))) (node (node (node (lf 110510650499205) (lf 783715955024183312) (lf 1098960780235522070) (lf 110510650499205)) (node (lf 11879653521) (lf 1144031966183538774) (lf 11879653521) (lf 11879653521)) (node (lf 1089990970819895490) (lf 7896026211044618059816) (lf 1089990970819895490) (lf 1089990970819895490)) (node (lf 8523800663) (lf 135247849472033) (lf 8523800663) (lf 8523800663))) (node (node (lf 82209907429036952849072136) (lf 954870333855924252) (lf 107756837699622) (lf 82209907429036952849072136)) (node (lf 12416524441) (lf 6641530511643681980440) (lf 12416524441) (lf 12416524441)) (node (lf 5973385289) (lf 7527091336166825705524) (lf 5973385289) (lf 5973385289)) (node (lf 115457138711704186634616894) (lf 9002677715489687502856) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 119307280507017) (lf 900814494413422636) (lf 134148204068934) (lf 119307280507017)) (node (lf 1548465) (lf 9298113859841822457880) (lf 1548465) (lf 1548465)) (node (lf 6376087583) (lf 8855401042256591503444) (lf 6376087583) (lf 6376087583)) (node (lf 3440925) (lf 76970511859724) (lf 3440925) (lf 3440925))) (node (node (lf 3691323431) (lf 112162669617228) (lf 3691323431) (lf 3691323431)) (node (lf 42336231399437) (lf 8043699236229295472668) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129453998121) (lf 81368558346260) (lf 62129453998121) (lf 62129453998121)) (node (lf 3277139) (lf 81367216193556) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 106663500660868) (lf 3375473) (lf 945837291111596052) (lf 106663500660868)) (node (lf 11812544648) (lf 981894683016511560) (lf 11812544648) (lf 11812544648)) (node (lf 52232104534031) (lf 7379481342685233922078) (lf 52232104534031) (lf 52232104534031)) (node (lf 17047617710) (lf 141297311350806) (lf 17047617710) (lf 17047617710))) (node (node (lf 42334217805837) (lf 1144003925214478352) (lf 9076897045045469675542) (lf 42334217805837)) (node (lf 103366442524820) (lf 7895891089861657165840) (lf 103366442524820) (lf 103366442524820)) (node (lf 117112149942421) (lf 8043735271623384268840) (lf 117112149942421) (lf 117112149942421)) (node (lf 113643749955257345633878072) (lf 134151224066118) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 46732801155093) (lf 918823944785068062) (lf 1126015363751493670) (lf 46732801155093)) (node (lf 16980091067) (lf 7379454317788934766616) (lf 16980091067) (lf 16980091067)) (node (lf 8255152219) (lf 9371927873127721943092) (lf 8255152219) (lf 8255152219)) (node (lf 3219847) (lf 1098953083654012936) (lf 3219847) (lf 3219847))) (node (node (lf 121506572181645) (lf 954858789453594670) (lf 121506572181645) (lf 121506572181645)) (node (lf 125908377247941) (lf 7527028272577902870556) (lf 125908377247941) (lf 125908377247941)) (node (lf 778321) (lf 725157614727577612) (lf 778321) (lf 778321)) (node (lf 3260715) (lf 1107962482066784268) (lf 3260715) (lf 3260715)))) (node (node (node (lf 13221601413) (lf 3539321) (lf 9002920916466635718676) (lf 13221601413)) (node (lf 12684992653) (lf 1135019269370642508) (lf 12684992653) (lf 12684992653)) (node (lf 5436465169) (lf 1135009371282964510) (lf 5436465169) (lf 5436465169)) (node (lf 16846348531) (lf 134151224066084) (lf 16846348531) (lf 16846348531))) (node (node (lf 7527046286980976582794) (lf 918823944382414872) (lf 909834881834975268) (lf 7527046286980976582794)) (node (lf 93694038668630720082395158) (lf 7895918111459421437968) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 48934106488855) (lf 9371756731943835041836) (lf 48934106488855) (lf 48934106488855)) (node (lf 140204713140411) (lf 135247849914401) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 47830836387863) (lf 783718705078321192) (lf 111057654333490) (lf 47830836387863)) (node (lf 12819325103) (lf 7379508360984463310872) (lf 12819325103) (lf 12819325103)) (node (lf 1126020867820241098) (lf 981896881435787340) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3244301) (lf 1107960283043086344) (lf 3244301) (lf 3244301))) (node (node (lf 105014031999119) (lf 918841538447507508) (lf 105014031999119) (lf 105014031999119)) (node (lf 40136939708425) (lf 837765198671888412) (lf 40136939708425) (lf 40136939708425)) (node (lf 1810641) (lf 88520082128908) (lf 1810641) (lf 1810641)) (node (lf 3350935) (lf 1107963581577854990) (lf 3350935) (lf 3350935)))) (node (node (node (lf 22541129293831) (lf 3441023) (lf 1107967979624366102) (lf 22541129293831)) (node (lf 3288702993) (lf 1117009266760155220) (lf 3288702993) (lf 3288702993)) (node (lf 16174948497) (lf 7822203205952626606120) (lf 16174948497) (lf 16174948497)) (node (lf 136905641074869) (lf 6979633185) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 113811198713999) (lf 783715955829489692) (lf 1126015363751493668) (lf 113811198713999)) (node (lf 3825639449) (lf 7822320286348798918672) (lf 3825639449) (lf 3825639449)) (node (lf 135804653068439) (lf 8043735273822407524396) (lf 135804653068439) (lf 135804653068439)) (node (lf 14020102025498824769596) (lf 7748272096877392019464) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 117659959279767) (lf 981891932425502760) (lf 9002920942854914785348) (lf 117659959279767)) (node (lf 466993) (lf 7600959361861928157208) (lf 466993) (lf 466993)) (node (lf 14832853149) (lf 8855392028460266979400) (lf 14832853149) (lf 14832853149)) (node (lf 3408153) (lf 9076437672385918910476) (lf 3408153) (lf 3408153))) (node (node (lf 1319057) (lf 927841589735833654) (lf 1319057) (lf 1319057)) (node (lf 181425459003467) (lf 981886983817871388) (lf 181425459003467) (lf 181425459003467)) (node (lf 974953) (lf 88520216346638) (lf 974953) (lf 974953)) (node (lf 3162443) (lf 9224317870850037137422) (lf 3162443) (lf 3162443)))) (node (node (node (lf 110512261177481) (lf 102265521307664) (lf 7748515298953851863062) (lf 110512261177481)) (node (lf 20535738419) (lf 1135026963804553306) (lf 20535738419) (lf 20535738419)) (node (lf 51132995625029) (lf 1144016571208810536) (lf 51132995625029) (lf 51132995625029)) (node (lf 140204444672243) (lf 141300398080068) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 114908697059469) (lf 1080953531236483100) (lf 1098986069003108390) (lf 114908697059469)) (node (lf 12752224443) (lf 7600761203478323494936) (lf 12752224443) (lf 12752224443)) (node (lf 5973286937) (lf 900822192135667764) (lf 5973286937) (lf 5973286937)) (node (lf 140204578889951) (lf 675614713446580232) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 119309428007049) (lf 927836092177694764) (lf 1126035154961088582) (lf 119309428007049)) (node (lf 1515681) (lf 9298239960631389061144) (lf 1515681) (lf 1515681)) (node (lf 8523604047) (lf 725156514947497992) (lf 8523604047) (lf 8523604047)) (node (lf 3408159) (lf 76969169698828) (lf 3408159) (lf 3408159))) (node (node (lf 3691307015) (lf 117660831924310) (lf 3691307015) (lf 3691307015)) (node (lf 14027432139) (lf 8043735265026314502172) (lf 14027432139) (lf 14027432139)) (node (lf 16980517069) (lf 945844442366623764) (lf 16980517069) (lf 16980517069)) (node (lf 3424597) (lf 945837291111481364) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 2483101701) (lf 3506545) (lf 1125981278890770452) (lf 2483101701)) (node (lf 19998818348) (lf 1135017070347386952) (lf 19998818348) (lf 19998818348)) (node (lf 14027448523) (lf 7379508364282998194206) (lf 14027448523) (lf 14027448523)) (node (lf 1974385) (lf 10804936740) (lf 1974385) (lf 1974385))) (node (node (lf 86321394720907) (lf 756694357796782104) (lf 4697931812) (lf 86321394720907)) (node (lf 134153036538004) (lf 837755302261784592) (lf 134153036538004) (lf 134153036538004)) (node (lf 134704738771093) (lf 8855401018067335692328) (lf 134704738771093) (lf 134704738771093)) (node (lf 136905641107641) (lf 141304022384710) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 99516339658901) (lf 954870333990141982) (lf 1108019656671526950) (lf 99516339658901)) (node (lf 12684992669) (lf 6641602569237720039448) (lf 12684992669) (lf 12684992669)) (node (lf 8255135819) (lf 963872587053187126) (lf 8255135819) (lf 8255135819)) (node (lf 3293443) (lf 74771488620552) (lf 3293443) (lf 3293443))) (node (node (lf 990879889489035404) (lf 981880387217866798) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 8412670170696942895236) (lf 8043537106642709839900) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 761889) (lf 725162012774154252) (lf 761889) (lf 761889)) (node (lf 3506477) (lf 666610814874189838) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1543577607) (lf 3309947) (lf 9076743921558627172372) (lf 1543577607)) (node (lf 4228243495) (lf 963883580894396494) (lf 4228243495) (lf 4228243495)) (node (lf 7583965257) (lf 7896107270340352737310) (lf 7583965257) (lf 7583965257)) (node (lf 68727597867093) (lf 137449758998564) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 17043571204103) (lf 963859940656201752) (lf 1126007667169984548) (lf 17043571204103)) (node (lf 104465954168982) (lf 7527028265980833103888) (lf 104465954168982) (lf 104465954168982)) (node (lf 65426781003799) (lf 8043600165833586163756) (lf 65426781003799) (lf 65426781003799)) (node (lf 140204578660539) (lf 1108019656671526945) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 47832447049751) (lf 878301994170105896) (lf 1098993765584617522) (lf 47832447049751)) (node (lf 12819292319) (lf 9371756720948718764056) (lf 12819292319) (lf 12819292319)) (node (lf 6241869901) (lf 981901279482298452) (lf 6241869901) (lf 6241869901)) (node (lf 3375377) (lf 74773770584072) (lf 3375377) (lf 3375377))) (node (node (lf 999887088878010510) (lf 963869287243235380) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 99135754527527676485877768) (lf 7527082315773431414812) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1712289) (lf 725160913396727822) (lf 1712289) (lf 1712289)) (node (lf 3473729) (lf 78070023602190) (lf 3473729) (lf 3473729)))) (node (node (node (lf 22541666230281) (lf 734170311808974864) (lf 909809593067290646) (lf 22541666230281)) (node (lf 7583703057) (lf 1144030866671910996) (lf 7583703057) (lf 7583703057)) (node (lf 1522266157846528083) (lf 7822230227550390878248) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 9298276040563618513076) (lf 107762944606258) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 927837190414786698) (lf 102265521405980) (lf 107756703334438) (lf 927837190414786698)) (node (lf 8120639513) (lf 9371846788543219826704) (lf 8120639513) (lf 8120639513)) (node (lf 1108004270019068054) (lf 7527082325669036064814) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 16980599005) (lf 5534689829625983565832) (lf 16980599005) (lf 16980599005))) (node (node (lf 84628054144109948558278664) (lf 1144006675268616232) (lf 9224317900536851087428) (lf 84628054144109948558278664)) (node (lf 1056817) (lf 8855337958876459368472) (lf 1056817) (lf 1056817)) (node (lf 16980353229) (lf 9298239987019668127816) (lf 16980353229) (lf 16980353229)) (node (lf 3522841) (lf 666609715362562060) (lf 3522841) (lf 3522841))) (node (node (lf 29140078338053) (lf 963877534855512118) (lf 29140078338053) (lf 29140078338053)) (node (lf 981897982156300482) (lf 1144016570403504156) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 974887) (lf 725162013311025172) (lf 974887) (lf 974887)) (node (lf 3391821) (lf 675621311321653268) (lf 3391821) (lf 3391821)))) (node (node (node (lf 900812294115631236) (lf 918823943845543952) (lf 945838390623387670) (lf 900812294115631236)) (node (lf 31339638579221) (lf 1135039058432458864) (lf 31339638579221) (lf 31339638579221)) (node (lf 64327135043605) (lf 8855337967672552390696) (lf 64327135043605) (lf 64327135043605)) (node (lf 140204444672183) (lf 107762944901188) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 97316510998665) (lf 756694358199435294) (lf 6979895334) (lf 97316510998665)) (node (lf 16778756283) (lf 8855139800492854706200) (lf 16778756283) (lf 16778756283)) (node (lf 16711885015) (lf 1144016572014116916) (lf 16711885015) (lf 16711885015)) (node (lf 17114783967) (lf 7453160220494521352200) (lf 17114783967) (lf 17114783967))) (node (node (lf 6107160605) (lf 963877534184423468) (lf 1098993765584797778) (lf 6107160605)) (node (lf 1614019) (lf 837756402578735132) (lf 1614019) (lf 1614019)) (node (lf 14967070927) (lf 725162012505718792) (lf 14967070927) (lf 14967070927)) (node (lf 3522847) (lf 1098955282677284876) (lf 3522847) (lf 3522847))) (node (node (lf 22542605918217) (lf 131954483085424) (lf 22542605918217) (lf 22542605918217)) (node (lf 121509793849485) (lf 9371909845535072895004) (lf 121509793849485) (lf 121509793849485)) (node (lf 15369609389) (lf 1098966829697499156) (lf 15369609389) (lf 15369609389)) (node (lf 3473751) (lf 1125981278890655764) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 4630618117) (lf 3342709) (lf 882786897804951572) (lf 4630618117)) (node (lf 1417261) (lf 954875284275494988) (lf 1417261) (lf 1417261)) (node (lf 122609439694991) (lf 900822190659272734) (lf 122609439694991) (lf 122609439694991)) (node (lf 13577380161131920359472) (lf 10805100580) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 95118293082253) (lf 783715955561054232) (lf 107756703334436) (lf 95118293082253)) (node (lf 31339772796951) (lf 7895909104260166680592) (lf 31339772796951) (lf 31339772796951)) (node (lf 134704470204565) (lf 9298239969427482083368) (lf 134704470204565) (lf 134704470204565)) (node (lf 1153058410315055288) (lf 1126010968322555978) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 810733705035423876) (lf 981891931754414110) (lf 1098986069003108402) (lf 810733705035423876)) (node (lf 1564735) (lf 7600833261072361553944) (lf 1564735) (lf 1564735)) (node (lf 122610245066955) (lf 8043681236124437119030) (lf 122610245066955) (lf 122610245066955)) (node (lf 3449251) (lf 1098953083654029320) (lf 3449251) (lf 3449251))) (node (node (lf 1302559) (lf 1144009973803499566) (lf 1302559) (lf 1302559)) (node (lf 5839069255) (lf 6715389547731715719196) (lf 5839069255) (lf 5839069255)) (node (lf 663585) (lf 88520081686540) (lf 663585) (lf 663585)) (node (lf 3162419) (lf 675618011981463566) (lf 3162419) (lf 3162419)))) (node (node (node (lf 2617368583) (lf 3416479) (lf 9224470996535902896148) (lf 2617368583)) (node (lf 12819226767) (lf 1117005968225271886) (lf 12819226767) (lf 12819226767)) (node (lf 14027448521) (lf 8043744273325080887326) (lf 14027448521) (lf 14027448521)) (node (lf 1675407239156768852) (lf 107762944606246) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 25840603750407) (lf 1134996726496591896) (lf 137447141326884) (lf 25840603750407)) (node (lf 1107989974287310998) (lf 837764098354937872) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 103367511432038939215151126) (lf 981886984891613228) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1135045111048782010) (lf 630578717172793352) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 84023517546408279848181766) (lf 900827139132686376) (lf 135247849914418) (lf 84023517546408279848181766)) (node (lf 17114325151) (lf 8043600154838469885976) (lf 17114325151) (lf 17114325151)) (node (lf 8389369941) (lf 1080983769819512922) (lf 8389369941) (lf 8389369941)) (node (lf 3490065) (lf 945830695518486536) (lf 3490065) (lf 3490065))) (node (node (lf 1318945) (lf 1080962877555081268) (lf 1318945) (lf 1318945)) (node (lf 972891882211803272) (lf 9371756723147742019612) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 1876131) (lf 78073982910478) (lf 1876131) (lf 1876131)) (node (lf 3178821) (lf 78072305467406) (lf 3178821) (lf 3178821)))) (node (node (node (lf 79791760605864921497911300) (lf 878288798419763216) (lf 1125982378402299926) (lf 79791760605864921497911300)) (node (lf 16174686383) (lf 1117010366271782998) (lf 16174686383) (lf 16174686383)) (node (lf 120410953392339) (lf 837769597523771432) (lf 120410953392339) (lf 120410953392339)) (node (lf 8523817079) (lf 111055640870945) (lf 8523817079) (lf 8523817079))) (node (node (lf 44531361882121) (lf 918823944650850332) (lf 6979731494) (lf 44531361882121)) (node (lf 16711622839) (lf 5829873772398985314328) (lf 16711622839) (lf 16711622839)) (node (lf 5973401685) (lf 7822320302841473335342) (lf 5973401685) (lf 5973401685)) (node (lf 16980353213) (lf 7231790284410349322248) (lf 16980353213) (lf 16980353213))) (node (node (lf 84122774184073) (lf 878300894926897196) (lf 1126010965704917062) (lf 84122774184073)) (node (lf 1564849) (lf 7896134288639582126104) (lf 1564849) (lf 1564849)) (node (lf 1826911) (lf 9371909871923351961676) (lf 1826911) (lf 1826911)) (node (lf 3293467) (lf 675616916899020812) (lf 3293467) (lf 3293467))) (node (node (lf 30239724216359) (lf 1135007172595253302) (lf 30239724216359) (lf 30239724216359)) (node (lf 981897982089117834) (lf 8855337961075482624028) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 8121032777) (lf 141297176592404) (lf 8121032777) (lf 8121032777)) (node (lf 3440975) (lf 675621314945531924) (lf 3440975) (lf 3440975)))) (node (node (node (lf 13624254603) (lf 954870333050617872) (lf 7748542320551616135190) (lf 13624254603)) (node (lf 29140480991253) (lf 1144052856904466556) (lf 29140480991253) (lf 29140480991253)) (node (lf 102762974726248130400518164) (lf 7600977385056530694184) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1144050661371822262) (lf 1107993268392067105) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 7674638256168252850316) (lf 878297595452440606) (lf 945866977925742630) (lf 7674638256168252850316)) (node (lf 4094074909) (lf 6641539518842936737816) (lf 4094074909) (lf 4094074909)) (node (lf 14564368537) (lf 7822338320538517733428) (lf 14564368537) (lf 14564368537)) (node (lf 1056893) (lf 9224047651573859532808) (lf 1056893) (lf 1056893))) (node (node (lf 1286173) (lf 1135001675037114412) (lf 1286173) (lf 1286173)) (node (lf 46734412161093) (lf 7895918118056491204636) (lf 46734412161093) (lf 46734412161093)) (node (lf 17114587351) (lf 88519813251080) (lf 17114587351) (lf 17114587351)) (node (lf 3260709) (lf 1098955282677383180) (lf 3260709) (lf 3260709))) (node (node (lf 57727649128485) (lf 918844286085726280) (lf 57727649128485) (lf 57727649128485)) (node (lf 14027432077) (lf 7379454321087469649950) (lf 14027432077) (lf 14027432077)) (node (lf 131956697825452) (lf 82465788272662) (lf 131956697825452) (lf 131956697825452)) (node (lf 3375457) (lf 909808493555662868) (lf 3375457) (lf 3375457)))))) (node (node (node (node (node (lf 1597573) (lf 3514795) (lf 882786895388885012) (lf 1597573)) (node (lf 89464347826477860678565896) (lf 963880282359513160) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 8117504253868195217548) (lf 7600833264370896437278) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16174932143) (lf 882787998994300950) (lf 16174932143) (lf 16174932143))) (node (node (lf 42333143965709) (lf 1080953530431176720) (lf 9076743922658138800150) (lf 42333143965709)) (node (lf 93091568025198314593337364) (lf 7379382255796850196496) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134705007206611) (lf 8855364989270316662824) (lf 134705007206611) (lf 134705007206611)) (node (lf 66528440393833) (lf 115459526115398) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 29139004497941) (lf 107214867251230) (lf 115455700910118) (lf 29139004497941)) (node (lf 12685107381) (lf 6641584554839210524696) (lf 12685107381) (lf 12685107381)) (node (lf 1794139) (lf 9150539922645040398388) (lf 1794139) (lf 1794139)) (node (lf 2105593) (lf 909801896485879816) (lf 2105593) (lf 2105593))) (node (node (lf 6241361933) (lf 900815593925050414) (lf 6241361933) (lf 6241361933)) (node (lf 1459212463588810756) (lf 6641584557038233780252) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 9371950412022486253726) (lf 88519813693448) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3522857) (lf 1098955282677547020) (lf 3522857) (lf 3522857)))) (node (node (node (lf 10000343173) (lf 3449251) (lf 1098959680724058132) (lf 10000343173)) (node (lf 26941055082509) (lf 1080976071694614604) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436465229) (lf 981886983952089118) (lf 5436465229) (lf 5436465229)) (node (lf 16577896691) (lf 10805379108) (lf 16577896691) (lf 16577896691))) (node (node (lf 6346382602072256233604) (lf 107214867202072) (lf 135247849472036) (lf 6346382602072256233604)) (node (lf 65424633258023) (lf 7379409277394614468624) (lf 65424633258023) (lf 65424633258023)) (node (lf 9003002017000365523092) (lf 7527082324569524437036) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 207816154374234) (lf 1126015366369067090) (lf 207816154374234) (lf 207816154374234))) (node (node (lf 1237015) (lf 1144003926154002462) (lf 134148203790386) (lf 1237015)) (node (lf 8523341871) (lf 7822203197156533583896) (lf 8523341871) (lf 8523341871)) (node (lf 999920078253867210) (lf 981894682412531784) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3178761) (lf 945830694041829384) (lf 3178761) (lf 3178761))) (node (node (lf 6375596047) (lf 900818892459933748) (lf 6375596047) (lf 6375596047)) (node (lf 5839052807) (lf 7895981168451274506268) (lf 5839052807) (lf 5839052807)) (node (lf 2105567) (lf 141296639983628) (lf 2105567) (lf 2105567)) (node (lf 3391797) (lf 9224047654872394416142) (lf 3391797) (lf 3391797)))) (node (node (node (lf 79187223900077411688054791) (lf 3359103) (lf 945838390623109142) (lf 79187223900077411688054791)) (node (lf 3288719377) (lf 981901277938794580) (lf 3288719377) (lf 3288719377)) (node (lf 14027432081) (lf 7895981175048344272936) (lf 14027432081) (lf 14027432081)) (node (lf 134706483601589) (lf 111061479538726) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 113809185431691) (lf 878294296783290396) (lf 115455700910116) (lf 113809185431691)) (node (lf 3825655833) (lf 900822189719748624) (lf 3825655833) (lf 3825655833)) (node (lf 135804653068499) (lf 8043699245025388494892) (lf 135804653068499) (lf 135804653068499)) (node (lf 14020102025499227619388) (lf 639585916427550728) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 100066162573463) (lf 954870334661230632) (lf 107759119417412) (lf 100066162573463)) (node (lf 499769) (lf 963872585039921176) (lf 499769) (lf 499769)) (node (lf 14832853205) (lf 7822347338732888768584) (lf 14832853205) (lf 14832853205)) (node (lf 3211543) (lf 639588115316588556) (lf 3211543) (lf 3211543))) (node (node (lf 1319071) (lf 102266796531766) (lf 1319071) (lf 1319071)) (node (lf 1663051) (lf 918836589034569756) (lf 1663051) (lf 1663051)) (node (lf 2007269) (lf 88520216068110) (lf 2007269) (lf 2007269)) (node (lf 3457353) (lf 945833994053369870) (lf 3457353) (lf 3457353)))) (node (node (node (lf 110511187370117) (lf 810737552788455440) (lf 1107967979624480790) (lf 110511187370117)) (node (lf 16174686377) (lf 1080983768276009050) (lf 16174686377) (lf 16174686377)) (node (lf 1089990970954113218) (lf 900822191330361384) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 8523800631) (lf 107756837699617) (lf 8523800631) (lf 8523800631))) (node (node (lf 82209907429036952849055752) (lf 963859940924637212) (lf 909834881834975270) (lf 82209907429036952849055752)) (node (lf 16711622825) (lf 837755302798655512) (lf 16711622825) (lf 16711622825)) (node (lf 8120901717) (lf 7822239241346715402292) (lf 8120901717) (lf 8120901717)) (node (lf 14093889002893577273406) (lf 9076464691784659927048) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 119309428007063) (lf 900827139401121836) (lf 135247849914438) (lf 119309428007063)) (node (lf 1548449) (lf 9371900836136794882072) (lf 1548449) (lf 1548449)) (node (lf 6376054863) (lf 9298239993616737894484) (lf 6376054863) (lf 6376054863)) (node (lf 3473693) (lf 76972793561100) (lf 3473693) (lf 3473693))) (node (node (lf 2751782919) (lf 113262181245006) (lf 2751782919) (lf 2751782919)) (node (lf 12249052440094493458444) (lf 9371864809538799108124) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 66527500509225) (lf 88520618721300) (lf 66527500509225) (lf 66527500509225)) (node (lf 3293523) (lf 882786895388770324) (lf 3293523) (lf 3293523))))) (node (node (node (node (lf 1089541) (lf 3441009) (lf 81370840186900) (lf 1089541)) (node (lf 12349415560) (lf 1080973872671359048) (lf 12349415560) (lf 12349415560)) (node (lf 12322848423588720623686) (lf 7822203200455068467230) (lf 12322848423588720623686) (lf 12322848423588720623686)) (node (lf 16107815086) (lf 1107967979624341526) (lf 16107815086) (lf 16107815086))) (node (node (lf 9887652997286160605188) (lf 734172511369134104) (lf 9224480004834669281302) (lf 9887652997286160605188)) (node (lf 134153036562613) (lf 9297843639466133225488) (lf 134153036562613) (lf 134153036562613)) (node (lf 134704470319253) (lf 9298113868637915480104) (lf 134704470319253) (lf 134704470319253)) (node (lf 136905775554777) (lf 141303619682374) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 46732801187861) (lf 918841536971112478) (lf 134148204068902) (lf 46732801187861)) (node (lf 12685058221) (lf 7822176175558769311768) (lf 12685058221) (lf 12685058221)) (node (lf 67626072694859) (lf 900822192269885494) (lf 67626072694859) (lf 67626072694859)) (node (lf 3227907) (lf 1107960283042971656) (lf 3227907) (lf 3227907))) (node (node (lf 121508719730837) (lf 954870335063883822) (lf 121508719730837) (lf 121508719730837)) (node (lf 8412670172896167502018) (lf 7600815248872875294748) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 778273) (lf 725160913262510092) (lf 778273) (lf 778273)) (node (lf 3309867) (lf 9076897039547911536652) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13221666949) (lf 3187075) (lf 9076707892761608142868) (lf 13221666949)) (node (lf 103365905588364) (lf 1144026466477916236) (lf 103365905588364) (lf 103365905588364)) (node (lf 5436448841) (lf 1144016570537721886) (lf 5436448841) (lf 5436448841)) (node (lf 16577880275) (lf 134149076582436) (lf 16577880275) (lf 16577880275))) (node (node (lf 7527046286980775231620) (lf 927831143637172248) (lf 945863679390810148) (lf 7527046286980775231620)) (node (lf 93696104730989123407757334) (lf 8043492064049366286352) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 52232641470487) (lf 7527091331768779194412) (lf 52232641470487) (lf 52232641470487)) (node (lf 139105067229403) (lf 135250735710312) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 47832447000599) (lf 810740302842593320) (lf 1098989367538040882) (lf 47832447000599)) (node (lf 12819325087) (lf 7527082313574408159256) (lf 12819325087) (lf 12819325087)) (node (lf 1126021967331868874) (lf 1144026468021420108) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3260685) (lf 882780298453483528) (lf 3260685) (lf 3260685))) (node (node (lf 122606218043535) (lf 927840490224205876) (lf 122606218043535) (lf 122606218043535)) (node (lf 57729259986953) (lf 6715425576528734748700) (lf 57729259986953) (lf 57729259986953)) (node (lf 1810593) (lf 141296640262156) (lf 1810593) (lf 1810593)) (node (lf 3375425) (lf 78070023503886) (lf 3375425) (lf 3375425)))) (node (node (node (lf 40133852209159) (lf 3473791) (lf 1125982378402283542) (lf 40133852209159)) (node (lf 7583703085) (lf 1135023665269669972) (lf 7583703085) (lf 7583703085)) (node (lf 8855378520966094717072) (lf 6715425583125804515368) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 139104664461525) (lf 10805379110) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 113811198828687) (lf 810737553593761820) (lf 135247849914404) (lf 113811198828687)) (node (lf 8120639541) (lf 7896107262643771342864) (lf 8120639541) (lf 8120639541)) (node (lf 1108007568621101266) (lf 9371900847131911159852) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 16980599029) (lf 639585920856735752) (lf 16980599029) (lf 16980599029))) (node (node (lf 1253401) (lf 1080956280485314600) (lf 9224281871739832057924) (lf 1253401)) (node (lf 466977) (lf 7822320290746845429784) (lf 466977) (lf 466977)) (node (lf 14832804045) (lf 9298113886230101524552) (lf 14832804045) (lf 14832804045)) (node (lf 3424537) (lf 666609713080860684) (lf 3424537) (lf 3424537))) (node (node (lf 29140078370853) (lf 954863187500105782) (lf 29140078370853) (lf 29140078370853)) (node (lf 181425459019851) (lf 1080966175620202524) (lf 181425459019851) (lf 181425459019851)) (node (lf 860231) (lf 141296774479886) (lf 860231) (lf 860231)) (node (lf 3244363) (lf 1107963581578412046) (lf 3244363) (lf 3244363)))) (node (node (node (lf 110512261243017) (lf 107214867136528) (lf 9002893895968383074326) (lf 110512261243017)) (node (lf 20535754803) (lf 1144034163059310682) (lf 20535754803) (lf 20535754803)) (node (lf 64327135158341) (lf 7600959370658021179432) (lf 64327135158341) (lf 64327135158341)) (node (lf 136905775538391) (lf 909834887673495620) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 97316511015049) (lf 1116982328255512604) (lf 1107993268392067110) (lf 97316511015049)) (node (lf 137451705696443) (lf 7822122132363240767512) (lf 137451705696443) (lf 137451705696443)) (node (lf 8120901657) (lf 954865387664212020) (lf 8120901657) (lf 8120901657)) (node (lf 140204578889919) (lf 675614714251886600) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 7969822190145161576596) (lf 954857689941966892) (lf 9076743951245441122378) (lf 7969822190145161576596)) (node (lf 1450145) (lf 6198817663272125448220) (lf 1450145) (lf 1450145)) (node (lf 6375989279) (lf 630578723279699976) (lf 6375989279) (lf 6375989279)) (node (lf 3440927) (lf 882782497342275596) (lf 3440927) (lf 3440927))) (node (node (lf 1384489) (lf 119859251011674) (lf 1384489) (lf 1384489)) (node (lf 13758980293) (lf 8855392004271011168284) (lf 13758980293) (lf 13758980293)) (node (lf 16980517037) (lf 945837294265974804) (lf 16980517037) (lf 16980517037)) (node (lf 3539285) (lf 81370840072212) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 4630585349) (lf 3539313) (lf 882786895523250196) (lf 4630585349)) (node (lf 19998818348) (lf 1144024267454660680) (lf 19998818348) (lf 19998818348)) (node (lf 114912858300559) (lf 7896017198347805163550) (lf 114912858300559) (lf 114912858300559)) (node (lf 1657395039200673872) (lf 107756703219745) (lf 1657395039200673872) (lf 1657395039200673872))) (node (node (lf 112709673787531) (lf 878294296514854936) (lf 6979633188) (lf 112709673787531)) (node (lf 1098981675520925844) (lf 7379400270195359711248) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 134705007206597) (lf 9298122875837170237480) (lf 134705007206597) (lf 134705007206597)) (node (lf 1153058410315284696) (lf 111061479784522) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 117108525703317) (lf 963859941058854942) (lf 107756837699634) (lf 117108525703317)) (node (lf 16980091053) (lf 6715389545532692463640) (lf 16980091053) (lf 16980091053)) (node (lf 121510733439179) (lf 981886985562701878) (lf 121510733439179) (lf 121510733439179)) (node (lf 3318163) (lf 909801896485896200) (lf 3318163) (lf 3318163))) (node (node (lf 990895282853224596) (lf 981891932828155950) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 8412670172895966150788) (lf 9297915703657241051164) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 729169) (lf 88520081571852) (lf 729169) (lf 729169)) (node (lf 3359023) (lf 9002677718788222386190) (lf 3359023) (lf 3359023)))) (node (node (node (lf 2617319431) (lf 3342715) (lf 9224317874148572020756) (lf 2617319431)) (node (lf 3154436111) (lf 963883583041880142) (lf 3154436111) (lf 3154436111)) (node (lf 5436416017) (lf 8043681222930297585694) (lf 5436416017) (lf 5436416017)) (node (lf 68727597867061) (lf 3355754529) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 25840603766799) (lf 981874339165716504) (lf 6979895332) (lf 25840603766799)) (node (lf 135252682408119) (lf 7600815242275805528080) (lf 135252682408119) (lf 135252682408119)) (node (lf 65426780905495) (lf 900822191598796844) (lf 65426780905495) (lf 65426780905495)) (node (lf 1144052860663513306) (lf 1108019659557224564) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 47832446984199) (lf 102265857007656) (lf 1108000964973576242) (lf 47832446984199)) (node (lf 17114325175) (lf 837769596450029592) (lf 17114325175) (lf 17114325175)) (node (lf 8389369947) (lf 1144030866067931220) (lf 8389369947) (lf 8389369947)) (node (lf 3408145) (lf 1098953083654291464) (lf 3408145) (lf 3408145))) (node (node (lf 999903581619609750) (lf 963877534721294388) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 114912455598217) (lf 7822230220953321111580) (lf 114912455598217) (lf 114912455598217)) (node (lf 9445732885817342951584) (lf 675618011645919246) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3506497) (lf 78072305303566) (lf 3506497) (lf 3506497)))) (node (node (node (lf 40133852274697) (lf 878285499884830736) (lf 945838390623125526) (lf 40133852274697)) (node (lf 11879702701) (lf 981902377450422358) (lf 11879702701) (lf 11879702701)) (node (lf 185823237144659) (lf 7896017203845363302440) (lf 185823237144659) (lf 185823237144659)) (node (lf 9150688575524852891828) (lf 4698030113) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 927837191354318991) (lf 107214867234844) (lf 4698030118) (lf 927837191354318991)) (node (lf 12416639157) (lf 7822338300747308433424) (lf 12416639157) (lf 12416639157)) (node (lf 1108007568621101206) (lf 7822239238048180518958) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 16980598973) (lf 666607514057605128) (lf 16980598973) (lf 16980598973))) (node (node (lf 84628054252200188107210772) (lf 1144021519011135528) (lf 9224480030123436720196) (lf 84628054252200188107210772)) (node (lf 96718788214909369626001440) (lf 9298059816646293913624) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14832738461) (lf 8043735291414593568844) (lf 14832738461) (lf 14832738461)) (node (lf 3195163) (lf 666609717644263436) (lf 3195163) (lf 3195163))) (node (node (lf 1315075283132653572) (lf 981884785264377910) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 8043708269824413548682) (lf 7600959364060951412764) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 581671) (lf 88520618442772) (lf 581671) (lf 581671)) (node (lf 3440973) (lf 7231799298206673846292) (lf 3440973) (lf 3440973)))) (node (node (node (lf 900812294652502148) (lf 918841536031588368) (lf 82470351978518) (lf 900812294652502148)) (node (lf 33538661834789) (lf 1135043456478969976) (lf 33538661834789) (lf 33538661834789)) (node (lf 102762089264516544363790356) (lf 9150485872852442087464) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 136905775308983) (lf 141300398358596) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 114908697043081) (lf 774708756708950046) (lf 134148203790374) (lf 114908697043081)) (node (lf 16778772667) (lf 9297861658262689251352) (lf 16778772667) (lf 16778772667)) (node (lf 14564384921) (lf 7822320306140008218676) (lf 14564384921) (lf 14564384921)) (node (lf 17114783935) (lf 7748308125674411048968) (lf 17114783935) (lf 17114783935))) (node (node (lf 18924945436) (lf 981891932693938220) (lf 1108000964973756498) (lf 18924945436)) (node (lf 1663171) (lf 7379409283991684235292) (lf 1663171) (lf 1663171)) (node (lf 17114587355) (lf 88519813136392) (lf 17114587355) (lf 17114587355)) (node (lf 3178789) (lf 1107962482066243596) (lf 3178789) (lf 3178789))) (node (node (lf 57727112241189) (lf 136351925428344) (lf 57727112241189) (lf 57727112241189)) (node (lf 13758980237) (lf 9371927859933582409756) (lf 13758980237) (lf 13758980237)) (node (lf 16980222125) (lf 1107966880112713748) (lf 16980222125) (lf 16980222125)) (node (lf 3490135) (lf 81367216209940) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 2483200005) (lf 3252619) (lf 9002893894868871446548) (lf 2483200005)) (node (lf 3288703013) (lf 963882481382768716) (lf 3288703013) (lf 3288703013)) (node (lf 13893197967) (lf 918836589168787486) (lf 13893197967) (lf 13893197967)) (node (lf 13577380161131920359472) (lf 17247551524) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 112710479126669) (lf 810737553325326360) (lf 4698030116) (lf 112710479126669)) (node (lf 34638307680295) (lf 6198817656675055681552) (lf 34638307680295) (lf 34638307680295)) (node (lf 9003002018649834406084) (lf 9372062974519473537064) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1153058410180837560) (lf 115459526295634) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 954848893111279748) (lf 1080953531370700830) (lf 1107993268392067122) (lf 954848893111279748)) (node (lf 4228309039) (lf 7822194189957278826520) (lf 4228309039) (lf 4228309039)) (node (lf 138003676356819) (lf 9371846809433940754486) (lf 138003676356819) (lf 138003676356819)) (node (lf 3482023) (lf 1107960283042988040) (lf 3482023) (lf 3482023))) (node (node (lf 2080563215) (lf 819754099167117364) (lf 2080563215) (lf 2080563215)) (node (lf 4899528711) (lf 837764099160244252) (lf 4899528711) (lf 4899528711)) (node (lf 106390194915959185433296928) (lf 882782497342234636) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3227955) (lf 7231799294908138962958) (lf 3227955) (lf 3227955)))) (node (node (node (lf 4764852231) (lf 3441021) (lf 82465922514966) (lf 4764852231)) (node (lf 104465417232526) (lf 1135020366734786638) (lf 104465417232526) (lf 104465417232526)) (node (lf 16174948559) (lf 6641602578033813061672) (lf 16174948559) (lf 16174948559)) (node (lf 1675405039931916340) (lf 4697931809) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 43432789794823) (lf 1144003925751349272) (lf 945866977925742628) (lf 43432789794823)) (node (lf 135252682399894) (lf 7895981161854204739600) (lf 135252682399894) (lf 135252682399894)) (node (lf 103367511432038939215052822) (lf 1144016571477245996) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1144052310303523002) (lf 630578717978099720) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 100615985504407) (lf 918826693899681832) (lf 137447141605426) (lf 100615985504407)) (node (lf 516157) (lf 900822190256619544) (lf 516157) (lf 516157)) (node (lf 6241820701) (lf 1117012566838542426) (lf 6241820701) (lf 6241820701)) (node (lf 3522833) (lf 9002956938666584981512) (lf 3522833) (lf 3522833))) (node (node (lf 270367) (lf 1116991674574110772) (lf 270367) (lf 270367)) (node (lf 114362699776136) (lf 837769596718465052) (lf 114362699776136) (lf 114362699776136)) (node (lf 1990851) (lf 88520215904270) (lf 1990851) (lf 1990851)) (node (lf 3227973) (lf 1098956382189174798) (lf 3227973) (lf 3227973)))) (node (node (node (lf 79791760605869319544422404) (lf 756694357259911184) (lf 82468070113302) (lf 79791760605869319544422404)) (node (lf 11879686313) (lf 1135024764781297750) (lf 11879686313) (lf 11879686313)) (node (lf 8929206034056162730178) (lf 7379517376979811090472) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 69827109511255) (lf 111061479538738) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 82208726765350394861289480) (lf 918841536836894748) (lf 134148203626534) (lf 82208726765350394861289480)) (node (lf 12416622761) (lf 6198808653873847435288) (lf 12416622761) (lf 12416622761)) (node (lf 5973401673) (lf 8855337970971087274030) (lf 5973401673) (lf 5973401673)) (node (lf 9445872513900345000124) (lf 666607516339306504) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 101715094462613) (lf 819749701120606252) (lf 115455700910150) (lf 101715094462613)) (node (lf 1564833) (lf 8855364980474223640600) (lf 1564833) (lf 1564833)) (node (lf 6376087639) (lf 9371927886321861476428) (lf 6376087639) (lf 6376087639)) (node (lf 3326235) (lf 9076473701182937939980) (lf 3326235) (lf 3326235))) (node (node (lf 25841275035655) (lf 1144014371850010678) (lf 25841275035655) (lf 25841275035655)) (node (lf 1679437) (lf 9298059818845317169180) (lf 1679437) (lf 1679437)) (node (lf 7047028777) (lf 88520618557460) (lf 7047028777) (lf 7047028777)) (node (lf 3457359) (lf 9002686729286012026900) (lf 3457359) (lf 3457359)))) (node (node (node (lf 13624270987) (lf 963859940119330832) (lf 9076707893861119770646) (lf 13624270987)) (node (lf 64324987412517) (lf 5756068777307456864272) (lf 64324987412517) (lf 64324987412517)) (node (lf 119311307530437) (lf 7822338313941447966760) (lf 119311307530437) (lf 119311307530437)) (node (lf 1117028513516011702) (lf 1126007669787672644) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 7674638256168252850312) (lf 810737553727979550) (lf 111057654333478) (lf 7674638256168252850312)) (node (lf 8389107765) (lf 837756402310299672) (lf 8389107765) (lf 8389107765)) (node (lf 16711885001) (lf 7896125296833490157620) (lf 16711885001) (lf 16711885001)) (node (lf 1056889) (lf 74769341120520) (lf 1056889) (lf 1056889))) (node (node (lf 1946329101) (lf 1144008874291871788) (lf 1946329101) (lf 1946329101)) (node (lf 42336097181701) (lf 8855148809891132719132) (lf 42336097181701) (lf 42336097181701)) (node (lf 14967038111) (lf 882794046778015752) (lf 14967038111) (lf 14967038111)) (node (lf 3309861) (lf 1107962482066341900) (lf 3309861) (lf 3309861))) (node (node (lf 57727112224777) (lf 918844288233209928) (lf 57727112224777) (lf 57727112224777)) (node (lf 14832738501) (lf 6420241643651337650206) (lf 14832738501) (lf 14832738501)) (node (lf 138554572898476) (lf 88520752660502) (lf 138554572898476) (lf 138554572898476)) (node (lf 3408225) (lf 945837291111497748) (lf 3408225) (lf 3408225)))))))
set_option maxRecDepth 524288 in
private def p34424 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6e237cc7030df11b7e38286de878307341e0529f83964a7a402c31510091e0e4138782a3eb09bc3d082188f730d5c2cf91f50f711ebe3d78356a5670d5c3dd87b8a3ab09bc10d87a1a3aa1e82958c07b01d202aa943c0e901a11e5e4248796a31f00a41e147118e22000255ec7050e064a1a3fac7df10261fd2399ccb9173e021c55e40c3833e00ec0618001231e1cca3e5c1c102120b440ad475582b60ed43e587548c9f015c126808524d11916322864f0b894abe13080fca55b15f4267416982d2048a1e0c44d04d203fa1dfc3bf0b620f02955c025004e0652954c4430a9216da30ec7010c394a9e22580fca54b092430d419b8392066a951c3050d954a863b5874aa53f050c16d9288a53b17241c9529b8b920e5a94cc4f30af610f42db525986fa10bc1f452258b3e49640d547b185fe1bf412192250f624a3a94bc4e3025a055a94ac1c5010e150c0c4529383820c040428188a5230d9c1b28447013e0402947c6fd0a7a18ec366528d84fe0a14804519d800246740bb528b8c560de424784648e770b54277859f0e76055a944c4f702dd4a1e31686b8872b17241ca5245a48a0e1a942c3f100fa02a239fc73f0f971eec3e55283821214fc9295281902a1cf6403873ca4ff095421c80e2a4fb0704182925d8a8a497c92e86cca4f7070c16a84ef02ae4994346525d90861da64038768985f189c2e247b190761ec23bacc2f17a91c8e3918774985f350c0ba8c2e86e30dc41b4822f24b949e6013800ca4770c142a286c924761a2293bc45d094149d631b82cf051149ce16781c109de041c0ab527183861514083925ea4a7070c929526f84a249a2936c04904251ece1ab81590f661d3e413874ea4d71ecc1ab5221a4420d5a90fc709243d49a60e1815b01ce499e3a788270e711eae42487aaa4cb20ac3a9c8070ea5498e03f800ca4c3050c0b8525f860a062291fc637247d497638487050b8e17ea92dc59f01c61c7c40152598ed61ff292bc59f0e771d3c41388008e3f1c7c39d476b90921daa91ad2350fd93aae1ba92569d1f3a3c2e78eaaa4af172492ac02f072d494e0ad8763031149460ae814aa49f48dc1c2524d871248de91b81d8a4971c8c39f51e78382479a924c29f2371491e1c29245a46e075a3b1c763107a1d32408c71f10211f1e40987c68f0f1c8c3c3524380fa0032920c6a105e5187e12a84390c3d48fe17f86cca47b0c142a2868d0d9a48ee411883b907a20ea91cc63509ce14f434684790eae208a91bc77f0f831fec3e05235904e20fa919c7230ea948c622d87e580021f944058710a45f1c24381860a8e4f20bc393522d8a1e1162915c7030b0216da914c54d0331489e19781b8a44b0c7c1618356a4472e7c1818bd2a4431c743d951f9a3f2062290fc7030c191fae2cf87eb08f9486e2cf921b0dc948762cf91bf2437211c3fe521986f2134290bc2590421485618581978392065a909c1c906160cac1b951f385f647ca908c3330569483e66d8526a41b0dac1ad823ea4170d8c1ad82eca4130c1c176520789f2128a900c375087a15d490292010b6e0f4427c83968b4f169c2d48372a40b151c2a483969bb337646eb8372a4071ec41ab5201887a108a66dc46108c630c6318852a981b30c405d80b9181930c661880b719b547fe1ba8394a3e347c41ab41b5838e06d28fec2a5200947ee316867aa3eb1c8c4044c9f8df61bfc64f4825864647d238ec71d104947e62cf8763107a1ffa23bc53308ed1e4e41e879288ef157c23b51f786c60bb2402c1c90aae02940cc447789ba114c2cf84770fd71ffc3abc83d0fd51c8639088050b3d1d1e2d184228e1b1d1c386875702ed47d6161866923e70d5c8df91f18f5e211e4248846a19b0f4429350c5a19a144486247a7907a1e9a8f7c4ff0d3947b622c817b0fc61d6640f8758a3d71c7c3ec83e89b3336646cb8372a3d3097c187822ea3cf062414487650f53209c3d451e58c5a17128f1c30f051d474e1ba91d2a3c3171c2e251df861e097c1b941b3838e06ca8eec44323b70e2c1e24ddd9bb637741b951d98af2149a8ebc32b05d946de1ba91b6a3ab202c3c6471382f61d6c389878d0435462e8c58218a3a717242e24171839605c28e8c1c7065e06ca8e7c00f0019473622c91cb879a47263e787e2a37b0c148de46e98df615a437451c78dd61a0a8e2c6eb0c15470e3ec88130ecd470637d856d0dd146fe37d86e8a37b1bf42a2835703121ec48ddc83d0ec546e6380861d06ae204440987b4a36f123423251b58fc620ce40f88328fe321243f847db90921f6a3a4c80b0e9146468c883cea3671c5c10d470f8e1e00028d8c237043546768c787588f2301ec8ce471b8e361e4238bc78f0e2b000438b87148f9f207c3e751af8046076a3c0c71b0f01468e3848705234546b61bb802d07e20e5a8d5c7bd0fc1460e000918303b51d064178740a35305fc0bc51a784da467c22c47e78ff61f9a8d2c80b0fc9468e1f785f8a343116c137919f8fce1fec3d1519d805a0032089c17f0032044a8cdc2a704dd46663ce8777905e1dda8cbc27f04d9465640587a0a3270f348c8c0010f9e463e40f870ea31b008c0eb518b8f1e1f463fd87d08f7b20bc3de518980f603a406a518783b2461600091838eee20bc385518182fe024a8bfc07b00191e2e40f878aa2fb10d412985e50c39) (ReplayFast.packedGroup 6 0xd843dd437386c2484a17bc3610b6d0bd61b08372852b0bd41ac82f685270a541b18292a3474b6c1c34bd382ea2f4a8c5c0231d6748dc1c34eb18ae20ca490d4e9586521b9a749c57106521ee2747c8470dcd3a2e22e85269cef170417686b89cdb03a40394e638462475272dc4090f9e0f2a728c2d509de1a2c724c61d102220a2714c7e708b1387e30e928101c9373e29584649b5f0094958473f8e7e0ed22eec01f0bb9369e28884589a8b46541354c25a3160f3255ec0230e2d1c266128c19025e2bfa383c05724d11c1601783928e07008c1c445ff841601d22eec28503b10d861b08e8b0bae39422edc21d0bf50da6011924686c30da41b085d11c910da61b485dd243e08c499487090e0e1c14381867d0b7217ec2fc821d07be487c11882170f1e1f442ed83ca8bbb173c72d45db881248ba1b8d2eb07950da62e685cf1d250d861b8836906c217747458eb30ba6176c75845dd86d20d842e685cf1d263a542edc2ed15790dc61b88e6d0e121c1c38287030bb617fc2fc821d0b7217742e685cf1d26387c33e802305324a8c72d45dd8e0e1c0c7458e290ba6008c758867d05324a8c73145db9cda487c11887090e060f7c1fb85db1d1636bc305841f003a373c01f91b28bb71a84384870706d20d842e78da7003a0bbc10d878f0f820e142ee85db1a8939b68d18e6d0b9e39da1b8c3711d1d4d260f7821d23190dc638287090b8e17e41fb8370a68f117424f534590761ed29a1c61f250249fa93dc2250eee49ea9a0c07d07ee0f6299fc7df109d468e2e491a2a67b0b7434e533b838a1ff43db871f0e9e03941a6815aa67306540cc831102454cde2a9830b03314cd62a3852aa6670ce40dc533180de0b940b9532f8666383616d82b69c1738347058372a65b20ec901532b8f164c5a994c29923a94c9e19782eca64b0c3c12b8372a64711bc8015321843a0862964c03725914c7e8f886e6a63b1f3c1e6531b8c1e09a406a52fd8baa4bf2975d2eb0fa54c6600b8efea62f005c01a870ea62b09bc058d1950e2102b6058800301594c4e0128076a6230b7434d530f855209ba3bdc77b261b1e2c10c47a184fe0afe10c87a104d90aee15f835b05754c2e24591fea61311a4983d2db07114c162448464a6070a9c777530183ee3b0a97fc5190a3e16da97ec5d30b9a43d297dc01f1ff14be60168392a5ef172c1c952f58c62119a979d2db07094bc68ca826ca5df14448e452ed8fca115a975c71b042d4ae60fa92b8a5d3005495b52e78ee60d5a972c7df0ff94b8e27a869aa5c3057496fc02700ed4b7601180151e254b6e3de8000a5b30adc96bc2db02914b5611b8216a5a7497c37352d181d201d2967c6870c7d4b363a48710a5971c543d1826aa593004c38c52c78c521afc35e86f30da60dca962c50302454b0e2ac831903354b06411883b0d914afe3ff879c880310041cb52bd896212d482152bb83fe4ae600a81d6a3930f3c8e4923aa39714448e5923aa56f00d438a52a58c521b4435e52a384fe4a5e1359283a332076a93dc01b03ad49d60ae811ea4bf1c84428525d84721e643855259a3560e2291fc511079e09bc91ec7a50fa548ee288845aa473186c908c8110ff947e624e85cb24a9479e2a485288eab13b43aa51df838247e2327c4370c9d0e561ba8394a37b1bf491d473b83861cea66dc1c124b9212617e91e6907b1bf491e483185b24842417c37919b5209e2749282903f1bf491c4819838246f23e5c4e90f95204e38092a482d3009c0b4480b8dfe49ea404c2ff24e9201e0e19296900714ec92c48018dfa4a8a3fdc6ff247d1fde0e0925e8f770b7c8ef468d8dfe1a32345c6ff0d1506260e081888dcb1bec37246e78df61b9a371c6fb0dc5037e0e280de81c3071407046898dfe1a22363c6fd0d8d039e0e280e681c7071407146198e02186230bc7010c2d056e0e1815a82ab070c0aa41578386055a0a9c1c302a505660e181588d931bf436446cd8dfa1b32362c6fd0d891b2e37e86ca8c371c0430d479b8f761e6a3e4c8070fed1eb640387c88ee7201c3b947198f5a1c623d2c7ad0f491d7e3d6875e8e571eb4395475d8ff61d723a2c7fb0e891cc63fd87308fbf204c3ef47d990261f623ccc8130f311fce41387f28fdb209c3f647c5904e1f123eac83d0fa9011e42480468eb7202c3ad474390161d0a396c81f0e591ca641887288fff20bc40c459f9012167a3fec8030b3d1ede400859e8f6b1ffc2cf47258ffa167a1abc7b706ad1c2e3da8356808f1c9402340018e16000238cc71900011e461ba879081cb071407241ab837e06aa955c1c9255547be38391eea55f073495752a7839a4a9a942c02d25094a260e59288a53b0dd494e528f85fe4a3a94dc375253549fe0e2927e8c3f1c0430f525586ea4952902c375240948a60e49228a44f071c91352b585be478a080c1cd020103ee0e680fa81ff073407f439386ea0e4a07ec1cd01f906560e48194832707240c94199839206621ecc37707b106ee0e381ba836f071c0db439186ea0e421cbc375072d118e1bc846288c30de4230445f86f2117a8bec70122f90e3e1ba838e88cb0de4232446786f2119a1eac37707a90f761bb83dc82e7072c0b9416f839605ba1ebc37707ad0f6e1bb83da8d3f1c1c34f469d8e0e1a7234dc7070d351a6638386988d2f1c1c34b41b9838e)) (q (ReplayFast.packedGroup 6 0xf728bfc6290d9e1af2759d2f10e21382e3e983ce9bff1e7c3f1826d08b209c423481249bbb161437c4401805a10026ecc65305c619626eac43b0c6248dc31892f526d211926ccc47108b135d6012917e9adb143c22c91b50d4935ae994857507b52c362e78dac960312cc15291a095ab07340e380d295a316cc0e685b5039601c403c802907752b1e20f80d68edb4a0c1364341805602a20fdc3ad009b07340e381c90396003c6b68d99005600940268a97150e2a9c0fd8109159a0d0493b8ad0868307340e38aa703962a1c0e48a9706da0d9c1b7835f02922b3c0968dff1aea381475981ff1c1507ee0e681c7009a072c54381c9152e3664012802b1ada003c1b6836706de0d7c6b98d6b1bc6376458091a324ee37745668dd50a7e13a40a3833f0eda07340e38aa703962a1c0e48a97037a0d7c563834115aa15c40d58033161a4f4c16881fb05fa4f2e0ab93c98e9e49aa3b6c76d0ede46ec3a78189068e055a1a0c67927350cfe19f834125634ac40c451a3839a071c55381c9152e2b460ba8ad09bbb0db46cc802b06ce0d7c1b78dd9004a35cc007804d1ada378c8d181f51bb9468e0e681c7154e072c543812906ce0db41b7835f161a3762580c1cd038e2a9c0e58a8702922b3c0968dd4809b36640158025009a35cc580805500960d9c1b6836f06be37646b68de3001e2c360e681c900024bcc3bb83df2792075a580cd99005635b402680251ae6003c0e381c903962ba4580817516a6468c29f8b0ca347378c0e381cb169e0e1c93b87c302921c6401a8dd4961b3664015804d1ada378c0e581c7160207245748175167e468c5a993cb27a21acc5868b5710861da43fb53d183962cfc9e7c36706be0bca9e5c36d06ce16bc0e5863308de0a5c6f68b2d0a4618ec36f8b56a347072c5a981c71602072457485a90b5e14ac35086b50d662d645ab857106521fdc7478760961b1a843598b57016b0c14364404d9b3235b405a804c8e4f1acc179404d801e00ac01281cb038e2c040e48ae9279e1c9c0e581c71602072457493d12796043c5a7927716a24f5458691a3026601346ba53d586da0dbc10953cb86da0d9c0e593caa7a700043bb81cd03924bcc0ed83df2793087405647279afe38649e493d11c0a00d4000872700be07d471e53d183960724574836d038e0d9c0a49277169e043c9e5c28d16594f260e581c7160207249e78ae8816b3664012802b1ada003c9e580b51afe012c0a88e05279209f472a53c98396071c0a382992596395205acd99005600949e5800f27924f4408393d727a6071c6cc802b06da0d9c9ec80b527a94f6602a825105a2037c39a87390f06079c02385cf04094f5e6cc802b004a4f2c9e88107001e0db40e3836727a604a49eac28d18294f460078d99005600949e4805527960db40e4836727a235f29e9c1cd03921c6400092f30f861ddc1ef8387015a043410e81daa7934f2c1b681c906de3acc9e453d1851a09f45d953cb86da07241b78d7700aa4f246bb805506da0dbc08393cb06da0d9c1464eb38212041c75952778b6616bc93b53cf82ea2d4a9e6c4cb056d36666cd85d71b4935b61b681cd03920dbc0e58029005a35b46cc8a9715d201549e4c20917153666014802d1ada4f240f78d98a79300a4016802f1b1e0db41b3836f2792041c14693cb841231429e4c02d005e4f2a6ccc02d06be0dbc1b683671b3200bc9e481ff1b594f2e6c7835f06de0db41b38d9903960a346ce827d16594f266c7836d06ce072c5868107051a31429e3c3b1075636029cfc441273d3a2e2a385731d154f16289845aa78715340cd53c180ee01c4279844b05ed4efe2df85bb0ca6195c18982df05e9499e16a84ef02b2136693380e489ab13642d184d4a77b0de41bb857b084616c426753bb86ea16ac2d683baa7730de427984cea76f02dc19281aaa76b0dd42d285a307754ece1f083e30f6d485e16c9216a7630b5434453af8b0a06ea9d6c03d00663c529d5d1d1065e06e4264857908cd4ea62898458a74f115c8d5d1ab070d4e9620f83d8a747112c07f53a1867a16140dc539f84b6033407e539d87560e129cdc5770d6a1be29ccc3370df14df62b9937ca72f0f941c2539585b60ad29c9c57f26654e462ab819a8ebf1d7c3e9538fa24a0eb488d538d8a9e0bda9c5c311015d4e260348172a70f19f4341938589ea1a7a9c1c30b014d1cae39587c2a70315d42bd8466a6ff148c97a537d89e6484a9bdc2dd267a1a7c33891e0a6f30cd40a2857f03754dde2c193758b0a184a9b9c25f06120bd26edc17f1bb54dc61c491ab08b14dbe0e681c701a138e62eb8e38a6db00bc08f536b8afe06d29b4c4f126cf15ec17b53658dd619ea9b1c52307b549160119244a6c301ec07480251b5e02a418a8196a6bf182c066860ca6bb0b7434f535b8cee4c429acc4f50d394d5e278845d09a54d56265862f08c54d4e173869ea6a304fc0b7534f859e18dc344534b8afa4d2a9a6c57f028a0cd40db534b866e19e437c532987de0f62992c50305d205ca97fc26902014be6279850102954bae281816ea58f062c015811ca5631d8c0ab52a98a061a7a951cb0718aa04245c352998a4618c4232524788064be291bc5490a9e1192917c07d07ea0f621b0c3612649487e1b092c6a4370d8497f521386c24aa2900c36125311eee1b092008b6f) (ReplayFast.packedGroup 6 0x492c91993f527ee0cfa3d9c1c703024f9406e858d0ac230843018c29038e07245ba81cd154a0b5427785b30b6a505440a881727fe4fd419fd3ed183903760c085b306da071c06e817518561a7c06e818102ea071c61585c7038e241c48293fa81bb06042d9836d17a2037434f4181839206045e641a7833e069c92b8158834b13bc16a87b2834717a42e241878c061dd20c1c439282906061b681cd038e06f40e4835f039627c44f78c2716922b240c0833f18d634fc37f84ef034a171c8bf94290eea0ca42b881831a7a061c698860719b24a0c12380b725ce0adc60c4187837a071c61381cd1592072c5a48c6b1a7e1bfc277833f030207240d285c713de27c48bf94290eea0ca40c18d3d0ae2068c21680b9030e093465e85ef1a8215140d4c72110861b320c3c70b0f721c7c0c380e2834b072c5a48c6b1a7e13bc37f833f0302073456481c7184e06f466d8d3d04aa10e40c181a503420c94190926719b206a460c4cdb838e309c0e4940318d634fc37f833f034606040e68ac9037a072466d92b324e2211465e80851b6202b42f68d411a4f15143664cdb83962d246358d3f09de1bfc0d18181039a2b240e38c27037a07241268247197a33649e885f10c0a350469687750a8a1b342198571268931ae2d9836d0d3e171c4f789f127f50cfe0d18181039a2b240e58b49038e309c0de81c906a20b1c16a82cd183234fc67993f90eea15c419f864b0c9a350469a854509d204243668cdb108602140438721197a34b421c85f11a790cfe0e58b4905aa34fc1638c190b664d720d1c1cb169216cc31981a3058e0b5460c935d1a7d068e1b385af0c660cfc6a086df03962d244f789f10b66068c08181091a6a12a425185c90b3318c42e241a3839a2b240d18cbd049a06040e58b49037a31ac2cc859109de4a4c69f876928020d5a635c1cd1592068c65e8085049a072c5a485b30b6a193c6938c6b0b26150c29f92691a5a34d402491da98d7073456481cb1692068c65e8085049a18cc0c081c7184e16cc0de929324a61d943b480550e9e31ac0ab9353034234fc37f8356867f073456481a3197a021412681cb1692071c6138545252a34fc27782d52582040c40c81a1067d4b0694a8d3f0c6e33cc319942ca52b18cc2d9836d0d3d068e3198181039a2b240e58b49038e309c2d9836d06ce4f446a086fd0a8a49c41a682551a7a1a7c2f88d3f1a5a18dc2778433010e33cc14b81030312477c3b281a30e9e055a938d3d11a82073456481c7184e4f8c69e85f11a5a10cc04392710e3e038c05b80b9258149c60e68ac927a235049f18d3d0be234b4043818103962d241b683670ece4a549388103052233ca9f1c6fd039a2b240e58b49038e309c2d9836d037a4f8c34f8d3ea7a306040e68ac903962d242f785f71a7a34b4043854327a21d9c0c48103285a041c679542d86da0d9c14853d1839a2b241a3c43904aa0616408861a83030d1c1a48301030a0bf40c08305197a33cc6a085ef1a7a50b40e68ac90872072c5a485b324d213a42778d3527a234faa16c1cd1592072c5a4836d06de012402a821318d550ae3668433268950a62d4835f185e1be2908c5370d893a3e2f68c2c8fdf10e4908861e81bb4f948bf8633039a071c0de81c90396235446b8a9516ea50a42b287750df63a3c324864b02422f2c5d8853309d20b340868dfb0a2a144c6f4847928261fbc3ab8d8f24661ed406e815a9d1f071c0e48b75065215945e98c2d0a6e1b147478838a7f730bc9fd54298b520d7c94186f8a84f16cc1b683670b5e040c08481070522128c677474182261d040004c19838e072468b8c1902ea2efaa12c2a7138d508e03e83daa8431bac35f541f877601caa0ec5ed0c15506e30486baa833107c1ee5417839a071c00480d2a82b095430d523984aa10e491c541380fa0fdc1ed5411a80e085aa07c07f083e2b52a06c717042d4fc616893f0a81708dc1b8540980f62b52a03c23101a14fd6919924b27e95016375869ca8070ca419287750c0a3362960cd310c0e336274ac5711d29485e960868c8353012402a921718d5060e0d4843904aa1ee41ab8183030e1cf43a9927f033e055a0d4c25503514f8e12a84ef05aa0c14a0181a98352069c0d183570e7a1d4c9f15403860a151421c825509de0b543dc859f034a0684925927f02fe1ceaa00c1c7184e072419483210eea4fe468b53ff8ea61cf427693f6a7fb19cc34e53fb8b660db434e53f98b660db433a869ca7ef015c21b93f582b605fc07353f3a4da056a9f8c05504a24f269e4815aa7df020407353ed80920f0a9f5c7b70fe612f29f4c1cd038e2a9412a8c2897a3071c0e48c2b02ea2f425e9c1c703922f4a9f3c1cd038e2a9421c842d1852180c61053e5838e07240e58ae702ea2bfa9f1d27f02fe055a9f0c71f0e154b9e09582c725ce06aa616c1c703921a8c5e9cbd318594f7e375867d270a471a9eec54925494f6e2a68196a7b34f5c7f8847121654f5e23784731fcd393611281d696ef07040e281bf152201ac5bb4d858ae61342047c1c1038a023a6bcce4d1b0a07dc6bc4e4d83ea07fc72653d59cca09fc71853d389be159c2cf531381fa4c4c07f53d185c6193434f449784c20402248c491092e0bda9b4c3ef07b54bc6187828ca507189c8f05277862e095c11751b58c5a1afa8d1c3db0876))) (q (q (ReplayFast.packedGroup 6 0x30440968b28a52715e40da4c178a821c8257ecafd182e04ac599528b85b605ba57ec135025e2bf2938c0a9062a02aa925c18d02493ee60e581c902393e5e12d80fe8c7f18fc7cb827d1f7135160ec877d9a8a1df2923c22d04560bd23ffcdd30ba6371a31fc27f050a3e4a1c3c7770f7a1ffc0ec83870bce18fa320d2bf0c8148e628891a6a4471e8c8cb521f8dd619f28edc5110799471e01091b58fd21f0c22b839d070d464e2a3854f07b53ac638c87e924753a9e27d86969d3b3a742ea85cd1f613a767d985d11f9d3a4e01581229d1f148c9b18dd507b939b613f81d91c9b1ddc3ce9196894f14448c944a5894e16ac2524c2d985a32f47d74ddd8162465a6b5c2990d05350615291d4985b175c6164d3f8a52012a69ec27f1a6b144c8d34d3184ba08fa66dc50719b534b602184b325d9336e1ef83da99b3175c65ec5d11f7931ae3f28458985b173c7d84c2b8df63a4a614c1c325cd209637d882480a313a402841a583860692613c1c5247130860e293f0983306fc758475583861d520c0c2c50301302e21493d297a7012c90f464f89da193a39dc6ff0e75197621d865c8a5f09542974bd1803639325e7c3ef1ad52f360128e6c8bb3192c2ec40dd89de037205ac5450169083e2e5802f093a47fa106c20f06d608325e4c03f27592f1e27793b0975b0b6c9a84b9f8ae64d5a5c4c62d238d2dd631693649003151440047f78a8a1fda5a4c33d1bb92b2619e93ae952b0ba4954482389ea4d6a3fdc44d25fd1fbe2e492468f670ba4975477586624e6a3abc50126611c2600b83b1070d1ac622080fc8cbb16b42d8843d07260e442e584a28ca30d741b582b48a5f10e40719281282914b629785a10a59191e27585e10d15176618982e30b3f1b7c2d5869e8a1b152c36f434984ae08fa19fc30d0d621b7a157c259034f0ccc11f418786d60d941464181864e138c097866903ba042e0ac82af0f561d2a06ec2d50d15012e06e86ff030207340e381bd03924f9427782d5030e18cc2e3917f021605d429c8aa5120a241ca1487750ac6012c02b843715920cfc3908349049a210c3668c010bde2f4a025c181038e07240c385c722fe042c0ba8905120e50a43ba8563039a2a9429c863301ba4f9427786ff037a012c21987211056069a025c181021605d40e381c9030e171c8bf8905120e50a43ba8563039a2a9429c863301ba4f9416a84ef0dfe307c025833f0be23004180808524a6041c60988270b8a191c611433f838e073455281bd18524fa421c87b280a304240ad847d0eae1d32025c1c7183e30740e68aa509de16cc2da804900a2012c979833f078a208c1c587571846042423e433f89de069e32e93b0821707240e68a9503024f9408580550b3e2e22085c1c70392061c2e3917f11aa235ca14877503022dd42b281cd152a18cc06e93e505aa13bc37f81bd02160cfc5e781a7069209345cf85f10bde2f1ca158bd2834f07240de93e5039a2a540e38b750aca0cfc5e78329034e10cc3848e8f178d0cfe12a8439034d042e0e381c916ea061c2e3917f11aa235ca148775065206040e68a9527ca037437f81bd0a6e14d4299850b0a1a14245e88bd3178e2f2c74e8ea7179e17dc32883ef251609545cf8bb11cfe37ec17d810b071206943e181290e31061e0e48181067e05d49f285d90a6a14cc5e587ef0302176419f8175039214d45e385331796073454a8187179e10e412a80dd27ca0b5427787fb033e05640c287508fdf07243f78bc68ff707340e48a950872095416a84ef0b6616bc07287390e7a1d3c40a815b0c3e040c2f084a907162f123f7c1cd03922a542d985b50092015c8ed8bc48bb307340e48181067e05d454a8187179e159406e93e509de1bfc0de85d90fdd167e1b6836f24d9061e0e681c903020cfc0ba8a950aca03749f282d509de1bfc0e381bd17a2061c5c48b490b3e1ff4390924b24661f6442187fb173e09345e68bc70bda2f245e992230d461ee43ba83250c0a2eb23fdcbd103924f9416a84ef06da0d9c1b785ef17a61fec5d8829702064fca5e6c1cd03922a542d985b5049a022407383e90092015c1bd83c517892f265e881c90be217b491186cb17a52d260c0833f02ea07240e68a9501ba4f9416a86ff038e10cc2168bc7179217c45cf8603049a1dd41948b490e11061e0c0817517a207340e48a950aca03749f282d509de1bfc0e381bd179a10cc2168bc7179217b45e98c0b0d46061a605c1750392073454a81bd27ca15945e88bcd08662f1c2f68bd30be2488c02a82510e121b2c0d0883f0e9e05625e8c1c90a6e14d45e985ed178d2f3602a8251034f069c2cf924b01c91c260e681c9152a06f42c98433178e17c42f6922317a64acc42286ca867f071c0e68aa5067e4fa412682471802302c2f88c1f08661814384433f8302071c0e48b750a72073455280dd27ca0b5437f81bd067e1dd45a48709086610e42168c1f185230842f885ed0c0e30045e98c0b06021b2c193932c8e1306040e381c90eea2d242b18b750a7203749f284ef0dfe16cc2d4836d037a0d9c2d7835f03961c84421880117a61b7c8da86bf0c62509c39d81270572134c3844b4986ce16bc35086df18592b2602b84370f674fd42cf433f8302071c0e48b750a7203749f282d509de1bfc3d981c703922dd40e68aa50b6606f42da93e70b3e) (ReplayFast.packedGroup 6 0x506623787e8a7e7107c9b84c29864230a2412c5691049014629f8050984f1c046134c198df630622ccc3770b314d261bb91e4a4fb1bf493e52d1803a511295cc02525a148ee170828e9a5b4d246d740018002173c00085d7027643fc84b802327d104ee00085cf0002010c25985d7212e008c696923108e2141c800813b1f62467603f9418a2e351ac7c25079846e4752000c001004642dc000802328cd366678a8d3d8ba23cd269ac5d122e104de2d1852682670c241764001800204cca4890f0826714440998eb10e1e51c438841338a2204cc0bd87590f3e1f8c1378137247504ce09993f28e9318a48f0409180b20242000d491000212be87a85cd21f106862e89166800352440009094827700ec38891950e9211a40cf813a80030684a4890f50002521a0d0c1a1292243d400090f70c5a1bac2578faf28de141c28dc6cf0d6d12be1bb91e500123904316841f1b320f741ec91c51ff6148428d844505ee1a3c24a86cf0ca5068669e837708a20a5483c8513295a34d4a488e3f1f5e01fc20f81a1185e479c3c787a3106a27ac10c826f04da1a9c257821f0446209279cc40b1e7104eea37919d027609b28b9c51122e542f68c292b8a0f3524487d4d3d824e42f469e907899b70104a4b47e98fd21f0c66d50bda17a532487d54db833e24729f6d3ed0d49498e1bb9262a9b310bc8ef54d78d9e1802a6ac03d1f414e9e01193a6a95f175c87041118382070c088547389e219fa09cc1bf038604e2889c5cf222545a62e89168a78b20ec3664459803a1c620d0c5130fce116423693c50eba05ec0bc94af033e068409a94a923aa47d41218301047251cc0c45079a0f2524487b51c788e2471aa69c21d0c014576289915ca9a3174c87054cf8d9e17e2a47d48f2121533622583c4a9970b6415b54c980465242a63c5d1219d531603b807304ca082aa61c6b70d7a530619882ec9b3311c401083d907ba0f7c2838d98a4b31b3c32c4d99a4b236628cfd3a9233e466aa5fc4a10cb14ade00b92b6a97b1e94a4f51cd8a224732a5dc3db00960fcc17b54b98fce4ea2a48c041292151c63ac919528e130961f28225184952de3608600a96b1fc425f4d3d88de34f269ac27d08e234d20f4c1e904dd1c5e01e8716a967154c25051ab88de46ac8d44d3f86be16bc1b382f11a7d44162889104a443488434454b183ae077c10b542f854a0aa4885477d8efa50baa57c513278a04cc0bd54ad8a2651be01d819f28dd52ae9198852a953007438a54a785e2012aa52d1bf0e4706ac3918852a94714541e654a18cae195436884a0a93f05ec098826ea93b0b8c9ac50b9850242e2a4dcdaf043a491296ac03d25a952663ec87508e2f1c5c8d85497854a4b2aa4ac5d12049524e2e8900ea9230a9498a548f8ba2428aa46c017076200d497953ad87fa4eb2a45c6f30d713f1e2e88fc6a913457c2e890f2a90f171c87b43878b8e4592135c5d122bd0006237802304fe0e1c3ce87e104d60002a42c5d1216d1d7e1e6875f02f551bea37871084d7115c09b826aa63b4c741c45483833e05ea09dc27102fa114c090814f027552060e5836703920db41478120a8ff17448b2547d8ba24492a3dc5d1225951e62e8915aa5ab1c5496a547781d202a2a3ac5d121ad51ce3cc8766a8e305ec09a826ea8df1d6c0bd546d847e183aa35c5d11ee1336e66d8388a8d3519c85b4cdb99b61162a33c5d12129103e972840ea8cb00ec38c54638a4e1afaa30c26904ce01d2a00c02108ea4c1a705c40b2802382aa2fc32f036d51763ec87fca8b7173c82c5459a4760e841e754578816030a8e3c021238d51561408eb28f2f1e5c11c545381ba49940ac510f8b8e443aa28c7ed08f146a62378da6873f11bc1cf4e4d8a0e46a20edce4d03b5513e00d8225230550ae112942aa89b14041dd544b8b0606daa24c1f717a1511e2798076a88b006c00c8fe6a38f0e7c8e34741850a1d021cfc3a7073e4e9a953c071254e01daa21c47108de40e23b6c27f044a1db2a20d233108950fe13e8f58a87b0814a1dc787102d50e627c84fd179950de140826ca6130f7c984543580463772a19c5d70b9e443aa18c02300423f8aa17c01f04fa0762a16c27d1dc550ae3c78218a5ab1e3c96a5429807e1c52a13c281234d50562eb85cf21d5500e07480a6a80300fc38c47e58fca36628e3c719238d4ffe1d58f0aa7f70b7c10553f9a14607e484853f7876207fc1b453f580e601c41d481ef06d14fce09891a0a7e3010c918524d804611c413e924ca7db1e9441b45dd8f0217729f4c04309663ac29f3c51118d546462889190a053175c2e790969e7312cc977472b8b9e3c2a02fd0291e7211c401181ff006a05441d887090e56017a9f2c46f08e2409a9f1c339036d4dc61ee83d90a0e0f7c9b853d3883e4d0298ed31d0f7d115628887e508a94f4627884a0a76316842d584d0a75f029c0558557032d169e17a85a70b6613429d6c40505ed4e6e2ba9334a3cf0f741ec857323cd4d9e1478311023d4d96171869ea3170ec40ff918aa6b707240e680a6a6af13c42545351860e0a3a1c3c023070d4cc6170811e985706fc61552ff831a047a976c30d05d933ce19582f498272ec4679817518254bae1ee91a326cd4b9e2d685b109514b0637586b6a57f16e430585e90d6d4aa619c8612a52b0e647d04c1199d2)) (q (ReplayFast.packedGroup 6 0x22440df8add008e4de45788063001a071453f8ae900ee099457392270b4a15e42c180fd15e62bb404b807d07322bac1e48e8080c707040e181c514fe16742cd8049004a018c0328deb15be2ba457a85e5011e2b8423082251b55023e6f58af50bca09843588aed22fa0e6440a87ad0769011e0e081c300c2223c0e28a7f037e2b744488049016603a406480cb018a2b8c57680ef024e051493c800d15e2003c031806515be2ba41cc8da31bca386c1128ae1011e019c397872d062e0c3c3a1870f15ee2b9408881df008e20e494740ef8382070c03081bf15ba0cd40db81c1038606fc56e81c514fe032c0649374812b03243094061812a018419a81bd03260b5c18882f507ae03bc0dc85a103310f5e54081c3038a545c54241939502070c0e2819306162a14557819306160d8c0308335056a05145528a8100c2070c06580c511fa00140038063255601942ab885d1ce20f5c47c4aaf950202540308335038607140c9836506162a1407e85a50371064e540809503252aae12c80708327064c013950c954b2a0404a8061066a06f418a8aa52a2a02546f94aa586d608ba551c2050f0e20b2540c061027e0b6c19a82b4812b018419a809505b60dce09f82b4812b00940e181c5012a03a403d885710aa003204ac3732a2e025401281c311fb2294453800c86e7009403083350386071403882d9055e2a141b993a10372099c308c5830c2123e60e18b23163a2c8458d8b1907920e64740485d83862cfc5858b2b168e2d0c0e783991c3511861a9834f0bca45f4a1d82068273111c203406784c208ba030c1c5037e04e4552806710ba018401280e901a22a841188257062a23f2030caa500ce217423081c5037e064c18a8aa111ee23e4030800c88c306fc013952b08c20c54130890d813a08ba42ec0670272070c0e281bf15022bec04e80ef1805019e552813900ce0094074846080cf53fc16d8067032a06640ae8359056911860e281bf10b621740064067a9fe2a942a9855700ce063c4868aa280cf155c2a994ff154a07140df929f08c2243442d885d15562ab4006802900ce2abc553490d837e0184035839118122bfc5fd837d121a243c0064bfb922a244c0064aff9212242c0064aa58272070c0de81c5037e01ec5528a8101de2bfc1858cf31d412a965fd813900fe01ec00181bf05b62a9407780f100d60dcc6008c1f17fa06542a98391184630241be8c1c97fb06fc5fd8139154a0b6c0778373000601ec03f80f100d6300460f8069043a057408a811707220ad41ac8337245206642ac86bb0576308c604837d17fa18bc9824c099b3e089470b4aa5837e071409c8bfb00f62a945514ab1907e1ea41444aa38b3616541a7834b038a06fc0c981990206045408b85570ab22a8c5558aa9156218ec947883f0f521fb4144847d039e0df454f806f154d2fee0e281bf17f62a8418a952297f704e403d80ef17f6300e18a822e97f704e407781c3037e2bec16d837317f530062ab8195080e045c1ca4bfb837e300209cc1bf053253fca92952700c201a4035952902ba045408b952d012a04e46018c0917f60e44602837d1b3e37047018e17003630da5fdc4471cf20d9407e4139837e04e41128d8b1b2636e45fd81d1186d36e60ea8c36827307040df8db91bfa00ec3868138aa5b06fca7f952700c254a40ae82db0ca20dcc4835529a9fe549c0309529012a03d416d8373037e241e4828907001954ae47b88f9001923f616d81bd037e0bd419988fd11f60032a94c193032a0d942d680fc954b0c2c5525527838a06fca8b8aa4aa4b0c54a829523838a06fc8eb8aa4aa0b0c5404e92cd0b5a0662a7fc1bf0386545c57f533786160bb2966c09d255d3a860c99337004e048a73cc09f2a0939c62a692ab001937ce18a8027032530de01d92cc982b0df48624bfd982a300c5fe951f186d37ae22694fe955f07140df85570a9a2aa4557837d08a639c2230d29f032a15342304de19bc239c46f584751d4137866f98de108e639e26f9c46f08e237caa90c5032679547e0e790beaa3b0c44a81551b866a532aa8ac31505ea097ca8a5519a742184aa8bc30b23ad54561308070a59b4b3409c5513890e53f2a88c1c3038207140df8add00c22a42608c2db1821498616d926099e70b5c679550f8d9e45fc35c85770a8e149a8cdc0b12335543608e81230aa60662608c4f724c12bf657e8c10a2ab151c2bb82f6a29f04640b7514b9f8614547e650c5a18a1444289914ea18b455428a914aa17f431428a8513217d542e95e84b321754416882910d0a2a43f2882c513220953c68c994f0aa1315241e8852aa6474c8c87490ed08e63fe2991d50926463ffaa84c47508e24422a25c0d128960352a83c559033154162ab8198aa0704540cb55018b06032c0da479b8f36214aa7fc26901f953f63158464a9f70ccc12e82f4a9f313fc34b54f78c52196432984ff05c61a72a7ac5fd0bf20c5c2a886dea9e718ac2458462a9e313c497554ef8a8e13c4a76c57305ed53ae3298313051951c6a3891fea9d30f6429354e78632065aa72d2c50cad538e1f283cca9c311242fc54df831a156aa6ec6950a06052c0a494c9866a0adaa56d1a324560f72a4bc50305d21a72a43c57d0d7d51c61cb937d08c951ae4d389af073226d29c6d1ff072613c49c654678dea19f2a22c3f10725) (q (ReplayFast.packedGroup 6 0x23e66f1827d1c31230e28386b0912316a469f485d9d3237a4a008e6e905320a468d812d183520a6097812b18691f7625984b71d490e1674885cd1d11084e2eb8e0881474b243e9409b839a07241b3836f045e026c05183750b9200b405480090709028e04d836f06ce08bc0e681c90426028c054800900160e161c285c48e7f16a42d7863110b90a5e00280070b89028e1b78367045e00940518081009b16cc2da83c50c220132109c0a301360dbc1b3822f010216cc1b681cd039216d42d781cb0b8e1a7c39f80a9004a00ac10983c509520a5c02687dd1c4e3aa46c38df1050a11d4598805b25451f761b68367052e07240e583b11aee36246b988c3050a341c2f392a28e7f08741b78367045e16e42e3800300f61cfc41487dd1d521e8473047dd843a0dbc1b3822f014616e42e3800300f61cfc41485b3039a07242da81cb0fba11a408f889111f20f1403881ef0ef6463247cc36d06ce0a5c2d9869f039a0dbc0e580730426230c6c48033230a4aea461c4751ae607fc1d88c510c7231da448cdd108ea36d23eec003043a028c1b78367045e16e42e3807b0e7e20a42d981cd0b6a072c1dd80730c2249140ff87dc905316a42d78e211b7620a442ec52706e120a641484650a0e382c70e48298b660db41b385af09520a3c7dc473f8006171c05181cd0396005c01180211aee1cfc6eb40a381360dbc1b3822f0146000c03d8dc306e239bc2838e190b6607342da81cb10ba0054414485d9c1639a2051c1cd039202a40028007004a00ac1c280a30b891c362d485af0a561c32051cde31afe38642d9836d03920d9c2d7836f0396171c73d84a9052e084c73a828503fe4a8a04dc78506de0d9c1178403014616cc0e685b50396026c414d41f1afd026e3c2836f06ce08bc2018e19013608740e681c7002a38f401b92d50e2a370c3c79410902f00dc85e480f8c5a4b023eec5cf1b011f1e99582188f8b51bc6ca478780b62a2a3c2c1d70e870dbc1b3822e8e7f3ee495a80708e5f0d9c1af82ec8e1b4f3c0254611a78e361c1d68e888b37005c0108d7283af028c0eb83df07ee166a1c2c5a90b5e0dc461885a90b5e149a1b8c36706be1ac20ebc5f1043a0f7c1af86110692183c20481d71c26502c6dd41d7843a008c1b883cb0f9a1ddc3de81d7070a177c0f08e4e8c2316bc2da837b078e101c04d81cd038e034c1ef85b50b5e0dec1e3840701360874204936f04620dc22cdc21d1c42166c3088e208d630bb402546119b063a0c1d6836903fe3a5a2cdc1cd03964fd22c7c49309320bda230c55903350f5e27d92c486e71a749ac834f89f6118a1a2c30d05e50af627b84fd08c5081e27e914e840b0eec1e180292535077e27983ba83270d6c34e92830d3d0516278855105ed04f619a814b0369044618986de818f052c0db40c58cfe1be204bc6ad0df1023e25092f70945019627580590bce1cfc072406180c245748ac40618a2214548b14047808e0b6c0308063866a0dca030c1c100c206fc02381c5152201a45b7806311822ddc46195110b3a163c06287dd012e023c32d811100ca031a088c8c1118602cc20980c681df0e64209408f837e070403080632a22071454888c11186023c063c0c716f5023e06287dd109a01840e081bf008e0714548806916de018c5bb80b30b3a166c1a783450b1e012404788290d162e048df8413170619d4032408f8f8e0ed40478399237e2df433c8b82818b06fc0e080610092011c031951116ee0714548806916de16742cd834f0e3a1f140778b7b018a023c5c1865b0cea2e042f3868a81df07040df88c11186071454880c7818e003204bc8c11186025a062c7c50e3a01840e081bf008e0714548806916de018c5bb80b305b616742cd834f068a163c024808f0cb646fc42787df08260e645be81110cee1a2c5c0408f80ca0ed42f39521170101961cc8b7d02860aea031c04700c207040e281bf0092018c0328a9116ee01a46f58b6f16fe17940478b7b0d624e7c1308b7316e203143c1880f22f903161a9834f040a081c11b82251b15023e2f281bf038216742cd808f170645f419b82db102a1eb41da839916fa050c33c82bc811f17942ce8353069e0d142c7861d101a205c4238787237e17541024063808e023c0318335027e160c0dd4063808e01840e081c5037e2a444618b77118201a45b78063012f179c5c0850326f5018e0e08061037e011c0e28a9100d22dbc07a8b7700c6012404b81c1037e2dbc2ce859b06a60d3c10287850f5a0e741da4063811e011c03081c1037a07140df80c501ee018c5be814309ee15ec17b842309a2145c1fa9422812f069c0f08b72811f011c030806316ee025c04781c1037e018402381c5018a018c5bd8b7d09ee050c07a80f7073603ba088c5e7170219dc9ac40ef837e07045be81c30532069c5b980ef1b6e1c3409e40ef837a102c11b8e4500fa48bca7683dc818b2a449bc8a9c812f011c03081c1037e01945bb8b7b0732023e6e2808f0532475472b408f846e38fa032c04700c70cd409f81b2808f070c0e08061037e2b7402381c514fe019422580631bd603f412d8ae7244e161430840638382070c0e2806114fe223c44881bf15ba011c9bc8af100c6003419a8299012e01f40dc8aeb0af2160c5798aed0792372404791d51cb9023e11b8e4480cb070c0e08061111e) (ReplayFast.packedGroup 6 0x141c1e983d115aa520c6e6417b8426118c730862f261e3aba056c08b02f602b422c859b0b5e16d4026840707be084c0eb847528020e2401a82210f7e360c72d940883af013422c808b015a0f7c1098d73291a37c20bdc70d0e7e16d42d7804d080e1c340458785167e2d0c0bd87490b5e16d40268407015a022c0408d8903f63a320bdc5af0b6a0134203870d08b202b4045859b07be075c03d82210e1e1f3c1b8846908b63a640bd84a70a0e1194751445b8b6a16bc026808b0f0a2dbc203437188b202b4045859b0b5e16d4026840703ae01ec110837088b3022c05684590046005c6bb4459815a16bc2da804d080e022c01581d700f608840e581c92612047a1b8c3df260d08863c6821282f70f3474c40ad8b5e16d402684070b66073401281cb283d022e5768e68809b084c0e681c9009a0884056821d02f6370c01d83711b4201f40548ae3001e38646bf87150efe022a1b8c36706be230c0268371003638621b8c04d15ee05ee5858220815b01341108213015a067c5858dc2815b01340e681c9015a05ec6d04221813608820bbc21300761c443ad81768443013406b8da1039a07241b3835f04420bb43994221809a089470c413b84fe513a045d2bb1ce901360268023003a022c6cb80d7839a0724557408b81161ac4026801d0046008409d82211b2d0136109836706de013404080d7033e08bc0bd413b8426377c09d8dec81af022c06b821306e201fc3588dcb027636fa1b8c08b01ae4d8c1b88b0b1b950dc606b821306e212cc5858dc686e3035c1ed8507009a084c0e681c727e2371c22d87e30f16034411882171c39013606b804d0ef61cbc1b885070f89013606b807d03ae2b8c026417b82f61d0a0bbc19f02ed05ee0e681c7039205ec5bc8085155105ee0e681c7039202340448a9081af022c04d86a50136035c0bd87c708b216cc2d784a9039a07246f48e9910ba05fc23a8b1d1535116622c87d306ce0d7c46194e28f8f52040bd80d708b21f0c23487c70e060f9474c8ddd1cbd1f1e98383e51c41035e0bd81cd0392026c05680d71b511a962e394d681af07340e480ad06ce0d7c3528d8d1186035a352c21306ce0d7c461946e82f705ec0e681c9013602b410981cb1b523884112874302521a920bdc1cd0392026c05682130082366c1f2817b044a384a3c6c035007635c23bdcb0b1b191a963528a8281af07340e3871923661f4c11883cf0812035a3a1c1cd038e07246028b71010e2a820bdc213038e072c10c8b1b180a05ec3c746c3844a1dec5e846a58392072c570808716350e0e013811e8683084c02080431c810a4638c941882f704a438a408b8b660db41b385af06be0bbc35288910e8605ec14884a906820e0c0e481cb011637d40bf8bcb15ce04345d8408b8392022c6fd817f08ea2f2a1c1c1c91cf6378c140817f17610d063a186a5039a07241a08e7b1b4202b410e87a11c310d0635285b30b5e05ec254836706da0a443a1889106be0bbc1c18341106a36c21a0c1cd03920d021c1c1cd0392363c1a0c0ad043a0e0a14ec72f0f8a36320bdc74311220de4352836706be0bbc386817b044236c4025878d043608c43e387a3232e365a110c1cd039201f41a0417b8e861a940bd8e7b1c3206f611287a082f722441b3835f05de05ec1c182251c5905ee448836706be0bbc00e82132922394c045c01d0426012ca48850703962dcc1c1808b28de1bf436182210d4e06f43ae94a902f205ec094808d168106f610981bd0f1e1e8c10d826f064e0a7492e474386ce0d7c177804b0a0e084c0e681c71caa1c343a1801d28de36fc03f8e59008652a43c79407043520d623a828119dd1a96448836706be0bbc38686a50e8607340e488351b4201f405680a9043a0afc01588f8906b084c1bc804b039a07241c1821d015a1e3410d82310f8e1e8c13782a51b351f1e2838213039a071c3ae9483158e36323c6c2130096141c0e5878f0f1a1d748ca948302f609bca4f8d8d02561c5403f88a5239d0e0e109804b0a0e072c10c91f50f1e1e343ae919502f6527c09581350e2a2d045a3838308ba2d123a1c70d042607340e48e551b3a01f40568aff043a1f1c6be46a586ce0d7c17782130d4a395400e8e5900861c543c78a8b04311a9602585070426171c5bb8e7f0e86022ca5b86a4811720d441b875d0e361e940bc8219293e022c38a474381021d0a5bbc5c701020d9c1b7822f0096141c10981cd039218043608b731c6a08943994b738d4a20d441b875d297a52a210bc225042d2bfe0128aff15c52dbe59f874916870024002935a967f002c003935a963b02245d24b0b80fe4e92109c72f04252bfe3c2935a95f7041c5a742138426380257bc72f1b8651bc7024af588e24e9a579cda500363872576c5d71c792b8e0e681c9004a02a256ecde702fe36920ecc02303b107ee2d985b503f5075e0e681c926b6075c054472f8e5e38e472c4a8b844a38521decb9b15c204345d241fb877a07ea358c36706be148c358472f8e5e0db40e3835f03962a2c0a44aaf813602b23bec27d0ef92a960e481cb091a4db254ec3ef25392a2e9e68146950b00540fa91868163465c00a80b09503174c752472f838e072c0a382990e5e071c0e581490956175c1b3835f05da012c28391a11c951cbe74381c70396051c0a484ab05321cbc02585072341))))) (q (q (q (ReplayFast.packedGroup 6 0x170408285bd0ca60b8c14681030c66020c298800500120e5c269818d0152047c47188dd0eb61e1446c4185861e170408285bd0ca60b8c14681030c66020c2988005001205f408f818514da293c2a492051456134c054875b14261e16272837d100611f43f687d68eb716b42d5806b0789134e2de84d2830b49f4041c30f0a6216f40408067045e0d74120836b04c60a3c31986d90bf2155c2a4873f0106299c5368883060a10e40c286cc81070c3c04091e900ce08bc1ae824104c60dac14786330db216f42fc85570a920fcc39f8105030e001408f821d04e2020a3acc55f08a61374a2887b68107170491b85a1000a00240ba82ed10da241c9ee8083036e04fc3ee473f91d223c442c88ed0ef610e49088185830a2102082c5bd0a9e154408280810e7e0c3c269c5f904c608ba082c5470eb61d642a985510a9e00248c982710b5a16ac2d085bd0f0a1804319849b0c9a0874978830f06b60b0416f82e105ae041447488f1111e231447788d30ef613bc908883f0e3a1d3c5e3868d0cb6198c2f388e711b2134c1e281270f7701240ac41058fa61ffc53b87bb020a0bb453692a50fb91ffe31985a10a620c1493e86cd020a20fc38e82ed254a1f744eb8a6b178e196c33086f914dd1f7685f9105138e24dc0f191828fa7001400487c785da23f23c2c2930232040c2a3875b0aa615442a78009232600142de8601061e478c95a835b05820b8c16b87850f7e1eec45e87f70ed2210c40086a10f8b0bbc47e47bf94ee1fdc3b4884310021a8417789f68f77170427787bb0f7e0bb435e47bf85de27e23ddc5a10a620c143fb92530eca1da43a7884302ae200409386a105de06dc3c689d70256246a3c6c6a1217e44140fa89368f0b0bb446a477b8d420bbc46a475b8b824c14a8982928eb316b42d082f707120a4a3a1c5bd0c011cfe2de85510a9e1802399c32f24111cbe7ef9003054a4042396c20d125222644bd896f0b8200142de895b0cae048c31c810d0b523fc40ff90388e1f3c6c7a282a71e511a2e16985e30d151c3607f870d019603345ff470d980e032465046b184aa0392308c02f091a012a2dbd34b0c2501360a4814d09fa01322dac50f184916ce0ae81488b5f1564a7345a98b4e3c0478682811dad169e2d38f2b050a3b6a2d3c27f04fa3b922cdcf431e1609fc794458f8c5a5082248c4632736119a22fc6d90cb1116e315848b0095116627884ce88af160c06584412a0206e41ad835d066a03fc07e925108ae01f42114457888203f407f815d004e108c22b8369023e063410582f288af0e0c1ed809f023d012e025846288ab10f422491c487a727f44ff85c48097012ca3843cd80964e321c4c04b0b1d05160258144870b012ca7d4383809653c21b8c04b29590dbe02592ea86db012c8aa4369809653ba1b3c04b19e50d8602593ac86bf012c74743418096491a17bc04b09210bd602593be85e7012c9e0429d80964df2110c04b1ba9084e025937283f7012c1b041d78096486a0e6c04b2425072e02592008393012c3dd41c7809648aa0bdc04b0b6d05de02582f68253012c17a409b8df60c8c93540938142125a045c07f179d013616d8172809716a41b385af06be026c025852b294d012e04d80930116013410981cd03920d9c1af928503f63a446d980430e1e1d640948aa51bf20bcc726804a8253026c44840ad8b920fbc99480030725026e04d940f0159035e0149262815b02b40bd8213015a067c02681c9039a026c94280930b661cbc2d484d70116071c7488db302ee04a455287dd155a021c1f78c3a815b024c3ff409b812602b406b83df01361ffc1098093011651943e9817b1d363a4420583ca82f7022c109803b0e2a1e8c2e9930f1cb1026e026802d00f6026c9ad4129811636cc6e98df902fe05da056c04d02522a9410981d70086024c056848b08d2174c6d98eb7011637e43a08e32825302b423480930b661cbc2d484d70116084c0e385af0396149c0bd8e911d0e3a0c25a84550a222da40948c3c82f7024c10987dd0086022c38891a508ae2a02056c213012616cc39785a909ae02b40bd808b03ae07ec74d93e91d4907ee2e981d781260e120bdc63108bd02b604985b30e5e16a426b85af009a0dd49074093809a172402683750e5e0db40e681c906be0ad40499285015a2a9431785c502f62b741af81d70e5e0db415a817b06ce0bb40258507009a07240e6928501160a742eb8dda83af107ca0b417b8426071c0e481cb11a6223c09588c0815b1cbc1b6835f056a2244397836d06ce0dbc1af85a71711024e0268093015a0e5c1ef836706be0bb4025850701160d0438c87d302f6175c1e68e4682f70f3474140ad86ce0d7c176804b0e1a1cbc1b682b51d162e22049c70d009a0dd400291e4812318bc2e2408b839a022c02681c9250a100c06b408b8122006c0458dac8123389c045c5cf15e501360bd8e1d042602b402683f7012607bc0458da5003a0f7c1128ad11b0200d498b92f30e5a0242049c08b1b4a0074109804d07be07340e58bd1044a1dfc1b48731256e0ea40498d8100e6009c56e417b815a01341fb808b02f60074586417b8426010c026808b07be1c643e1939d25e6022c38a87a30e1e1d6402683df0392072c308930708d205ec74f8471070637c20bdc5b3015a0134109872f0b5205ec26b862f08ca) (ReplayFast.packedGroup 6 0x9fc46a8005001205d448381b90ffe07844c247ff93ca23540028009019202a443680871ef51f5e0e086fd0b5a14c400280090d9a49f44228081010e05d4959886d120e08d495780c9130918662a781f103e60a0c4fc85470a9e020c29888d503820c144d186fd03ee07cc0f882850d9a20e442088450fb62044959823513de27944c28349016618644f9860713ce15843d0c42707921042141c31d06b2134c040828313f2235437e80830a620704182920310761b34243c28513450a0e4fc881911a904ee0828083000a04941418487027625144d881f7093709fc80742ada3ae0bb44e7832d03ba263209dc4870506020c00281250b8204ec0f1900708de40342328519052a27e431d89a283c700142de83ff072d04ee2438283010617042de8659020a16ac13f89c1119e24bc31a89bf0276267c98886751346475c14a86b70a920ab209dc1f303e20a7c0f1813b1031121e14180830b8216f432c828513821ffc4674283820a020c1418487125e23140878944890f020c002812503e207cc0fb8487093627040878a4e8937070404185ab0a621bf418286cd107221143f892b3063a126c13e829f1362267c084889f253e0b6c5d6928b0bae26d415b88ff024e15ac26e865b097d126e2e085bd0cb244ea243c1f7010617042de8659119e09f489d42838106001409281050506020c2e085bd0cb207dc81c428392a6231493e8081044a24dc494830905da0d74117410581060a0c4978953118a04144a2810f0c761e82082c083050624bc00491930a8e252c082849b04fa437c86c84870a22436a082c28502090a0e04187d705060a144e088cf106e222e3d589a2906f18cc04187ff936218d408489bf152a227a141c7d70206020c2d585a10b8216f4141827d119e268c0bf82950f5619644d88f7506c210042ad851926451eae14a85c10b7a153c2a386b706620bb4156c3090c010a0e08180830a62170400285bd001238ec86f8e370cb2195424391930a9e151c86d90d90c0217e4288826311d229b44dc82fd02fe0a0c08386cd1eda22dc41c884501521ecc99282e90f56049c0748341063a4acc156824513ae069c4ca47d78106041424d87a18b8200142de8659024a400a24dc1050b7a002423491930a9e180410e849b20063ff42438fff04321444714878e8937151c0049193020a16b42d0849b071212248769109220214444748a6d184a49f2082c083000a16f40828601043a1e847fb81251fee16b42d08009232643641c4848921aa436c8d4930d0fc51e8610e87a08f1b09fc4d141058c66020c2e080050a9e48dc1ff812526463fdc13f89b0810717043c687d7106e020c9ee83070a92530435b40839122020c41b8549052a170491b89ef044a0fcc85f4083852a1e344fc8295020a1ffc04189e88fff222c3eec29511a9020e04188370a920a5425dc7dd13dd020e3eb86330106040c93e408391220a542e0878d020a16f43eb865305c616842988187051a0d640db812701060c0c00280090ffe1d9425d874f0092082447e8937021213a416881568fff00140048189021223f225dc00500121d943a788fd021213a40aa40838b42222c2e0878d020a16f43eb865305c60a341ac81b9010616ac0b988c30b821e3408285bd0fae194c171828d06b212ec41b8549052a48dc4f785150a261ffc7c444bb91220c0c41b8549052a170491b878d020a16f43eb86530c6614c405a883910861fc43b481890206042425d89ee91870014004940289770014004817511fa241c3d98141024e27ac2af845309ba12ec2eb910c9123020c448829512c122463c688370a9217043eb93dd0d6e0c1ca60488b8f1a020c2ab874290bb0bb414a83310d6d1f5e3c680830b7a1f5c2ab86008faf1f5c0828293000a047c170828f060e20dc2a489ee906f16f4041878d0c011f5e0828293000a047c170828f060e23542e081050a0e1194170828f060e1e3435e85ad0b5600242d094bb220a42fc149836506b24d943eb48358bae018240fc9f913ee18d44f447ff8012141c1ee85a1083e06e43eec17512091f5e0818005001205d448381b702ba050409f820913f227dc4f489eb138e24dc22982c903ee207a3c6c105000a0c4c2ac86d905264cc4147478592d20df44b7475b91c60df446e475980de082239fc96f011a286a0c2c085010e25a2041c1850db2020a0c2c30f020a001414991e306d60b8497f822e81070c3c08285c10b7a194c171828d030a141c04194df09a5020e18785ab0b42020c0efc361045d020e39f81c10be2041418785c10b7a194c171828d030a040c31980830b5614c41ae824104c2095c12f875b03be1a743c28a4f14ea1c0421c87590c1a19cc52f47858fee1d9c3b4871f108602d435082ef126e27cc4f0843900b2039a3adc88b0fee1da442180b50d420bbc43641df820a020c18785c10b7a194c171828d020606142f8873f04be1d6c1fa824106ba070428384650c66077c3fb87670ed21c7c42180b50d420bbc4f984390f1a039a0efc5bd020a100431985ad0a62293c53a870108721d640ef8a5e8eb7097c13081c10c6614c400283ff24fa293c53a888b12a61c0421c875914be1d6c509807500b21794761475b8b5a077a39fc5f10aae06142838633061e16ac2d0836100ce08bc1ae82410e7d06160c2875b0aae1524474475b861e)) (q (ReplayFast.packedGroup 6 0x151c02e855313dd020e02e80830b8200142de800902fe15542a58559072e0f6c2328125031a1ca452386d5217d05fe02e80830b8200142de8659031e04940bf827503c61ca213ac13b010600140c781250b8216f432c805d07ea3fc40bf810f08ca14643ee417f82fe087404185c10b7a196402e83f50c02152491b83f3148e432428890c282ff09d409d8083000a063c09285c10b7a196402e83f51fe2238c08388b1213225bc2f882ad02fe3da2156c22d1032251415689e884eb01742e080830b7a19641fa8a4f080225bc8528005031e04947f8813b04ea09e47178e2b213214c436685f907e621142a49237080a291c2a987ab23ea090414f92b2880316f42ed43f580ba1cdc0c7813b0eae117c2d0855b07ea154c0418005024a17042de865908021ca45278637149a16ac85f86b706620bb41b1880f0d351d5e0418005031e049402e87370b8216f432c85a108021ca44f4800500121cdc2d0818f0a9202bc04181250eae01742e085bd0cb21004394813b149e18dc52685ab06124d4c15689448eaf04ec02e909105023f8a39bc13b0b82119428c829513f218ec4f445a1810600140c781250e6e17042de8659027601742d585a10a9248143948a4f11c61cfc31b84d3149a0d8c34f45a1810600140c781250e6e17042de8659027601742ad83df08be16841f983ff25a21d5c7f685111fd51d5e09d805d0502424484e9307008a427a2d0c05d0ead117e536863b148d063e2e080830b7a196409d805d000a155c1cb845f213a42cc140818f1fcd117e2e0854d08ca16f40028557072e020c32c805d0b42117c3948a1b148e0f943ff87371ed11ffe004854d0aae0f6c02e85c103221ffa39bc13b00ba3d3c1408f6288bf155c2de818f88be063c26986008b4300242a6855707b6170404185bd0cb204ec02e90a121860a042fc86011fd6098c22f8c02827704ec02e80830b8200142de80090b4219644d887370aae15341cb83db13721194394818f0fff530c85f4737810616844d885c10b7a196402e8005024a1cdc14a87ff240a146439447ff8b42020c0028125136217042de865900ba11942ad875787fe1ca239bc08313451ca69ec90af219211d47f645a18106222a2a9c5c10d7a42fa22fc083000a492a0c6c0830b8216f422f405d8106170400285bd001201740be85530aae15342ac8659072e11941ed85f90c02098c10e8c03031a16844d889b90e521cdc3ab84710a2240b23abc51122991cde15f91348e5301742ab80830a6205f42a9854d0ab217042de86590c0208742fc8263180602040c6809d0b4226ac4338433000a0e5c23289b1264627042d58635137e4d4c49781f103ea07dc07387370faa0fa423784752061168600483db0b8211942de8005072e1684142827f201a401c805851108de291a2d0c00907b6170423287290b4244d413e90328b4314442d04729a05a09f489745a1843204163c7875d02f1017602e87ff0b7a04142a785470c020a0c04187291345041602e87ff0e5204143ab825f0b421b7411747bf89d20b5431a883c8b43020c4d885c10b7a19644e085ab0b4202041b0881926a61efa3abc0830e5226c42e085bd00ba1ffc32c89c1020a16ac4ad875726a608943dfc89f137e042431a927c8eaf020c3948105000a04943ab89a70b560b940b9806910ce10dc02489b10b8216f402e87ff0cb22704182853112b64d4c112821f137e039c31a93c50e6d1eae184822e8e5301743ff8105010616ac2d085c10b7a1ca42fc85fb0a9e15241b083f304be08bc32c83090f7e1af43d5481985ca001400480af0152097c3ebc06904111efe04185ab0b42170400285bd0bf217ec2a792370a920d841f9825f045e049418486bd0fad1ca608282670e521dee172820a8e530414133820b00ba1ca43ff88bd020e0b340028083023a04142e085bd06c60b6417389dd14ee1954277877b2022400c15282a724e64994344477b89de041c16682fd0a6216f431c8a4f0a9e1804269808124a601241064729820a099c02e87ff0b7a082c1ad836305ce0b943bd88190c6e18ec526854f0c021ca43df4819a4fa0204112822f05da25823bdc1070fa51ca604084d28937126c13e82852275126e24d903880bb041402e8819106e153c04188cf11e20bfc39482670a62170400285bd0012082c106835b05820b6417382e5009218043bd88d311de195408e888f09a61b2c31b84ef015203a441f823f0c7e1c743a788cd269e056411b82a921bd20de47882670106233c2d585c10b7a19644719353251e23bc41f82cf09ce1d3c105820d05ca01244478779821a056a394c2670db9017608285ab0b4216f402e85f90bf60d8412f822f0612235236ec3630415017608286d50b7a00142a88555072e238c04181250a9623a400483db0b82119446781ef0dba1b642fe9323043a097c11790c50152008c3ad918d01b623643bc806d0e5216a401b805c820b04143ff88198daa1f723ffc13b0daa0a5404180050aa2049436a85510aaa00242a583db0b82119436c87ab0faf1f5c80a827f20791f5e4f785150a2640aa3d5c27d050a043c89791430a2a291a30cc51513dd04ee04189a30daa0a52082c1050f5604ea141c5c106122172082c13b020a24dc2a785bd0c02020c4d186190a9e151c0f881f3050607dc2d089f911aa27bc4f282ff0fae) (ReplayFast.packedGroup 6 0xdc44748aa9137251ac0304aa9820e3f4c2e88fdc954b01742e085bd26be100c2f694be93fb01744778176909301740bb85c10012227c44a8899039e1cac2be857307ba22dc17686bf217d1cae45788a3029622d41e188a9073242ec82182a9213d09d60d486910d2a18cc02e85c1000a16f417382e305ba0ba4160836306b621241c9808f0cb209d450c814b0e56228c44f88a9115a22c445a88af06fa0e644fe9069054a445a50cc57f099d1cae2de80050726052c3958a190e4f1c9c4d34a1995422a6c02d8d988e5716f4002839300ba51ac3938a1911c2066c04e8a8314da1cac54dc933025e2522395c05b039e1caa536c96d073225ca393c9c91276281c501812f14d60434536817e84eb16f4002839300ba051c26a827503360274393875b143e51ac541893b1406259408681cf02fd2a0e54d839912862a0c4b64a9b929225cc541c05b039e3baa50fc4d50eb62a8454d475b954a274c09589168e4f051c2de80050726228c45488ad116222d4457889306fa0e6409a906884eb051c26a82750eb61c9c466475b828e13542de800507262a0c54d8aa115fa2a9450f875a954b04b40978902954341a483b83b11de52a6e26a88291276281c535904303ea3bca541c4d50b7a00141c9946b11c2266c50c817f105224ec5038a6b14db07d476a4275828e0bb4466827511c2278450cca1f0732250c50c8a6d1461287e4a48a43143e29b602d837d00a1238646c88e7073223824cdc10d020e238a13ac1c30b7a00141c9800907b226244cd89af135609d44d3499b820e1d6a4c4d01720463f6400090088eb716f4002839311b21d6c47181e3202d2336002800911f921260d486950a6f112c1e141a98d221a54319805d000a0b9c17182dd05d20b04024807100ee112c0bb855d1092192453683bb06f60e2c245849d11de052c46681a90a6e297c45e8953025e138c535815903ba1d2c4cd876b241a03240598923064206aa29bc00500e20d8c1b582ff131214dc45688af0a82109c54186cd07d21f644204a8380ba0204117819b11320234447498980ba0d8c1b58a35143e150421386cd10821f641f48081045e066c4b9808d11cd14de02482c106c604bc2718a6b02b21d3441d86cd0a8214dc2a2893f144623740ee93c3131203a490641a99146272c4ee89d3139a070c2a084270dfa0bfc27181a8919b01742e0800906c60d6c2ba85830b021adc1ed82ef032e2a4446688d313ae05d448148cd95062332548c0cd24192336466899502ea23ea545d10513dd2a0e2e086b7126e2a060ee910514de22dc0c08a5694db0174002807700e2112c0bb82c1125e270453683ba907315ec41c4a6d8dfa227c0e1899f0aba01241c5848b135623bc2a0814b136a04bc27181590e9e29ac3db81dd084e10c44c089af0c0e26f2535d05320b612c482b49ff912a077444e49fda1263fe413e90d491e3257c04e88d290930ba400282e700ee01c422586950b7a0b74171869110920e5c1dd48e99192233c462951f11d12126002812300ba01dc038844b02ee151c024863305820d8c1b58849045e4e441dd837b11e223bc0a589fd1486273c4d8896f1162238c0978107039e3f424fec14b13fa014446988c9119e239c0e781e3025e3f424fec89f113222d40f181cf1fe64af47f648498b8216f432c800500e2012431982c106c60d6c04080a1013e1b3c1778849128a22544978929118a0bec413484993d2235429f88f9104e212247cc30105fa3292424c89f1132078c0e7884891e3251444a8051118923be2bf88ed828e1352448cc8b0a7632023bdc2670ef5222e2b5857114c50b3e31c82cf0d1106c60d884210bae06c42c1857b11162244476814d08bd23b615d81490aaa0b6c15b832b1309230e1958e0c9117222c2eb88911a8244a2448c2371f81222e21081b19122222c2c281b1054a398c30941b18362222c0d7840e9117222c0d8800901b2155422f80090362036411888c2911706c4004857f01b208c444588c39a822242445c009036215fc06c857d0ae6170444586bf0d6e0cb497648918bae44a2445c573052a222c84784c922f614444f7488b8ae618620d8c5c10bae06c42b9857d1116182c12e823f065a1afc30c916c911706c441cc57d0c2506c62eb85c11f8208dc0d886130de215dc8b68467132a143c8b041b18bae3f0411b9129036241ec15291d5225106c641c858503622176698860a8bb717042ed483d8b82120c2314839829220de2aa814d0c26206616d8337056d1ffe26181b68fbb1444505475784b208fa39bc6ab0bf1176e27c84f308c5073628f85bd03ae073431085f90d56182a2d0c5c1283a1ada2adc403072d15560a4932f0299154e288875e8a8f1704231857308c9117e82d840f8ba2422a200c225003650321fac4531ce611da156c43b01550a0e02481f5041a24ba13ac429136a137c4dc853507923a1420741e3821e0434447418d8b8216f414982e129d505fe7f18fe71dae3fbc1d881f9127504f64a789510bc224ea09dca3d07322842041c13d037101762de80830a9e154402e818d0c010176041854702fe078c30c80830a8e544c2448009232604ec02e90a11fd60a0486141e38106151c0bf9513091217042a886bd027601748548ff50502434a0c7cb49067a132c0db418d810615442a3828282ff002404191930aa2))) (q (q (ReplayFast.packedGroup 6 0x25544a58775126d0296049869105c602944d7856d0ac2270c4dc8775134502961ad809306c610342b680a4881b0bb44f340a583520b9c34880930d2a01742ae817705820ba40528aa10b1a162c004836306d615843aa844b088627f457b83d904a2040c934815b01021d44117871f01ca02cc20680bb241a09d47834755812615842b382dd05ce1a4434a805d0aba05dc1ad82c105d20b8c0d480a5154200141b1836b15fe2cfc4228123093a1d5259fc5c10b7a275c4ef89d30df2133c355845d0cb12bfe0d482dd0d22024c34a805d0aba05dc17480a5154214dc00285bd089a111c1c98aff108a27244ec8ae30bca50b257fc69500ba024c2ae8177088e113417482e3000a16f409186490bf12a8602d8055132a15b42b089fd0896285c505877513c127f644688830eea21b24caca01089621e2395c1f9054e433a1e2d3f903ea07fc86e40a5800a0024457856d0ac222fc45b877511f9024e0d486910d2a001417382e305ba0ba41b1836b01262a84451889f112a2154457842d0d9a22b43958899045e029420183fd023a0f14422884980b222a2395c2e91542024c4578855085a1b3445682e7112a0b8c44f82dd114606a434886950b8216f40e7872b0cb24774454805910922652395c2e705d22a8444a82e3113e024c4578855085a1b3445682dd114606a43488695000a1924091872b108b2bfc29b472b839e017402c88a9088605dc395854713f91f167f181f91fdd1b3617482e7112a0b8c44f82dd114618cc1b1835b0d9a001400486cf0f891b3642a8251038a0b041b1836b117a1bf417f8541167e226411780810d9a2104422871f2566038c18f80b3241a227259fc3df0b7a534a550c09303521a5431982e705c60ba41b1836b15422cfc497894310be10b45b8822f12520bec5b7893f01122dcc3248b6896e724bc02e8005024625140cd84e9021a14ec4628d9123bd2dc61738b3f1286024c42f842d154206a434a8b7116de24fa5b8c08105ce0b8c49781a90d2a18cc1b1835b16d21b3c177893696d30f7c2de85f916e2254a59fcb3f01260d8c1ad805516d12dc617f854108921b341e2884106f647aa5b7c44307852da6176886c967f2a8404981a90d2a00142de82e305d22bdc091849d0c922d0c1e24b1d83ee3c1a57bc1a90d221a5417382e305ba0b041b18af70c922c74499892f128a2bfc0868eda963b14dc58e8aff167e273c0868ee303ee3b5a58ec53700ba267c43389af163a26c421682511e3e3b6427482a902120564467875103361c7c9f74af78b8216f432c8af709160eec5a1c44329c12bde57b8933125e1c3c57f85d11e212bfe59f82a715fe3c3a59fceff04fa3b6257bc53707862cfc2d28f1f1e2a3bfc76c8f19099e09f425889b49543024c0d48691000a16f417382e305ba2a848ff849d1686272449d8a6d15ee1c3c59f81f71e012d0e5a1805b00ae217a5a1caf7167e3cb42e98f24967f2c7459f8aff04fa24cc0fb8ee2967f175c7824b1d933e24bc38782a703ee3c3a57bcf1f0ba63c52550c09303521a4417382e305ba2a8456e8af715da24cc42f805715c61c3c586827d15fe3b62586cf2307563c9257fc27d054e3b9a57bc99f125e29b4557c37115c62bcc5578f1a95e707dc78983ab1e292bb6536837115c609f47718ae783ee3b62571cf0527fe3c0a56ed20b13c114de29b8f009543024c17382e305d20b041b1835b15362a84568c2ed13c12a86536805d000a047408184ed05da0664040886d13ce10b49374a9b85da24da3aac0050246123c081863300ba170421285a5099e052c3aa822f26820bb406385272a1e1d6c50f87d314da250c49d8399129129b602a805b10e11f4e77e86191de91d5654d87d3134e51ac3aa47d38fa627244b28a0710e2073c09780551dd51f4e276805b02b61d343d3875514da073c17d82888eab016c7828f1503ee1d52049c1a90d221a5400282e705c60b74174836306d60d6c0498123023a127432487d315a211342238adc953724bc49d8a9b15062a8256ec5bd0bf12b46a6685c10202027417688f90d7a0db435c4093800a0024174836306b6024c3e34ac78afa1ada1b8c995150214da049c695012601742e082e306c60dac1ad8371045e02749a0808101422b1c1778ad10c92151c6e74ad589d213b45014ad18c6627e44d188d5020e49f2563c05d0b8216f436785f9089a05dc0eb86f10d6d0dc61b1835b05da0dc247cc2ef11f2268a557c2a71e8923e647c8936954b2a047918f2507563ca2540d38f075e0ec488b49959e02427c1d790a291f325844e389e1039e016c78088499e1e0a9c77f45379e2207dc794437180ba0d8c0cb88d50d2a06a4049853705ce0b8c1b8810713450dc6424817f06e2268a424c0050b7a4c2a1b8c937039e258213ac92d039e2562049c1a90d221a5402e85c100120b9c17182dd05d20b041b1836b06b609d4223809302ee040407f8081013e21244fe814b07860dc42bc858501920f7417686bf11d223e45408107154a26444c58987132a0e640304aa595162a9455481dd155a2a6c7ea4aad854a0a9c7f04aa99266016c4e44aa5904e3b6c7738ee1233e3ba2540c99f125e269c4c0805b15010dc60d4869504ea111c1ad836b05d20b74348810101fe27f41e1814b06c60b8c1738093013e212402e817700121d6c55285770de2) (ReplayFast.packedGroup 6 0x5da34ac2e305ba05444cf82e911460bbc34a809300ba001417382c106c60dac03b85a907ae05dc2128441087e2bb20a8c2ef0d2a024c02e80050b7a0b9c17182dd05d205440bb8425088210f421f843b15ee2dc41c9840d15fe219c4de8b770bca269a5bbc2511e362ddc0ee898095ff14dc02e800515fe16a4152812313fa127c265814a9093227c45c88a90bca166a206ca6d109221520a8c6950126170400285bd05ce0b8c16e82e90d2613d427f84fb07ae052c03b91ff08c61dd439c83c5081a05444b6c2a923f91ce656e853685df1a5402e82dd05d20a841778b790e7214dc4b681770d2613d456e814b13f925b617786950e7214dc5bc82a101260b8c16e82e90b462b441e189fd054a2bfc78a889f28d604ac2bf88fe8e732de417782a10d2a024c02e85c1000a0b9c17182dd05d20d8c1b5807100ee13fca7c81770cb6157437a86130d06483406484c7016603a41178b7d0e7222bc520896d12221bec17d824b18511ce6160873916fe070c0958b7a96ff22fc44c88930df60c8c8e082fb049606fc8f84739816601740bb855d05821ce40e18b7f16f7249c47b86fb06462dea5bfc05d064206ac3b787730e9e21440a991c1020604342518a5296fb227c4d789c311fe0c8c8e0812b0e452de617782a10d2a024c02e800505ce0b8c16e82e91146267c0e18b7916fa2bfa5bcc2e905ba228c0e182e3133e0a8434a809300ba00141738b7916fb01c403b84ff29f205dc32d89cd05820d8c1b586f50c26277c90680c90df603a4481822f0652257c5bdd1c105f6092c8f84b7985ba0b8c4cf82ef012617442cd49ff93fe4c0c77d4b3f84a6092c4bc4ad1828e15fc0a549ff95ba0aac79647c793fe228a206c3c5114622c4206932285ff0bfc4fc42ef8542012434a82e906c60d6c177873900b62b4239cc00500120d8c1ad87c685df13fc1e142a185de0ba41738b710b621a54049805d000a16f400482e3167e26bc5bd89a70542113422389bd07b20e4c4d585e51e663cd479d837d28d60f244d8934713710a8617482e305ce2dc459f889f16f6269c27689af05ba267c2d884250d2a024c160886716f2094490680b301ca1a5c29b87350e721cf432d88470e9e20540ac917d054226f48e0860513852dee17482e305ce2dc459f889f05ba267c2d886950126112430586970ce6052c4da812f13f92de643389af0012260406a81dd01763b1a5bbd20d0166387a5b8c00500e2112c03b42ef85de2dc25b9d0e10ba6435a177c44b05d21a542d88093000a00241b1835b0d2e1154177886d00aa23f25b8c2e90d2a16c4049836306b61a5c5b8805b14da278422691c505dd2dc60028009115223f402c82ef10aa11348e24b6f915e016c5004b3f85d20b7459f814b01262bfc2d886950b820d8c1ad86970a6e27f434186eb054a0bbc4e34b3f967e16c404986730d2d2da64ec934310d52bfe57f8f10967f18843054aff9e3a09fc77f4afd8afa182a57bc5b10d2d2a86226860a9537217c0028071128622544998009028e23d4069812b01723b1234ac2e706c60d6c54d4283854e06a682f84b120c10296833904d04fe4232049c05d0b820b9c16e82e906c60d6c34a8691012602943708283126622540d48aa102ee15d42c1857b1296119c0a3875b129219a48438453126e251417786490d6d2a86220843d108b217c366c057127506a617382e905062254052809303521a4434a805d05ba21140bb842508821b3421e84ed1275211644a89330b0615ec0a3875b129219a477d46cd85060b9c42f82e3125e0ba444a80930b7a0b041b1836b087e10ec4a78255051208bc2fc80810c9249a40868944851316f42fe4283814a024c0d486910d2a18cc00282e705c60b7417482c106c60dac1ad8283154210942d28441087a10fc3668a6d05122bb44228123091e133a576ca6d0a6e21ac4e489d904a213b42f28f0b039e09f44af9269010208ba3aac27d1e150a26220843d14da14dc2de800508760e4c21f85a502961d544fe827d04ee1d6c0dd80cf15ba274c271828895bb0aa41528f1e954301740bb85830af6051c55088a3112622d409a8774954301740bb857b0b061d6c3ba89fd07862aa24fec9fd1df11dd63ba870f13fb3bac0fb8eec8eeb0f14206903f0e5707fc82c440d83ea1caa141c05d133e227c20681770b0615ec0a38afd136a19a482d904d05063bea206c441087a10fc53689a70eea26f2052c09303521a4434a82e705c60b7417482c1014a27f4220843d087e1b342068a6d134e26f43ba899e93fb01742e08177038e15d42c1857b117e277c0a384670eb6298c1e18a6b142e016c29b82a71df51dd62f2870e881b06a416082e905ba0b8c17386950d22024c0528441087a1b3453685370b7a001421d83930eaa09dc2068a1713be2bcc38747559e1e3bfc57182a713911b36049843b0882109417486cd1159103634880930c1216f421e800508760e4c21f8441035218cc16e82c114da10341448103108a2bb44e4440d812610f42768adc851329b40ad874d0ea21e9c4088289081a27248be89d8881b29b43878af303ee21c44c38d7b063e3082052c05d000a16f44998895125e25540e181c70c12110421e843f087624b442f893b129e0e4c18f824709da015c57187010e1e2c3413e82772791024e34882e7012602944a1856d0ac2)) (q (ReplayFast.packedGroup 6 0x339467e8b2f01361374084874f0d911abe18081cf0d5e42fc6ad46af838220946918d210d53043c2298fec8c8732046298c61171a0bec0e088248b3f04841258c8118a6320c63f8b8d021e114c8158515206d16567b4943f1ef911de5da8a9917c62f0417d81c5104911861b2836b0b3d0cfe2f4833f0d32190c2e2433f8bd20d8c16082e905c60b9c16e85ed0bde171432194f90d2e16ac26d84f509f61b7c19f838f0d421aa431886af08c211dc2ca8cf50f6e321464d8c9118f6326458983f5885e0df408683f48f6f073c69b8d291a8634ec697845306fa42ba2cac1c3169511de3db87b90b2a11dc448866927aa3ad2448c1c316122ce459e81cf08a6388a23bc2fb0ad21bec448824b104a345c6888d13166e10bc1be810d08ed224637d859d0dce214442992b304862244594cb290a6a14ec6464b29990614cc63f48918df61c8461e842f18fa181c625459d864631722cac5690df62d1c37388510b2a224462c8c530a6a10bc3904595838616542ce8b29165e2cc41be8ccc91232d1c595805b11212d1e1918ce2912315a4373884d0e9e05640978ce28f7322443dc8cf091231bec6328c8111222c446498323085e070c60f47b985f6092c68a86fb064634e46958b470ac614d421781c30f711ede6928ced18ce0bec12581cf16a61edc68c8b9d169d2d4e68e8b53173b070c41247b788a6432c3348d0e88c332fc2308539173a32dc5f681c119761bec2b48cb9085e37b43db8b1f188a1d3c5d5c05b02b5118665b86fb08c22c846658c47198a334465581c300b614ec217856324ae1de2230c6fb0ad232e4217846102062eac6f6c42f0df60df429d8ccd162e32d40e18476999b15a437d83230cd239f490e446188c202042b486fb085e2e845d5ccb1163e33341918669038614d490e4ba1885e3784401853b28b92e765ce8ba3174204845d58539174e2e94191842f1bc237a637d85690cd24872325c2e30c960a3a6f3c3290dc9379614e8573005a0fec1e64de38b4a16c42684ddf898e471440ec44502ed177614292cf03ee177440e4af587562bd26edc3ab1275375e31485c724b1374e1bc8b75250617146e98b889bab15d42bc80d88a3718a428d42f7891653f2045c08b00fe0bdc20b93289ba716f42dd85b910460d3c9bd4dd180fe0d7a6e7c62103ad373621e844b01a5372e31886109b93130c0b2814a9b8f05740a343f180fa0fc41ed4dc58aae05da6ccc4411b31370e8e2861304ba069a6e0c50f234d36fe28887d10fce51626ddc5730a5536e67668ec500023b226dbc377248500460088021003a005c75c40119b6e3b740088f529b6f00640098ec09b6b36d47988013203536d601080171dc11d1e2d887469b6715e46d785290a5a01fc067854907b136c612b9341045d36be2bc93329b5b09f489a8471223936ae99181f50e5135ce12582fb06ad0e5628084fd0b6216ac1ca84068d930b1c097815688f31b2491a847884270cb4109406b80d635ca1b3c30706cd36a62ba843b02ed2ac631d928f021e2ac26d2c57b0799368e03e835e9b4313eca394d9f86b20d9411f4d9d8b1e44126cdc62f08ca118c28b84c102ed36660668f968cbb504c9a0857507ee00b454e85c90cba4a6c27c920502ed365e13f801b044a4a5a108c259047e0d6c1084d9585ae0adc1ac828e9b270fbc5854d918fe621326c7c093056219fa013c02702ba363603b807108960eea6c5d3670245362603b8071254e03e41dd4d8786ca0dac1474d83875a07d49274d81876207fc9274d7f9e1209fc79f4d7da672047a1c1c38308c935ee27b811e9aef03c40694d7384b64e8a2c9c5970b264ac23b1c76303112ff619e8bfc8d7716bc0cb854d0d752df62b48b7c837704fc0dd4d718dd61832077c42901dd2a8e2f18aa30d15355e8be80590bca50f26a0c571018252923cdd1bf0f3608e269fc3210ade06aa698c057058e13b40ac4d27955a25b47e94d1b86761be2683c5f924ee17f2679c5d120ed33be1cb918f071d32a61bc8377217e27c2652c43709da015c166810724d1328604381071d7131de30f92810d610d562c1857b02910d4699d835106aa136626c815a9053060c40a875302ae056c02b882898a3041c08489b2860b0c146934c3d8ada10a43904c3b838215149a288008fd713941be87ea986f0c6473c4c35862e0c4c1868ca4986309542f091b8985305040db4c2389f63072386c0490e19307e2b192d2983b192434f4c1b8c921a6a5f6cbe5162a04246544be5821e041c58f4be1816e091c07245398a722fb45f0853317c92fb629a853b17d914e629f85430a72355a167c4e7059d30260df842d01723012603c4530abe4faa602c56f24493006174850302e12ffe09f8bfd8b0a06da5fdc54f1763110c0bb4b83804a01ec6d7831501512e0628182e90d352df633486e4886310c430d40ef8ace03ba5bdc1c309de1c825bcc67325c52dde3399358812f0cc404b46b188721ac23bcc2cd0ef10e3621d83d1080e0e342fd4aff95fe1d32383c10d0e0d2dc609681588e0f10dc166870695ff20ec9474af78c5e131c23346a7860e1a56196812883934ca42e4936903922a72177c017003a3aea0a8c6a704361b84118861281270b742e0809305de05442d185810af61a0c34b415185de017417382dd05d205444518aed15521a52576c4ff087a) (q (ReplayFast.packedGroup 6 0x18cc15d863d0c0e190c14388b5113e228c45f8899113a19a417d8243104a38c4732827d1bed0a1e15d85ef03860a1c4e7896f148626c4529898d05f6090c412428783860aec2f7866d14c625cc4e989b513220bec163810d0486143469387a9050d19b60e182bb0bde19b4097899f13be043437d85690a6217b44e5466d83860aec535866d12be260c4cf89df05f6090c19382cd021a1bec9e5466d8cda04344e1866908bd19b65568fd48c870aec50b8a03134e27244548a07021a04bc3348fe08c7b0aec02e85c10b7a00242f686cf07b2149431e8a0b07a6280c4e48a011152281c1e48453025e41f231ec0090bda0f6400285bd23fe18f445888b5116e22b445783c906fa0e648a2463d857617bc36d86cf0c7a0d74134826700f223e231ec2bb000a082c094861300ee0ce450f875b150651aa0fec4290df615b40fe46278bb22b8c1d883ad216d17a627487788bb33c0c85881f9212516e60e78ed70b722f640868ae88b73043c57d459d9dc62b9c76b4531885e14ec3f5450d8df60c9c9354461811214ec217870710062c4c3ea86fb0ad21ed20d1cc471622315c0d18ab8871f1bec98f433f89ca13b458742298c923a9a113c2e7041507f629d84e50ffa1f6440141a381121c1a0c4c1890f0e2b320c4c05900aa2d3a090c07919ba31345938cd7181e2b0c02c812b1de63be41d58ef08137026c19f85e923c9026e19f865b0d0a17640d185b90c4e18bc337866d0ce22a542f685ef08c2026c17c8363061a0c6434f84db09f613fc090838f044e07f411481890a1a043c0868af08a1b34941788d2a88ef4034808846f200d06266f08477021e14340c482f186fa401c80f901b04fe4f5a0c4c53f031233045ac8d1f011a1d8c36441899a1e14fc2c9884b109a46ec3a7818905e2023458c450d9a5e34442c9884d0e9e0bc45a04477978a14345f38aeb1782043423b450d8a7610bc5ea86fb0ad248741918bbe8453378418c830d05f230d428682290a62340459a8ceb19f6023417894991005143667f8bb9166633e429d808d0212200c8e1818883fb14340fe8d028a1b2f2c6998b45020e1aa4083850d1ab211dc690450d820e0b342a1808d24da494a113c38f0632048436082270b3a332c6818c8b17d62d840e7850c8b3b0c342ce83bd18d1167618c82f9186a33fc62b8ce917722ccc2ce8cf8844f0c64090830d05f21b041138c3503fa378431e8229977a2ed45d986fb0ad22d1c114463d8a62340462d8b3519d633ec2cec08d058a016c41345318a7e1bec2b48b47237e212c42691bb0e9e14c408482f1031202346724531965e2cb40468ba085e3042436441fd966233f45db8ce71a1233dc0e1854306461bec2b481fc844f04841138bcb1bc20ef45c68b99171614ec37d85690b3a07f2113c12105e214c408787290a7e0ef4636822705860b34584422783821bec2b4859d237e212c42991bb2566089c0c445318a6231fc6488b0f18e2150c04686fb0ad2041ca6c45318382092c0e7850d16ce209459c450d820e0d147fa8ff10c7a52e440d42f1838204843218bed05e21aa41dec729093607dc99142f1962e2c9458d8b1f16321bec2b48323045314ec0fec42f2439026e23085ef0bda2a542ec865b0dbe143429885ab0aa215649a9869f02420d6c160809b03fa190c1148ae1162a2c8458f8b2317da1aba114c1c30452334c5d38cab1996334465986fb06460bf45f684e90ac646fc90e8c21109a214c2138abf0e9e4acc0ba87cb048a1c32114c4e305e232b45cd8ca30b262fb411442f182420bc45d28ba9077a1abe229834485e3138c5f6834505e21aa66588477199d0bc6178845319690bc627186c90e96211c1788593197d190e61f8c491882311c5c28b05188a2f9426e84778b2608a6a5586c883fb17b42f7850d0dbe14c42d585510ab2026c16081210cb607f41148c5b170e315c6278c5525462c1c37d8301011a15a426e812f08ed08a61148b9517262e4456f8453021a0d167f6903304fe4032114c2fb011a08a408781890ec21d943b388470e9e1f64401834516122c44589859386461ba21a2c4e9040a31cc3648c5e845307046468c63191632445878563064604bc27186fb020e164c90e41fd8bda17bc28686df0a6216ac2a8855901360b04090824b03fa1bec1a282fb039e190c0e0808d04521e543c9876924060624191810f020e2ce2321c1cf05f6092c321872917862bbc5ce8bea8c8716ac67743458cb60d145dd8bb9176e2b945d7856309ba114c191812f237e167e6c884bc868b1bec160835b0cb60704180808d068a06241788b4716564acc08488531a0a158c8df43458df60b041ad876906ae0d145a341fd824207f46868d091a162ef459a8ceb09ba114c2af8301011a04240978def08ef164c8ef41fd8496073c0fe8bf717e22fd457c8453021a3fb20fec2fb011a08a43ca87690312043c0838b668137048404d8d5d190a2f9c6808cc91abe35640e786a881370b0409081fd0136508c1ed83d51616000c3038deb19de36242cf84770c861abc04287b719aa339467e81dd26451ede0e785a91ece07e47b046af95ae2b140e787288b3f092c1268ab483fb04846538ba31986331c6218be5198a32bc0e082fd08a620947f681fd2061026e090859f0c86026c5da8be315d62f0417d8b9c8137070418086af19fe) (ReplayFast.packedGroup 6 0x1c1e1bc83750b7e0ddc34185730b1e27c4374d0c507560182372c047000e0fd41ba8203077616fc2928d8d00ea0ba454a949704d219bc37b86d90d0605dc2bd84cd0c2608c411e86e50b9e51d2372c37506ee449488d8fb7214644b483186a98046515a292c37515490fd6023837504060eec4f14203808e13fc4f186a90406011c00384ff0a0613ec27a85a30b560de41ba8377044e01dc10285ed0bde1b3c3578525127235e40e7889b12ea25ac1fa8976840b0dd43138ae3040a225a357c37512e20a1c4a3422784ce089a354c20309fe13ec2d185ab008e018c1bc837506ee26a44d985ed0d9e26b4292864f86fa43144dd464b914224c402d89b706ea052c4d0812f15e63be2101c20300c6011c00383d709fe140c27d84f506f20dd434c82e705ba17b403b814b0c8626a44db89b3114226b44d0893106fa04bc6d58ef08c87001c03b85a90c7a0814453463d86f20dd450283bd1279081602d8938829f001c03b814f06f20dd400580af0ff60d143948225043e08141de88c710c224f46528896840b26a445088d110d23144327420380c6011c00383d709fe140c27d84f50b561a3c34982030cea081418c863c840b052c10185ab0b46081431ec6eb0dbd08161bc837706b21b5c29282048407002c2d585ef000e17b41bc837504061b7c18c80af04ea01dc0a787fb068a1ca4112821f11ae278c45389a5194a21ba1a2c00700ee239450288b3143a26cc4a3887d00b63282102c1b71952304c24d820506f20dd414285cf13110a1613e828520c90816102827d050a173c893420586f20dd44c48345096627b2101c3790b560ddc2d185bf28c5053e1bc837512e225744958dab0b51026e3118128812f1bec90e4047808e018e189864a808f026c049805d0b82001404b83d70d3a30740bb81230dea011c2bf80630d05011e049800507ae1a7402e8177183a049437a855d02461a7c3198103029e0eec02389b11386269c47f86fb037e14c42f689aa829f16f42f69254808f01740bb80930d3a1bd418c8c1d0a8e157434f83bb040615ec2ba841b0bda17043418633012609d42f786cf0c4619bc1598c01008e18f40a78955128a24ec102893e8c7b29bc5118a471416081637d85308407151c2ae863304ea17bc2e080090c2617b43678623070a0f643378683065a15cc49b814f14de288c523891b14161bec0df8530829f431485f81cf0f0a259204bc09b012609d42f780050b7a080c04b814f09f6140c27f889f113222548ff88a900ee0a1a0a7c09300ba053a04bc09300ba025c0a7c69d0dea05da04bc09304ea17bc2d184f509f613fc0a7863d0d1e025c49b414f829e001427f80770b7a13ec8ff8205140625bc4d88287839e189a102c14f000a13fc03b85bd09f647fc27a85c108c6024c102869929ba0aec143805b0e4d0a1e15d859d0a6e27f40868add133d08160a7800509fe01dc2de84fb23fe170427a84630cea1a3c0a583bd0ce24c8c4fe899f054a14da101c09b012609d42e080050b7a0a1c101814f0c86081427d84ff0d1e118c8ff80770c7a19c42d489b1134e1ca45798f3328863cf2338c0050b7a47fc02d8dab140518f600285bd23fe1704231892f128a24ec08682f10bda24fa102c5c1050e190c341814f0126017434f8c1d02ee081412e863d0ca108162e0846300ba05dc34181c3029e09d42f780050b7a19bc2f686cf06660e5c10286131b1a2b542ba842108364c4c2d788e90a1a19b4494892f128a217c4a4893f12760934230466d94da1672321c14f050e024c13a85ef00ba00142de800909ea19dc34f8c1d02ee15ec2bf85730a8e0dbc28d85ed072e08146c686230cde184c11e93130b5e23a42198a6d0b3a14360838109136110ce0a788451535080e04d828700ba10cc2818a950f6605dc26682028867026c143809304ea17bc002889f113222540e7843304ba09a4038850d0cee080c34f85a909fe1032286c00500e2225404985c1270e1f1c3478eff07861032219c09b113e024c13a889505960a1c32d85ef00ba1704219850d270e1a0c451868f02ee15ec2bf8b7f115d143645f865b0cee14342b488b48867026c1438433012601742e08ad1270e1a3c0bb4433850e024c1598129061a233213ac2670415080e2e082870d06196c2f7809300ba1a3c32481770aba143409382b30cde09a412e820310ce26d44d889c3113e260426e8bad064e23fc9db8d410ede26bc3f98575097a114c4dc42038cde097413382690482049c02e81770aba17bc004820312fe25544ce888d117e0bec0e782cb038a2eb40688927064a4edc05b876b1b7a1eba101c6fb0cde099c1348241024e01740bb855d0bde10cc13a8959132224b44c68865113a0bec26e82cb038a2eb40b988fb00920ca41ab926b0f921e0c25f85d7040510ce37d866f04d20d94120812700ba05dc2ae85ef064e190c5d681730092011c21982cb0cda47cc47b93b710c519b616586fb0ee621446b986e524822582219c26704d20d9412089290cda217c47a8771016e1c7c07280df08660204042893f27222312337c6db025119b6134826710be4edc47a464380ba05dc31ed3770291143604987b3056a194444f88bf11320c74199833504161bec17d889d1126225412181bf237e0b2c8f842878bde024c2e0949704524d6434e869923de0dcc2d184db29ba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12ac31484630b8e0a5c35286cf0bf611141ef86531bae0b8c138857702ee140c27f868f04ea01dc8ff94dd0de6188c094828b1b6a19bca4484b71e82432c8bb8d8122a519be823905720ea41b46c18ef68c9f15242ba90cc8b3f41ec83f840b1f491646334859f059911ee2b384290dfa30ea23cc6a50b8e1b3c2fd84450c52194c6eb82e308f616442a4847902ee15dc35c8597860e0a3223cc5c70d9e18a43298dd70c661a8426d850309ea165c18885c5148611e445a810911cd165e6eb86290b8e1b3c329847b05c60a322c8c2e30a3645fc1988307030e04a223dc6a50b8e1b3c2fd84450c52193c26d847b0a361bc40bb805d0b8911ee32784db1bae0a2c08186a50b8e1b3c2fd84450c52194c2a481770ae611ec52185c488f7111426d854902ee14842b985791b52165c2c886290c661a8427284e90cde1b1441f884110861fb438f876908f60dec20380810fee1a44a818e7916422c0c5ae8a8d01720934071469191ce1712337c2e31aa6297c8f291ee8c9f040c33781030d4a171c36785fb088a18a432986330d421a442a4817709ea193a348cdd70516171c36785fb0c52194c171851b22fe0cc404d466f8cde1bc428d466f8b8e1b3c31486330d4215cc327c5c508f3290c52f8973060614f423c45d980b6176479981f71e25190613f8641232d190e1f785c9153a13e41cb45b98b920fbc9948bcf0b7116562ca828104fe3d3a31ec675273117a631784668b734954382843d0711081e17082068b2741642e790528ab350c497d90928a7701ec074944a854318a42de800500ba47fc20386cf0b6210ec32982a10d39149606993e301a902461bc809088b7172c22d446183ea07fc80042059fb208147f042f185e23f7c837847121090bc61788fdb08ea41b21fac1ff09350d1642687f3097d0bc6239846f1fad0b7609381b6859b19a42c9426987ee03f2113c39901723f02102c4b11fb5080e57f85e883470ddc0658422829f03249c94097906a4412028c8db24fa2852023c22700c6011c003809707ae13fc28185ed0bde002c03b805104d204042d780ae80a3025c28184ff008e001c03b806307ae13ec0a785ed0bde002c055820525860d1410182cd03460142166c00700ee0de41ba84610a4a0fd4319893112821ca413e82f080a30b7434c863307ea24c44308897118e0b3402841a389fe13ec281800707ae002c05592c304060d14102807709ea136c2d5830d06f20dd42df868f0d261b7c6f086ad0d060cac09483f5048224c44a081a31255025e0a78097052911861fa893110c224d444b88c70586014602b80508347218423081a287eb0dd431383f515e63cca1fac05900b6215a102c007001602ac03a837502464b0c1a282030da21d8c1be8ae300b221da101c007024601d44d48967127a21cc2dc80551155025e367814f0d66080c378855d008e0dd41bc8765044e0eec2f6800700c617bc34b8a950d3e196c6c6812305ba08144d489b3135a27144d08de109ca10bc29d8096840b0de41ba863d0d5e0ef46f084e512822ca44ab8935085e025e1918096840705dc36a8047001617bc1ba85ed000e05dc2ac80af06f21d9403181250a96089c1dd8205040624f44a3894112561b44463810f011a3d4a102c37906ea0ddc4d489b30c9e26b2101c047000e0dd41bc876500c605dc2ac81250a960eec1bb85ed0bde080c4b889670e0e25dc465810f2032406c2879020840705dc2ac854b008e0de4003806306ee073c1ba85ed07761d943608125040642fc3b38a0c84070de41ba8377215e42b485a8fe71ada143c08788ea829f080c321814f0db205da0a7c04706ea17b41bc82030eca1b6c11385ef00c6053c8588963134a073c49c414f8c86080c1138047000e0dd41dd869100ea09a436782050d3a1bd433783790eca0fd42f685ef00c6053c19983350c2615d4374899713762534512897714922474538824505f60b2c217853b09ca30aa348c2030c8618cc02383750bda0de43b286db044e0fd403185250d220a6437287790e4e2b8a3bcc55d06ea1de42e78f2e8ef30dd40ff83af128e24c44a08e671cd609f429846e59e6642c48a3801500724c52348c04706ea17b41bc82030eca1b6c113814f21d6192e2eb9146840b190c02383750bda0de410187650db6089c1fa8063000e0ba416e8691040a3634091870d0dca053c325827d2039190e02383750bda0de410187650db6089c1dd8063000e2a5434f8d8d02460b74321814f136624c46d58f328ecb19242a8849e8db7080c11383f5008e018c2f78763040a1b6c34f420585d2081236dc2030db205dc36786db008e018c1fa82270bde1d8c1bc83770d3a1bd43b283850c2615d485f8767944a0df45244765844e011c1bc85bf06ee053c34190c1218e43442b9850f13e11d8e3688707039e26cc1be89ac8e0f25c41be896a8da3251c1be8940829f011c1fa82030da205dc0a78205292e1bd4383472786ea0ebc1d890aa840b001c1ba8d8d0409053e10186d102ee0fd4023814f0e4e0de41bb86e90ec314b44f847278b7e1bc435f85750c251b461fa8203008e152c4f886e90da2163c34b46e986f20dd41bb86e8829f0fd4023837504060eec03180070bda17bc302872702ee15442ac86d9024a2a5434f82c1029d1c9e00383750e0e525c6c6893903fe2bca386c37911dd) (ReplayFast.packedGroup 6 0x283c4bc8287137907ee51a89111482137c60c41898b821ae4341832b02661d0a0c0c41902ed048602c886280bf1c0437f8a7280a3189c02881ff03ea43aa028c2a11e65001e31486330d421b3c6eb85c70ca60b8c02f830f000e01442f8826302520c7415c83050662146c197836706a215d421f82970b8a0a34117929b00ba02040bb8aed0a0613d434794dd0416047c96f809d0242272449d8a07115204bc3ba412188f20ed442581fb128a048452189cf116206240c0447992aa277c2068aae876b1b9c74a8569122d07ee41d87d503f6200c515435180be01442e38dd7061e18a4367865305c6098c094830506620ae430941fd8b8a08bc49f8943128a24ec4aa808103f90c16367862929150ae619d832d0d710a865798ae2840b15e491341df84a618720bdc6bd0aee1ae209bc42b0c39026e0df81c5153d01e619582b680a31b3c2e385f91bae017c18786290ca60b8c31986a1026e1a74a4b949d29ee16c42d184db03be026c0bd820505420fdc9bf88050a3e01448f4830480a320140f7807908f60ae40e1805b08f20ed429884d90ace10a4028835115b513665f484d91ac50d460e1856700a22fe4670853f021202ec1a8453197e635a426cc7cb288220021dacad917de359c6b28d61086e1bf41da447980b60b442f2917d1e7a3ca4799881500021d4c0ac42b983de01e423c843705722bbc5b18b6516c22d6c38083b58ace30ea15cc437038a0ed45b68b6b05722d7a1dac059086e17948be8f45102a1eb42e983b488f7201426c8479169e2d5c5a88b55169a071423d451f84c203f4094807f067a0362150cdd70c52171c367865305c6017c18782050b6216ac150840706620d0226cc1c3100a147c26c833d056e031a26cc4d91a9a2b346a58d471a9e337461987010a8a14c226cc53f021213645698d511aaa352466f8c390dfa14c6192812d1811136638084d915822b2c553842b064a030456781c30ace04b491244d984a60b4402a8c0d0872136228fca9717ba2f5c5ed8bdf17b211ee21c82b98ace0ae2182c59d060a2acc63c8c7318ea31bc2a2851e860b11ec29884370dfa0c1461d88411022060c64a8567190d11ee55c8ab708f62aea2cecb8f17162a4c5c88b93172e159c21481c500a114c66478c971912327429f851f8ace309a23cca8d14fe2a24543847b151d05ee2e386cf026e375c3148653293a17e40bd86bd07a20a866eb86290b8e1b3c32982e308c611e20bdc1df0c52171c36786531bae0b8c09b869d09b653dca4e94970bf2001c02f830f066205ec1a0812904c2478403c828d0542040c15b94dd083e474428f840d09ca1ce43ad88a28a3f24cc42f894f112a0b1c41444e5881a27f20efc6290d9e017c35c81df06ba04ca0efc6291bae171c367865305c6017c2fc8137293a1a742d585a30d72146c3d583f708c6149a09bc6cf0b8e17e46eb805f061e18a4329868f09ca077c6eb86290b8e1b3c32982e300be17e4347853109ca0c3c09486ef0d72146c28f8573026d14c61f683f302ee1484376851a88c3167423087c489cb017c12b8d7085731374028422b833a12ac3ad8135114507ee29e86c480a31bf429e82b8800f375c02f830f0c52171c367865305c60ddc1ba837903f611e400384ab026e098c11585f900a21394407869c89cb16ac2d88406826f0b8c314812906ce0cc428d86830d3a16ac09b44798d7a1ae42bb85270b5650120fdcb430cdd001e02f8007065e04ca003c6290d9e375c2e3865300be001c0fd420f8ae21c8c37141fb85c64bc2028c5490a4e169420340078c521b3c6eb85c70ca6017c1bc8007061e18cc35082ed23ae0d74198822f0a360204028880507fa047c34b8683292d0146081837908f207ec0df84f51b0a051c08a8051041e294453e8a2d0df615c4298420fa4fa239410788de88f32454492890f1216083e272837d041d0ae63da883b0d8907ee48c8a2114c229145048a65037e15c437e853081370cec0fd405f8c521b3c352805f06ee0de415c84790b0a026c35e93dd0a4d026e15c86a500be0ddc1bc8479067a171c36785fb0c52194c6eb82e3013511e628d854923b10ae631485c70d9e194c35285fb088a017c1bc86971bae0b8c34c84790d5e1ae419b867505711abe19582b48d331b3c314814d0292140c34c86b90c460d9a34cc67526791a5e27a847d0a3619cc956447d8a9215cc0bb44798c52171c367865300be11e41bc84d509ea3614339851a88f311e423e466f89fe0eea23ec05f06f20ddc352847d0a92149a23ec5c70d9e17ec31486531bae0b8c34c44798b8e1b3c31486531bae0b8c2d186f10d061a72107c53d08fa48d43624205841e0a3202fc6a500be146c6eb86cf0c521ae4183847908a21a5a02fc4790d4a171c36785fb088a0f7c31486531bae0b8c138866f0a9215dc0bb850309fe13d434782970b8a1bcc31191ff056e082c09494dd00ee0c44145805f1292274c45a8a071486239c1b88775021225b202fc205096612d4a85914900be459a102c451040a1abc25892bd1de641dc82f906903fe4932357cefb209a422c83880171b0119be2e386cf0bf60b8c33744798b8e1b3c2fd86290ca6375c17184790d33146c337d17f0662026e183809a88f3171c31485c500ba11e425584630d4a1b3c6eb866f0d720c1c34bc2ed0c9e1a4619686128cdf)) (q (ReplayFast.packedGroup 6 0xb6c03c86b90d7e141c051899d0cbe26643678b808147435c02e82371f6a184c21084190812107c0bb912102c205941e7900901463c920f8c0a5031207c41098219829a052416d807913d5084e15d89d3040f417c15590d683e3174c052417985be4d4208ad0a7000a16f4011801b223e51147bf40a58312029405ed4af2251029605a8189014a02f408a820711161a8415d89df1bce212c41d832913a607c411589cf0b82118c0df805d0b86067c0bc910b21963f2c8ea82310466184c109841f0842267c90783072a06275c0ba88d282f31a84229826f13ae1e8c359875d13ba20040bc41158b82029423180b50312017400285bd0532053408a845f025604d415288b50002067c8778fb3072e47fc1ef84430a02472c0bb91030a4210742c340bd8b82029405a888b031216f435086bf017a0a64190814d03aa413482d8219046227ac4fd89e909ba379c42687f3097e011413991b30036008c7af91ad20e109ce82d805d0b86483c10ac1b120fd075609a89ea817b07540c480bd1a6a440a05ec6a1031202d42e080a503aa1afc05e82150362426c00a801f1e3e40144e385b30575085602e85c3241d075605a81890d42075400489c713f60aec19481270aaa086484d8023003e43bc2dc900483ab02d40c486a1017b222c4e389fb04de0aec1948de70f46049c2aa88510e2a26143b980bd0355029605281d5138e17040ea86b908d202d40c486a10576049c2aa814905b60adc18e8215043327ec4c28237041d0856360909b0c821b3c88a41d583120754103c3b50299075605280b503121a840f880a503120aec05a89d30456081c4cf84fd03aa426c13e827f200a4454247849d05c6442a0eac0b5033e062415d89d30456277c194888b037e1a848ea823104660752109c27304ee0e3a0eac2bb001209bca48879f0f16084c49982e502e2086403481d501a23eb2109c0090596074c1c78fad05f20bf417d80d112be23c403341f191160aec4ef8de710a21dcc194905b035602cc11b82131305029605a888b037e062414c8321029a0854531813520b63844826829b13f60c144bf821f0612088c05287af06ae270c3b5875303e208dc0d54309a09a087c70886a10c661b3c53d8303265a1b1a182d05b00120c24099835b06ba0cb4117899d03ba08dc4aa8fa5250e082210ac469111617043508de7109a1c74182905b209a085414d86b913d61b04320908d0c9227dc2708688860b04ac09a82a5116a426c10389b504fa09fc6939115091e1274a1782e3800243ba10ac88b1bce21443b9884d0e9e214c37d8321037e416c82681ab053602cc11b803d03e2084c4c080a504fa09dc69392b3093a087c8388abd0429084e1968d9f05d907c6183820705da0d6c196828d132222740818806816b06243508917124e02d448984790576240c191866916fa21343a782e308f607c4449875b09c60b1c364815920b6413408181f504fa23d447f82df0b2d07c60c48927016a244c23c82e308f6245c35082bb12060c8c5be88530cd21bec10388ff03e20a9418290f883e30aec48182c31c1e416c8268277256608cc10f81f111f623dc47a82e504250c1648b82bb120619a415284b321360c1413e827f1a4e123c1c5447b922e1a8415d890306462df442886690df615a473290670eb6224c27e9129096612b4182937f25ea075c89885070d6610943af8c17124511e60c48005001205340a482db00f2241a14bc5ef0c1902d64938917031217042348463016a0a5c35f891b08a60c1415d83b5a5ae01e2182c917029a240c3349137022b442c1529086816b249c48b81890b821a8435c8923060a024c03c814d12060c8c3348b7d1096213441d874f016a18cc31d935111fd02d603c89031246137423485c10b7a0e2c32c8307016a0a344608103022a1b244494305924611a448b85c10b7a194c49086350cbe0c141c588c302990e2e8a09115057642341528902860b052444982bb0eb6423214bc00500121acc4834189860a06248fd80930b821a0c02e85c307160ccc15a81490a060ed42ba8177082a483c14b8148876b1704341818907160ccc97686be87170c140c491fb1ae210fc0234351800a16f41c98a2f142e294c1a2c37d00a10c168fd81890126170434183050d7e0c34309838523890c162e08683060a0ccc309430583121acc8fd80930b821a0c32d86a1056a049c171888b06a227ea171c0050012241a14bc503012630720fdc0930d3d06268fd80930b821a0c32d805d0d421ae435b832b056a049c0a48503031236a41719337060a07ec1c582971426297c4918a3f09be0e641a28de68717230447381fb11c223646f384df068907ee2c481fa852f0b8c02e85c10d6e47ec34180930d720cac15a81490a0606246d4865b0d421514182829703f716342b4856d03f6281a14bd1fb0b821ae435b86830656024c15a81490a06062402e8da9060a15140e082e30df6049c32d86a1052e0d461948de710a21dcc0d580b31b850a5e48b8911052e2422182c0930b8216f422182ed060e1a7c337838b0cb10b8e02e85c10d6e47ec34180930d720cac15a81490a0606246d481270cb6298c4938a7b148215ac0df86fd05da04cc1b282f9060e0c2c4bf89c311e6151414b8a1708861d644aa82cb039e2ac4529838b0cdd0a5e26f8399085252d43924287929e) (ReplayFast.packedGroup 6 0x89c4e58521144d089e0e2856709c21694212805d0d42136429886ab0a4e11442a0866313b2089c4ee454189c24fac25e85410fe229d4410868a8a63275c53385218cc6147e2f181f5a222433c0fa8c76896b017c21286a1126625444a1894f10be13843318567038a12d4221893f044e254c26c86ab129513663d0853525c912d649d813d0732459a22fc41900120354226860e81e7106400480f285bb1694036833d05b903ce11d80f301a910ce87c85cf222101be15290a703ee44f2036c06d0b6201bc04984b50d3909ce0048259041235dc11f42278a821c049a286ca8177089c47d80bb10b5089e06080b910c907ce219889481f3024c13a40a5800a113403cc44900e901be03c86eb0a3e117c13981f300da16c40528079057608ac07c82e502e201bc03484d9026a27244358521087e089c4e645219392276c4ec820b0bc209648888fcf046e260a26cc9031242242413a891f0bc214c488840f985761364290804901f2240c49082c909c2161c47d81dd048a2a8c888891f0bce1124484458785920cec11f86050482247c2f18aa30a630a9489e40f9809204d44ed84e10a6203e44c1833b047e1824302825b139a276443585e3017231da07cc0490462161c17c80050de604a431280f90c1e10f403a4587848a0c9416986ff037e109438592b30e3e20b45f0868b10d611344ec453186d60d8c170920d0a61148615d84d90b6205c41b5836305c2483429081350a63260c4cf853112be073c84d82371f5914c62de822f07fa18842fc86ad138d148648188fb0e72077484d81ff2221147e03680790b7a002423d84190c0a034c22380ed1a0d1366499813511e912d63758078895b416c11b8fa488f70024068844101b111e6222860e88bf01e413981f30dd6117a139c27300f10e2e29e8541143507ce03c865b03e6053440c814883e7029403c81f325ea1ad432d866b07150f5e2de843b087e17e21c5c2bb138d07ce32d83d70149028e12d823e80db02942e080a3029a01b40f9838b0a060af433f82ab0baa0ed2207c5c1057a0f5e2ea82aa876b1704281867f057a0aac22f80050b7a13f48ff85c1057a175c8b09149000244a2155ca6b055643e4259910a87170e2c03c42ab896a12dc87941a9854e0aac0d441f380da01e402e850103e50a0e535828308bd0e2e02e81f286e74194153908c8663421c153906083e71bc40bb406d814a028c115814d00f201742e080050b7a01b404981f30dda05dc3478da109fe118c8ff8d8b06120bc41068305128907ce049822b029a170400285bd23de0dcc34e84fb14d647fc184820d060a07cc49d8a811ddd0c2600294c483e708341828933112a24ec4ff82a7143e0eb4838406d814a028c115814d0b8219fc0f9806d041a24cc47a8951112a138433182c920ce416c82683090e9620840ab8689020609f43198293125d0c262b587f10bae12fa036c5c1014619fc052822b029a01b482d85cd20b101b62e080a30cfe0294115814d081e01240f980a3014a08ac0a6807906620dc40d482a71206228c4ed89330ad6138c16a8b7100da4a841844371a5ea176c0eb4331814607cc19880a50456053403c85c1000a16f403b807304ca082c16f837120be418c258906125ea118c35581d708d2195441e90650bba3f521b8c009054e240c45189db1392267c13e827f101617844ec86050c06260c06c89cd01824a52198c0490b8219fc052822b029a01e42de904d2082412415389031146276c499856b09c60b545b886870e96412c3b5830904ca082c16f92bd0caa411c35592f48613240c004886b276e260c19d860904b2034c11f41f38b82028c33f80a50456053403c8005001207bc1828077061207cc826904120920a9c4ed85e313b2180c302898301b208dc7cd41f383de00140a6822b060a01dc02485c10cfe07dc0f9908b20c60a9c48188a313b6138c5b8875310561a34319827f133e0a4c1b885db066241da1b8c30503de170400285bd1b1a41dc30883318962420a184c0a3029a029403c805d061205dc535857725e90c262ed8a6a860b27f41988308845708ac3ad8892814701e418282db0292028a198c1f50e550c264fe903f03f24122182c079066e01742e080050b7a0ad415b81490dda19d40bb81610a020af427e8165031a47fc106865705c625444978945127616a43948639093636b41d8901e85c716f42e08657000a47fc17187290c4e280a171c4610b7a170432b800523fe0b8c4d383f50b510b8e2de85c10cae0dc4028827d136226fc23a84710bce45d2139c14d066e052416d826f8dd60ada10cc21903f207fc7d442199f5607d47d840a5814a27aa0c4c24504a626443028a58814b245c03c83310d6a295c0ba82ed0616239a051c6eb057501e60c480a500f2028c53182bb0cce274a051c0790312086203cc0a3014a062403c826f0cca0aec1198213012617044ef82a7055209cc4e193510c9a118c5354273a07e024c002827104fa349c1eb869c84df27ec33280a480f306242e0814d02920b6c03c86b90d9e06240a6814905b601e40528b81040f27ec32f89f683e307c413e827f204d07c685c8fe8816b0fe41c940a3814a174c0f880a5016a062405182068467197c33189de842729e433489da840f0aec82f82070456277c32f949713b5028e0f880a5031217042aa814d0292))) (q (q (ReplayFast.packedGroup 6 0x252449d815700ae1d2c42f87db0b1a0d4a029c093000a01dc1b5840d0b1a027461b8b6f02761bfc029805b0c4e073c44c40538b8216f450388a907a6282c2b381c3084e1362027c00500ee013c0ff862713c1013e44a893b00a60ebc1d8804f21ca466c8a442ff8126001403b82c10b3635fc17f889512a2252449d813d1296070c0ab86ff0c0614249198c0b12850bfe22682a10fb90146049800500ee0b044da89bf113e24bc4d389b90dfe070c0ab805b0bce01442af874f089a3cf49d98552840701b41ad8363264e162406382d7000a024c2cb806500ba05dc0c28505094a54349e981b8830b01b41ad8363264e16240dc806500ba17041b88203030a1afc2938b0b0c9e5072101c05d06c601b41ad93270b12031c16b800500ca05dc27c8123032e0dc4049859705b2136c0dc82c106d6080c355919d0b8a0efc1de804900e203a411784070a720bfc394849b1345171627c80050b7a0e5c2fb85c4877b001409182c106c60dac02e83bf009201c4074822f080e151429c82ff0e5207dc466892f1252231408682fb044a494a17fc9b11162238c2c382fd0e7e494a101c06d06b60d8c9938589018e0b64049805d05ae0014032817709f2048c0cb83710b2e170435086bd0a4e190c1df80490a8a080c1de82fe8407225449789450406254a2a2d32313d10ef60fb872913d10bfe00284f90246136c049861705fe0ef42a24617937e227c4e089b10f7e233a2eec8b1128a015443d45c5800a13e4091809306c60dac2de839707721cb42018101272216ac44f892f119e143423045ab8b0e11844a8894510be231431c80851eb116760028077112a24bc49d813d10be015c2cd45978b8216f43678654896f173c87c44b38ba23dda0f1c14b14ba274c52189b50c72078c397412f825e276c4cf89cf0c7204348138fdf096e40ea1b9c14b0b8219fc45a88bb113e22c445182ab0c72198c8b5917909660dca09dca5d142222ec09d805b1e69163606593128b1317042bc85850d7d151604982c111c6293c52685450c6e485a2c3c1e3133622c22a0cebd26023aea0c2c36306b639da032c62100c90226044818512d114c62de94ce80cb01942d2806d0c1a182c20c933284670cd470642138466084c52e42338466298c33089d28a3f147c53985e51421147e2f185e7141d01963758064889b3cec58e8f16886310ec14443e98bc639421e4c05524cd0a0e464895b020e22620c2c089030a2322044c089010a0a0a044c859011223721a2c0050b7a0e5c43a8871068a21ea1bdcf1b0697175c79a428390ea06160c2808d10c5089e43180571131073613287d6831317046c7406580da0cf400482270a3e01b41f4818901260194539834b06c60dac0e6897b045e020429741cd8312024c0328a73069601b419e822701ca28a41bd84430c3e28441f3917d02790396044852e80cb01b419e82270b6203941ef84310832113c03281cd25e901960c4834b00ca205439e80e5086202cc298845f08320f7c0e2809300be0a0c1b1836b0b6210942268541010249fc51d83c90ace13622a0c3df0b7a341a298c36306d6296493f8081011208bc4b9444d80ba138427784e714b222d4521927f094602040438089022e08bc4644431a74201b2072c06506960624036833d044e0d8c1b5837b01ca25a4513822f010214bc1f4c0b32741039640a873d101a1f6c212843b0886183c90680b301ca0f9c1a9894887cf00141f340e586c60dac12880e301ca020402c822f12c90dee40a873d069606241b1842500ba09341bd843b0886183c90680b301c603940408085009208340cc88c500b223621a9c94301de24ea032c34b00ca060c52c4065869601b419e85a5044e06241b1836b0b6213841a9806507d208bc1b08183144d0fa64bc89690c3e110c2f0896480cb09340c18425000a289c21d84430c1e28ec507920d073202cc032894f07cf0b94039820c86a70d2c0c4809300be0a0c1b1836b06a60f7c0c183c98b7a1cdc533437b8b7a0dea1a9c3df038a10942e085bd0a0e157c29a84670ffa1f641a9837b843a17f21a9c5350b62109402e818312f208bc04083e907ce0dec1e4849f1476292c21e837d141d0d2e0c4809300be01b419e85a5044e0d8c1b585b1084a16f443f8887111213842268863045e0d842fc88750d56220c2af85350696205421888130c2e0d4c43285e1241a18244ca80b309b10d2e049888909c2017c212872116f60d2c42a82db05ca14c442f444d910e10942de821d049e17f430d843b08862034307887910e21f6c90680b301dd089e22682268a3f10fc16ec60501aa4e82141c6cf05b904be0978282896b178c8dc42dd8312024c2d2806d067a17042de865505ae0b840634227888207d4064860e831301b40c493a083f3179c88841f58882028c30741898b621a7416e806d067a0adc212819d01661064079820b02520be422f82310c0a03240fa89d314ba252452c887f059206242f1851f038a07e20fac05f096a089c4ed8a7311124bf40fa41f9a37231dc15183c483eb28f400481f50bca284422183d9145207e488183c90e2507e60e28253058a07dc0fc90a70d62148614f93e0844f10942988227139a148451d453185a621ac44386630bc6094c7569111249244f2113c425044e110c29889c90a42283a298c25107320192113c00907b2) (ReplayFast.packedGroup 6 0x61c1068928830f084c4318965086e13b41638227009e01740028251030e0a4c0818d7d24d2056c27880890ea205dc408844522fa25e2109c04f00ba16f436780070d4a17ec278881c830f0014039811d05061182028c08500be001403985c1030a08bc3d5811d06c61b5c10486b9030e01442068844830f013c5bb8596810b017c06388a3115221540428899030a227c16181870f5622920c3c24104be095c13188950f8e355c45c4185809e15fc02e8009061e4c9c117835d1b0e095c0c382630372001c8bf853101aa12546d440859152215421b888f000a01cc1b98085041a225420682c51ade0612101cf51044a3f920ffc2a5054e514a0c2c301049a02140738ebd0a423afa0c1c9db0bce27220b3c00500e60834499893b112a217c09e894f00ae187c78d8f29102a0a943a98d30826f001403985bd041a013c2fc85310bfa1b5c1178d87023a1674230812f00de051202fc13700be013c2bf805d09e605dc22480090396110c2e085bd03064c9c35f81672741060e2bf805d09e605dc2218449039616f400483590372059e68380d482a701740029338826f013c02e857f09e605dc22184490b7a1cdc0a9410f88ba481a02fc137009e043c0a0800900ba072c2bf84f302ee110c1ec84490b8200142de80a901560c542fc805f0b5e4c9c7498e8b0d7d017e027857f00ba13cc0bb8443089216f42fc808102ce017c087814106e610940e5833d0d5606e4059818303fe14bc53988b91476061451341ff86e6222442a887910ea0616277856109b1060e441852f14cd05ae1a4860e82cf024c02784f327fa054e027857f00ba13cc0bb84490396182a09bc04f00ba15fc2798177088611242de813700c617e209bc04f021e0504093857f00ba13cc0bb8443089210940e580c7000a16f400485f90a6217f418982931b0e478c95a8103045e0d6c16082f3010202a40dc811b016647140b3813702a61d4438f80e1111221ac42f88870bc61c3a09bc1370bb9059e45d8895117221542f19342826f13a40ab8751102204dc42f8183129d04de02a8889110e21e412985e3026d04be2c38203119d043e027857f00ba072c004852526d6013a063d34d009d01be00285bd016a4b9a036c5bd0b8213c4260865700cb0b8c09d892e809f017400285bd00da0194027818502ee084c037850309fe13ec08791ff066a0adc34783b080df019402e818502ee013c0368b752992031c097810f02c205ac5fe806e821f084c0c2806d00ba1704041814b021d04be109806500ba06140bb806d0b82140497c8083021f2ff4a2f8395083e518a063c06d009e2dd4a64821300ca01740c2817702ce0a4c087850109f24be40638bfd28be0d6435d812e82cf01b40278b752992084c032805d030a05dc2e085bd02ce07fc3699327051a195c27e80830296107c5fe946283ff17042de86530caa13f41468359018d059e2e085bd072a052c0ff84fd0b5e194a087c06d009e2dd4a64821300ca01740c28177021e0e540ff81970b5e0c2c0b3439597fa4aa40db4167821e01b40278b752992084c032805d030a05dc2e086b90d7a2ff49d0852703fe2c2c1fb8194821f084c0c2806d00ba170408781670d721af49d0841f0a4d059e087806d009e2dd4a64806500ba06140bb80050b7a00241979215026606e4063841f0196029c1ca8600821f01b42d78167052601b40278b752992084c032805d030a05dc1e98505021e059410683f585c624da1e9c21300ca01740c2817700da170400285bd09fa12940a5839317fa193c35f421380ca01740c28177009e01b42e080050012118c15e8481107a11a427d8b752992052c0638bfd28be0d6419c860d04261ae435d86130bde17b436080af2a0202247b58f7f0c823e3a0f8c1f1224e4a3484f4307800a0bb4185830702390efe3aa8536876b0cf42818675018d0ec66c583090526083409d89a7136224bc44f93230e5211842ec81f708e211d48ba413b841a0a4c00285bd23fe16a402981f10762280c09d894487631ca46d5849b075e24ea037c2130a0608341da8a5d13a6281c4a487750bce01bc888410f80ca01740c2817709fa140c0c6804f00da53241d885bd0b82195c52e89d311ce290c4da810f077b18e439743b1881e0ed21b9c1c5038621521b8c60501a9078e004826104ae0352097c5c10cfe0dcc09781e286a7002411d931a85ff14cc60342038b0e143444f41ff8b8200142de814b25f2140c27e816502c247fc106818d0cae0b8c4a4892f1276250c46289450732043c0f88476830b01b42e085790b0a162435b8167865e4bb2027c04f06c60d6c032806d00ba4c9c2c4817702ce06da027c09306c60dac1ad806500da017400293270b1205dc06382d705b2165c0c280770a0a013c3f78389020206760288189881a217c3668894809f024c036835b06c64c9c2c480c705b20614002807705ae165c032805d02ee013c41e819700a2014c0c48895125e24ec46281f1020e0ebc24d817e8313118409d88a9134e041c46c413b80b6189c1fa889e80a316a44d1404f8126019402e806d06c64c9c2c48177030a14141ad80c705b2001403b82d70b2e06dc0c48127037202cc26d819d0b821294081811d2a1a080c29386bf0d7a014402780530b3614dc586893a80a72a041e2893a809f0d8c99382c106d60bfc0278053112a)) (q (ReplayFast.packedGroup 6 0xd8c033408780a2170400480870bde098c26987ab18060d8c18786b90c0a03ac6f5860301b103ae2e086b90d7a05ec00480eb0c060f62075c05100120344027805d000a3a2c00381250c4205dc10584f709e64a9c0ce40958176244443c80b71315021e29885bd0bf20c5c117825f06ba01446838009076203440998095126e021c063c90510da02dc4c240878b7a17e418b805d03320d7409983b1018e3d1c46a886d010e2792063cd8704323b243c68ed0812b013c02e800500ea072c307406584323b3a028c04f012a0194028814f2a3102560328095040a0144027857f00ba17040028009088205dc063936b029e06e49d0845709860d6435c81970c9e0a5c05740c782ee13dc07e80fb04ca0bca04ac065009e15fc2e081b927420cbc35f4065812a0194356804f044e13dc2798101179a083449b804f044e13dc2798101179a031c02880cb012a03ac03286ad0d5604e42bf833d0ffe13d427882e322fe0a4a09cc081067a13cc27b84f509e2136c0028103023e062c04f812917fa08341608127098a04e4466815702a61d345088a4d02ce28a20a9c1570e9a1f544f0805b0bce054c38789ca82a7200c02d85e70e1e273a09cc9511276250c44a893f12962ca421785610e750196080804f0afe089c04a833d0ffe13dc2788051019601742e080050012019408f824d013e53a435e4065809e089c27885c109ea16f432984f709e604045e6857f012a0cf43ff8293041a0192080c04f0afe089c27b85b100a201740028101092e019c13086dd05e50406027822709e2170427a85bd0202194c2bf809509e600142d883cd09ee0144065805d001205541b18d8b0526054c18d86b507ba04e43004155809e089c27885c109ea16f408086530afe025419e87ff09e600142d883cd09ee136c06386a107a6047c04282dd02aa22644af897d12de25ec464895b058e18dc99182a723790556027822709e213cc2bf80050b7a16c41e68095067a1ffc27a810109ee0f4c26d80510196017400485fb0c021fec09c804907ba1ad45fe86eb024e02140978005023e17042de8653119a05543a687a713ee0dc47ab8f590d0e3d6a1b8c371044a26c44048a4e87a701740cc42dd8b8216f43298005023e021409782dc87630c5c033410182020144065804f044e13cc27b80c90c1e0c243fd410180a2013c11384f30afe00142de85b1079a01740658009012a1aac1ee86ad067a1ffc27b84f509e2031c2e0836b06c6040403382f305be048c32b81530a8a04bc16e8bfd13de13144e382a7205e144481a409580a2032c04a4371844a1ca216ec20308ee25ba113c0510192013c2bf805d08be05da028c04f0afe017402884f702ee0504004936b083214920b3c7d51005017e33984d680a3013c2bf805d0b820144113831102ce017c04984f500c605dc39986b9067a4e84079812882cf0c4402e811b032d017e11380510622017c1ad8007051d017e02f822700a20c44063804f0afe01742e082dd0cfa1ccc0cc81b90d720204059830b02cd0b7602f822700a20c44063804f0afe017416e87ff02ee06640db81b901024d54059845f0c0a059a16ec04f0afe0b7402f8051044e0c44063804f00ba0dc40cc43959e923d2c1538f4c86e315fc0048081036e06e426280b302ce180c1b8430b800a00242f785ed0155059e002807302ce103428f870f16d10b7637584ce850710c4227422780a2089c18c805f009e15fc02e85c1000a16f42d7824d2a0e3a4c0a28283067a1afc36780b48507013c2bf822700a20c64a8385af1d260514278805f03720d843108419089d089e028805f009e17042de808f09e2089c32a8093049a4ff435c424d80ba0cbc1839214844f013c2bf805d09e205dc2e080050b7a089c05a86b70d7a0cf418340b589e202d2113c04f09e201742e080050b7a065490a84a90d7a37941c9408f800a01cc02e85c10b7a048c32c8197242a0d941b182090339014602f8005009e15fc2e085bd0012014405480a7011e0474113824d0cb217c40978005023a07ea126c04f00ba17042de84f102ee0fec97393d10caa117404993fd0d6d089e004800500a2029c2fb80a8811f00240028051014e02a42fb808e810b170400285bd0109023e027857f00ba170400285bd0e661af41fe817706d213d4042c11f0ca60a4a028c05f009e15fc02e85c1000a16f40428733011e0a4c6be84f102ee014435e80b588ba3a2c24f83eb07250146027857f00ba0014042808f052635f4278817700be01cc02880c700c618840b3840d0a3e15041128f0a810b017c0278005023a021405a812f000e07ee0c281e381264e1205ac005023a017c027857f00ba16f42788177011e02d4254408f809e15fc028821d04250216002811d00be013c2bf805d0b8216f4004808509e205dc21f844507b20e4c0478e8b0952078c32a86d3264e0b7435f41e3809e00242bf805d09e205dc222843f07b23a2c2e086490d7a1adc1b893aa810b001c027857f00ba02140c3c62102ed02160278051010a017c0978005023a01cc27a866d000a01cc1068005023a01cc2d5892e830b00140398137841a11842ce405180be0014039804f0afe061c0c28051023a0d7412f82630372078c09b84f109ea1ffc00382e30b3904de02e8177087604dc29881fa830f021402f80c7009e15fc4af800500e6) (q (ReplayFast.packedGroup 6 0x142de84f10952128c1c9845d0442377c26b857d0b41043e07d804f00ba170400285bd0de6059c08784f10952128c1c9845d0bda1ada0b3c00500ee170430581e301c618346cc867d03f606242ce83bf0e1e267a087c6f306b603ec2e093870de60d6c1ac8051009e017435092e3032e059a07dc051009e01742e080050d42208c07d835906b61bcc199832b0d721834309809d0d7e10fc0878369253e4f6c0b340fb809e001407d817b182205ac091417b800a01dc970939482d7013c27880fb00c6014402e80050012498408e816b093e11740bd82b7057613240bb817f0c42183c0e0920d088e034a0e0c0630511060685b85d7212d05fe220843b087e0a0a0bdc80f0b1e0c64176416b809e170400285bd0c220e4c0b5867901d617b41fc8da50c1505ae02784cf255a15ec2b985a081f7013c411805d000a16f494f807702d613c425484a3072611741108ddf057613240bb8447088a0fec07d416b800a013c94f8077104605ac4978951112a251408686392006175c813416b809e4a7c02e8461025e16bc0cb80eb06c609ba0b3c0050b7a47fc03b812f08c205fc497893b11ea255464f8945118a169c24d83b3067e06fc2b88e950a7e497a0a2c2ed0139043e0bb814509ee362a05ac10f016a0da20aac571035504f602785c11b0e0b5c6ca8367051e19e418986b881ff051c47f899f1362227c09582f081fb0a4c4d589cb077a28a2036c4f7028e01b2076c5d70a8901b627884f7000a047c149812f09ea0174179806d08c2054c49940a189e6112c0bb409d809e17042b994868113002406c8005015e37ac04a80890729021e27a84f70cfa23b2032c2a520f1018e027805d00ca018c0e584f3089605dc2be80fd0271019e48189cd0182260a031c06700ca0274050804f00ba00142de8393010e03dc03180ed061201dc16f80ff023a165c9ab40ff80a203b4002808700ee0c2416c814700ca0b7c1608067013a02842de839301ee018c024821d009e01742e0811f025e03fc0bb84db027a487c0a9cd27202617547fb413d810223c44e588a3133e150c17e925281ff17042be85470cfa23ba076c06700ca021c07b80e9009e017427b81770af604e40a985ef0c1d018e027805d000a024c27a9359061205dc26684c702724a243b28063024902ee0bb80b78af62bf2043c20d00ce01940438d9902a603b400280a10b7a0e4c04e804f00ba02dc462893b127e02ec9af857d02ee13c427a84f7023e2514071889502120df480e40bb80ce019404e8087016e23140e08d9902a603b40508261009e170c2e085bd0bde181411686b706d207f205bc0651b32054c11e806701da0274027805d0b82001405b85ef0c0a04e41a086b702ee024c1b484f7023e02140978460816f019c03280ed013a0284027805d000a4d7c2be817709e213dc08f8461025e14c4149408780ca021c0338065013a0284028804f00ba0014004847b01b215ec0bb84f109ea13dc08f820d016e11840978085052617bc29840b7800a047c2de8393118a251444a893b127e04241be901d1dba0ebc80b408784c20f0407f84410c1d0196028800900ca08c4068804f010e13cc00284f700e613d41068189017604f407180b70c26025437585cd1da504f611b8ece8177013c04384f709e60014039820d031213d4028800900ca08c40688f1b1d8e025407180b7809e021c2de84f5000a13dc278806700ba170400485ef0c06194c2f886b901524cdc90a835b1b150196027808709e6001427b807309ea014400480bb041a01940c480b71e35038e28f813c8177013c04384f3000a13dc03984f500a200241068065017602de05b80e30a3e181c06981528177013c04384f709e60014039820d03120d2a032c04f010e13cc27a800509ee01cc1068051001210240698153125a02ec071806482a717041a482b90de603f62f7860a81c7261c4cc85e7125902de4a1892d0c0e04f2043c0870bde0144027805d001202dc12f820b06b60f9c0e580fc816f02dc04383170bde019c028804f00ba1704002800901c6039c1a4860f0c1a35c40e586ab038e01d421d92ad015211940cb8229022e147c0c48101a5fa3d12073c0d308420602071c0b7010e17bc033808100a2013c02e85c1000a1a8418e835b0de6183430586cf0bee0cb419981cb0af61a7c35f867d00ea147c0bb84cf084a11741a2835104a2038c427871f1022039c0ef8059141d038e74a86e31242198448140b7810e17bc033808110be253c05b852f01660d241968936816f253c21c825500a223d4350892d016e038c39a8847020204de356893682033a544aa408780ba04e40bb86210272021c03340fd81a605aa075c5c1266e1ae2043c5bd06c217e2033c05100ba170400480870be217dc09c806701d605dc1eb80d30c1e0ae41a440eb80ce021c2fb80fd0be2013c27884f509ee001c07580851b0e300a075c005009e13dc03984f509e2048c080406784c2019c09b8c03061e03aa07ec04f09e603f20a7c3cd080d04e602785c10ae62b1a09bc0870bee01742e08261088e1eac0bd81768203165c07d40fd809e01742e08443053a2b1c0bb40fb841a16740c485370a3e21242d485411e863c2c78d82d1134e26fc6cb84ed03fd03ae04385f1009e00142d884f109ea13dc2798007024a04bc0758497026d03ae002830900e6) (ReplayFast.packedGroup 6 0x13c02e820d09e2019c133820b05be05a40cb408f80ce01b4028804f00ba00142be86f30dd6023c1b5836305ca0b7c037817709e2048c0cb408f809e1bac036857d00ce018c04784f709e60c24106408f80ba0014004817704161894106836504b2099430781cb08760c2405584d702ba066a033c06d009e019c04e80fd01d61bcc04784f509e6043a075c04f00a201b4033809d01fa02d407884f309ea03ac08c811b86b6082a08cc06d009e014403380b501e213cc07e809d09ea043e07591f7041503c602e800902ee0404078815e8203106455080e681fb0274033806d00a2013c02e800909ee0b94047938901ce1dec30680f1865a1d5a05ac04f0af603c204ec06d00ce05e40278005011a047404e808f80da018c028804f00ba15f437986eb011e05da04ec009000a018c03682e5039a029c02e804f011a02742de80b501fa1acc22e83690ef6127c22a91c5071a0e4a07ec5c10d6e0c348eb9386816b013c03682e5013a170405a86b7061a0bb41ae820a816b2e7c0ae820c813b001408f812505c24d42046c4f11af5019e027800500ce03ec27b808d09e2047a046c04f00ce03ec27984f709ea170435f86b9013a01b4031805d000a16f405a80eb01fa040404685268203014402785c100120d7c04340fd85b2082a07dc09d00ba078c0bb408d800a16f402e80090b6213d426084c301f602340a785ed26be029a046c9e9000a002405782bb052603f4046895f12f60ef44ad408d85760a4c1018d27133e234c046859481f716c421186130c16483413a406780da013c04e805d00a2018c37986eb011e05dc2de806709ee13c4a6581470b82135423286ab0bf5019e027809d00ba0144031806d0de61bac047817709e2532c27b8147000a047c00486030c0a036407d815300cd03ee7cc85d51f2103ae149826504ce0612047c5bd00de189412c808983be183a037c5b12996082c172814709ad01b60318051009e01742e080050d4201bc149813d011e01b4147935105f20c4418986bd0d721bac5bc80eb09ee04640bb80fb122623d449089031246139c29e8635058a022490b85e3123d03ee21289c7011224dc19081bf01e60b144fb80fb167e12d44bc40fb837e092c385881113e6178c30e40898c061814222808881e71bf437f8a7681d7051c5cf8d8a80db01bc0478293020604f46c38051009e0174002800906b60b0404982e102d6051c179806d01e603ac07d89330306228c554810081f706fc031832101f624ec4948951112a13ac37f812b02ae1d4c0878357060604dc4a9410f849e090c4a78605125903ee182873902560f1445d88a905520a940fc40eb85c2051c47a80eb120503ce0e584f3014205dc069844928d903ae170889312120c1402d873880db0014037808f00ba013c17082f300a204f40a3809302d60b0414981030d4201b42c580eb11ea24844938903112619842b683230dc6244442681cb0e9e2eac48440eb85c215c44aa89df117e04ac3ba406d800a01bc047805d009e0b841798051027a0d6c6c380f3016608fc30686130782072c21f817709e201b4075830b267103ce350806f027a0a4c08182c101260b8407d80f3000a023c02e804f05e601440a3836306b60bb40f1817709b613cc087895513be22fc0958304821f0ca474a81ab109a1d3c452812b1552056a07dc06f009e0b84028813d028e024c0b582c10526018c2e086a111ee23d449389031126092c19181c3071e0c0c1808923120a2304359811b08ca1352079c76f0ee61d3c4288e9514f2277c45f812b09de055a047c293009e15ec2be809d0272184c91d832d060d01be027805d00de072c047857d013a03c609c809b8c260cb4176408f809e01bc279805d00c616f40bb8443089217f2037c06f0c46023c037836b06ca03ec027805d016e05dc028804f00ba00142d184f109ee01b46c58196811f01bc1b5835d01f6018c028804f0b8216f421285a50b6203c431280f303821a7c07181f5028e05ac0b984cf0c22023c04d810f133e269c43380590e1d043e17d859b0242259204dc92f05f624a2047c287021e24cc497893b11ea254442f809b05860c84618406f81f6018c027805d0b8216f404784f700de0d6417c8363027205dc2128a9502d6133c07881730c22059c0c08937021f038c0874181811e01bc02784f700ba04e40c34167809e023c27b806f027201740bb8063061a07ea087c10f058a0b4c4ed410f850e2cfc08791b90302059c3878053053e0a8c888416792be073c4cf410f9af23892078c00500ea029407881f480df013c04784f700ba01bc09486f302ce05dc2bd810e82cf1bcc0f1415f8c1a051621f861280df03ec0478145009e13dc028805d0d420d6c049816302be05ac0b38177099e01bc03185c108ca078c35581fb8c4216f42fd41e380c616f4310860b03bf10ec2fe4167824e01742bd857d0992184c25182e3047e24cc47a895112aa02cc1918661041d051602784f702ce0d6c049816b028a135a0b5c5c1243d059e02781c1025215ec2be810f8d220272047c0fb00a2013c002814702d6023c6c584f1038215ec2be809d02721a54309408f821e03ec0b58129009e014409c8147038201b418c85bd000a01dc0b38063011e4a4430041c1809e17049ef84d6827304e4186809c82f70c64075416b81260baa0b3c04f00ba))))) (q (q (q (ReplayFast.packedGroup 6 0x11b448391b3065202fc0209224860f0f7c23484fb27521c0c891911707d6055a181c2f7017a013c14a898502d601742e080090aee182429483d908c613ec12640bd809e0a544f5898505ee05ac02e85c1001227dc05e85770c12181429483d913ce27cc23180b513c20e642f09124817b013c14a89eb0b8219ec10380bc85ff0fbc1dd42fd888a182a102c009087a081217bc2f702d606c4175804f052a27bc28985d721b50bde0b581b105d6013c14a91230a2627ba0d8c5c100120e0c233416b82d60a1417e81b0850b013c02e85750a5506c6890828502d601742e0804f036212442bd852b05f905ae0b581b1809e14b417f416b82d606c417e9120850b175c86c41b182d6013c14a89ef0bae0bac28a90d882d71144027805d0a0e14ac2bb85790ae6151c0b5947b21b105ae027829513d611a42ae85a5050a05ac02782950b82001400481b10cb619ec0498c230cde279c17b86fd120e27840df839909be427c25c80230fe64ecc98e42f7809e0a544fc41b1809e0a540d889e70742175486b41b183624382142c16b05d6013c14a805d2232279c30c852b0ae616942d189eb222e0e641dd89e08407017400285bd23fe0e5c2798bb082e70a4c00280091346241c4f588fd025a3f54142904082d7523c0b982fd009e0a542e085bd13de05ac30882f720160a4c181417382e6523c027829500ba17042de852d0a5615e42b9861129e60a4c180820320160c0e243912e86030a4c027829503e2268a101c04f052a0a4c00489e713d6268c20583a30c7e080c06c4173809e17042de81730a5a1844a47801f29263fda0b9c5c10b7a05cc308804f05fd05ce17e817321410bfe14a816b13dd0bf6175804f052a186217dc5c1057a130c177c08302910bae02790e30ba244fa171c67b26ba1a0a170cf191e7a07dc78442dd889205da169c62f1b361474232417f87aa10540bf40ad887e11240564183882e060a026c4c9035e0132168c02d00fa0722165c3d907b610540ab42c382ee13d427d882e8547111c7cb429788860eea144c3b702ed0a1e1f983ed08fa0dba141c5730af60f52137c3f9076e00a494e42638916001a130cac9011d097e00a881684b74e840a3424f8df208fc30941578a3a055a126c3f307da05da125cf191dee336c793422f9d9208dc788422d9dda000478c4229a4f61e22113c0e91705022e03f83ef0c864da41cb92050116128a111c39f0e3246d20acc2d502b1088634d8b8109ea052a100c2590415056e277871d0e9e0374100815a842701fc585919d083e152406c81af0a5108168c984f902ed07e610281f8841f04fc06842058b9a12ca0ecc1d91ef6173c7bc41d9841e0764011820483b307642e485cf1f01083e10781d90b8e173c7c3420f841e0764102821303ee3dc2109ce6d0409083e2e781d8840b07642e78f64840708c48d941fd854e41e20fdc5d1037507e67b985d51f1907660ec81bb232e3d9a0eccf670b923e0c01181bb04fe1e748ca877703b21c440f38f7283eb013c8f241e39ba61bac8e284c11b9e4afa0efc39b079507060128db683770e1c2eb910e834b00b41fd8390834715fc614419b89ee11f20b8c4df1bd101a6172806902e1064e16f86a6831f13cc2684185a3460f6c1f98176830710740bb41818ca2069a0bfc41b02ed059e9bb81b4806b059c020803482cf059c7ce80371d89059e01e803b02cd05ee020803d1f4505e627b8bcc82e7007c805416b82d644e428a912a82d71444289913282cf00cc7764035807600d4763415f8ba243920abc51702ed05562c1808282a715ec211414f84ae096c9d7413d864e1e6a09cc4dd05fd042e163810a826f1254a724125887a05fa090c5690b2104761658d72823316140c7410f86ee30ba082c4ff032503f6194815481f7160c0d140f3866a06ea078c33517fd03ae27d8c1a8177008c17740b589f22fea04ec6292941026e00c8740811f1a0c33e93b11bc615fc27a8176811315d4a84406f86720ccc0a3405b8092015c02d8d99041a217a031c2232565014616b82b6809f014402780630b46084a036c1050435013e02880630d4a01b4028804f00ba111423e81770afa146a036c04f00ba02ec02880630b4a084a033c09326b10146031804f00ba16f40368067011e01442be806f02ee099c0444051811e019c0368051009e03ec309857b01e1023e033806d00a2096403780fb016a03c2037c06700da0144027805d0afa1bcc375806f02ed019e0338103052601b4027805d000a13c427b84f3025e023c379809d00e6099404d823f01d2065204dc06300ce040c149804f09e213dc0758051013e0274024812f00ba026c17c819681d7256c44c810d12dd027e0df81c311250276106806c8137023c375806d0de6532c02784f709ea019c081829300a2026c47f899f137e227c4c0832102561bfc12181a48137014402784f7011e1bac03686f32996051c0338103052613c409784f309ea136c02e8005001216a403984d506be06542d7853b013e03cc3a3809b114622f445887b11139026e0868913139e280c518898d149e0c84095842901820e2c602408f80ce040c149804f09e213dc097805d01d6065a033c067011e03ac0368051009e027407d80f10af6026a075c35902f5027602784f309ee023c0368005041a0274305830900e62a44306409d80da) (ReplayFast.packedGroup 6 0x160c483857513de15ec05d814d053241e47e28511229501ae027805d0012169429491a280c717049c040118022002403583d907ba018c1f680a480c701ac00483dd00c6028a052c04f00ba170429482bd02ed018e004806b07ba0f6400880a50c16018c222819a814b013c02e85c10aee14a415e824c80c7013c14a89eb0012001403583dd1b5e241c0df8d9f1b62258402985c113f6042437d8329138e1a0c0a681350cd20b3482d904d10a6087c14d806280d7013c14a89e700ba17040028009021a241c035852b022a15dc4f589fb014a04244e38683029a04d4334859e814b01ac02e804f0a56028e2bb861280d700240278295000a043448389e7002201740b984f700d615f40bb80a3130a030402e84f702ee00142de860f0ef611142248937014a08641c989e105423b3a051c57d0012001448389e7009e48343028d1b067627cc33980a304e627dc0e4886c80d700440b984f7009e0a544f789e70012001408689070ade17044fd861306524834084860b138e03ac428877300d602f40b78465022e05d446a40eb809e0a544f780530b821b9c8df86a30cb60a9c33089f9220a27dc075846480d7049c9068d9f009e0a5402e80fd017205d443688d500d60f040e692e1032d05ce08685c108ce02f40a681730212184a0b9c173009e0a544f389eb0b82119c4f7806107322784008810d017a053416d8009000a241c33a89f70352367c0358385055e21b44f981c9926e02e410c85e318ed06a60b98011009e0a544f389eb0b82119c4f7806107322784280805d0c1e1bd416e4173802204342e08467106e02f2086c04f052a279c00880530b8205ec086803502e64dac0d989eb066a271c13082a50352167a0b9c04f052a05ec4f78011021a4e844fd85c1028204fc4f58683138e19a40b9917322f505ce30c851322dd04362e0810d0282119a008c01102d605cc309417b809e01742bc852a82e701bc42e416b809e4e840a4934b028d04266cf920d070a182a008c011009e0a5402e800500120424228810d11fa241c0b589ef0a5604542bb89eb13f604b427186130302048609089c682d7013c14a89e700120434002890702d6261406085c10a0e119c0b9817b138e04ac30c8fa282f7013c2e085b708cd05ce4f389850182013c7d3812b0b6e271a0b5c5070012013c14a810d000a241c02e85c10b7a08c46cf8181138e04ac25d816b11aa413c82e8fa7032e00f430891b3004641ca0b5c10d009e0a5402e85c10b7a12ec30c88d520aa05ec822819723661844011906a822b013c02e8dba821b1704949936b08cd042600880bd27424aa40d940bd806a013c2968053052a001400489ef120e02ec28a851320fa01947e140bb817614447e6819f211102ee7e2819f210100d6027852d052a2a2a008c011017a013c00483dd00ba14a42d185a505fe0f62008c00907b2001401a807307ba017402780bd0a521694008826504d102563ad82a504562cea01ac011009e002405e83dd00ba14a42bb82110c2500460278009017a0f7402e85290aee0f64002807700220a8c30940118312001403b804f001202f48f383dd00ba14a42bc81490aee168c2838053039204249a08db9045a025400880bb1b3e483406a860b2a1a0e1413881f319b61392008c03500ba001408184a100224ce42c387e5049504260298f2f1e263bc45808f30817b00241ee83d90a3a02f412640d588c23b8c76f8ddb1db902f600483d900ba001405e848307ee35f205ec00907ba147417d85db00120f74029804f052a00144f088fd13ce02f4149830113460e644f5845d098227a415d810d1a4e271a05ec5b100a6013c14a85c10b7a120423182d313d213d415d8653138e16bc693810911a9014e027829500ba1704004816b05ee02f4118805301aa04541ec860f0c2611142bb93a102ee14a415e883d05f6118c2408172822b035402982f702d6013c14a805d0b8200242ba80890a520b2c23182bd107a120417d808302e503560b5841f00a6170417b805d009e02f411881150a52118c0b5829500120f6406a80b5088e27844f389eb02ee0e6441e8481060104560048dd480a702f411882f702d6013c02e80090ae614a402983d1022a036408c8612822b05ac17b805307a202f402e804f0ae614a408a845d046217042de860f0c2611140cd82d30df20d641ad821b051e17b4329421b817a0bdc002822e80a7170417b805d009e15cc294845d0b7a001402580bd02d600241ec81cb043605dc15e8b0b00a60834184836305be08be09193db050d014e02e800505e6014c1174287825e3fdc11b8f928437002420a83d8822b002427a82cb00ba15cc27a817704620f4423c40bd82d6002405e821b07b2045427a8286822b013c14a80bd001205ac10d83d913ee0a1c10d82f7017a00240b583d9053a017402785730a520a544c284c10986346c15d89fb138e19848709129022a01148d9421b809e0a5417b80bd00ba15cc294845d13d217042de8005009602240e589e513c20df486a85d7222d02f602782f702d601742e080bd043615d420a8529069e05da10dc0bd02d600241ec821b08860fbc337421b809e0a544f3800902d60f644f5830313f615a437d82f7017a261417585c1000a16f44f084df073210a472b90d7213e086c3c787c10fce0c1c8ff846313d2445c6d991230702)) (q (ReplayFast.packedGroup 6 0x1eec47e40558012013c14a8005120e0044059805d0dc215c4194806900b6271c15d812701fa1dc43b9879910a21b9c02a898501b211ec306841f08420a140bb89ef0d4627e42f78961048608e404489eb0292140c103408980ba00442108177009e0a5420f828513de130c41a40558012013c14a8005120e0044059806900b6271c15d812701fa1dbc3a7877306521bec0df83330aaa08ec15b94cb02860d8c04982d7126e23f44fb89a309de056408e927300aa258446a890d10d9016e004804f052a001448383290ae21b8400880b300a6017415486690cc203f44f589f70ee613d4049885100b6039c08080cd02ee15cc1ee80ea80d300240278295000a241c1948571002202cc029805d237e21443b980fd024e0aec4e3812b054a04c40ea88a5213613dc02d80e7046201a48d9893703a2074c15f408589fa05840c640838dfe09fc13b922080d74b6415d4063857617045fe83350cf6024c15a405f851a195a02dc05d0012036423d857b02ed015e0938053009e0a5402e84db098a130c27884f509e614a410189f713c227bc330805700be016c8ab851322a5017e8b6851322c1016e16383ad075607fa02bc10b21de0eb487c40118146013c14a8005001223f402f806326d6241c03589c70256004402e81cb13c215ec02b85c1082a05dc27a8083130a4834304830900b619f44ff8eec8107013c14a806300ba00442bd8057082a05dc27889e909ea16f40e580051b4a002405188fd00be4dac483806b138e04ac4f080530106135425681b1054e0224828837d13c9020e4fb85c10cb619f430189f304920232035c0a3009e0a54002800911fa004402e806303962784276805f26d6241c2bd80572696060415d867713f6261432d89f7064e15c416a8415237e05dc42684f10e3a27a434482cf0c66207c08889a280c7015c008841b00be015c051801100a6013c14a85c1000a16f40048083013e018c22881b108c6141c0448205072623f44f5890713ca019c4f084e30ad610bc04290511f3e381c11b806d03fa01aa042c05f06fe0e747d0871720a501ae2a193ea80c7028c041804f052a018c033c005001202f447e406380be0044051808300ba015c035817700c6019c0c08009009e14a414a898526d2001400488fd0cb617042de80850cf627dc30186f713e60ad412482d705b2023449b89e1060a08140b489e90cae0bc2046c4350bc23942042c005012613ec34789e91b160bc2033c05d0b8200142de8da10cfe024c576868f23fe0c246c58293027603fa031c05d009e14a4051808300be014c14a82bb00c627bc4e389eb05560cc41538513211d018e3ad822b1169017e0518011018e028c008857b000a017404a82f30396015c02f8441087e01ac0c484cb00ce023202fc095002215ec0518085028e06e41ae835b00ba072c02f816b009e00142de8da502ee163417d84f109ea18342948062812b00442bd80a3010a051c0dc835d02350216008805d0396015c0518005010a16c4220843f00d601cc265809505b208241ae94ca812b00140398189267a0236071837a810b00442bd805d0396017c051816b009e0a542e080050b7a05dc17d84c509e213d4306808506d60b5c16c81230cae4c4c038819c810b015c00480110af60174027852907b605dc27a84f10b7a072c0028da5052a170415b835906ba018c73c808d051a195c076830080c7015c00483db01460174002807304120624a0985ed267235f4042812f01a9017e02b80a300220174906841500de106c0dc81770292051c26282b680af028c008805f00c6025400882850146018c21e8005088201cc02f82110312015c02782951e42186478b409580de0d2409240578022017c031843d08820a140518053009e0a540c08057054a271a031c01102a6018c01a804f0022017c30480a300a60a542e080bb0b0605240c080950d06509410a40bb8846004202fc0a30022017c03180350176054c063c1550291018e0088063084502ee02782950022028c02f80bb000a002447e84230af6160c05ec9eb025a241a05dc011050a013c14a898513de08dc7d185151f4d017e00882850146014c02785c10b4a16c4220843d017602f40b580c70c7a015c02f8491012a00d202bc00500e6013c14a80090fa623f44f0805710d9031e05180110882001421e8073087e0a14029804f052a08340c480e30fa63c6c0328ece817b004421f860c8177004421f93a10c19029641a803481470044027829500ba170400285bd01460294142842313de110421e843b13c20e4c4f280bb0976235405e80c71b3e065c08b8465182a27a205ec04f052a0294008828513de028c2118441087e27cc21e85bd000a10ec1c989e50176002448385650976235429a886d04aa1c040e2842500ba17040728961062a065c0cc8117010211944f4925b218a11ac8a540bb8022028c0528423087e4e84999860c814b028c008805d0b82029415e841502ed0296051804f052a01742e080050b7a14a403589ef02ee136c27b84fd0a02140c4f589e913c247fc4fb8453014a12ec46a951d1346195c31c8fc922a244241c08716814b028c0278295274206d407989fb024e0482051c0110836013c14a8053002215d44f780630b0215ec2e08035014618642898fc303fa41e46b5916e8147004403180350012013c14a8053000a) (ReplayFast.packedGroup 6 0xed403480c902ee21b40e2806b041624dc162870b053e01642f289e108860f640bd846700690166027829500c2004411d805500ae1bdc37a85c100c60314049860513e6019c064886d0166082c49b805d076a05dc2de861f18ee205402c873d13c249fc22180811a0d01ae02782950022019c064886d00ae18141a389f280cf013c14a80570c12279c03189eb0ace015437a85c100c21bdc06289c7002202cc02e80050012241c190813503561dc43ef80ef13c213fc6e6817680c7013c14a80570c12279c30289f308561c0402a86f500c2271c32d80110166017400280090ce627dc1648063120e034c0df856f0142278432384eb104220ac3ed872108220f1c285852b13dd018e027829500aa015c30486f500ba002408c852923ce02944f74057809e0a5403089c700aa196c00885c1000a00244fd86830cfa1bec02b83230126261411d823d02520be403180c90346033c43688fd13ce182c8e080f9126e0dcc163885304a24aca031c04f052a27ec02b898500c2170402a867d0d0613d44e383230cb60044059805300ba0014004890701ce04042b880cd02ee46fc4f384c710a2479c3b98035054a34fa030c0550cb600440598053009e0a54002800900ce0d0c1a6806113ee018c9a5934d13f6241c02b8571130a46fc11e884d10a21c743b980fd024e0ad441882db05ae24dc47e89a302b60a045e3406180aa013c14a867500c227ea031c06700aa013c14a85c10d0a19ec03186090c06261412489f280c701542e086850cf61bdc0338011009e0a54004806b00c60ad406c82d90c0a24dc12989f280d7013c14a89e700aa1704342867b0dea27ac27080670cb60044059805d0012049c158808313c201ac03481491b9a14040bb406b84822614122820b126d01a6008804f052a181406489f304aa21b2033c0550cb6013c14a8005001201a44fd934b0cea27ac4fb806701e22ff447e82b100d6182430289e713e610ac72885e3040224da035c2d503862ff409386ff09c2015437b86f50cb60044059804f052a01744c2845f02ee01ac4f383530ace04a417c808313c2176c27c8529042627a44f7803508a612f411a92b30ff1020e2b3839901de1fd425f406b83862ff409386ff00aa196c008804f052a107c30180cb050a27cc43689ef0872023409c89e109f227a2033c04f052a015403489fb0cea27dc9a589eb09c2004437b86f500ba17040048067056a0524035845f01a205dc0e682bd09fa14040b28161010a0fd2035c0550cb6004402782950012182430289e701a627cc0e6842b126e1a2c2f18e4880cf00240278295000a241c02a806913f619d44fb86ff269627ac32d80110166014c16082db05ae0b6447e8067134624dc0358325130a182430289e713e610ac1f4406b8ad606fc0d5876f0ed61d3c3d78279100d01a602a865b002202cc029804f052a170400280090dc21bec02b8985047a01844fb867b269a241c0df8571065246fc4268851108e1c743b980fd024e0ad416082db05ae1ebc47e89a304f62f1a030c011009e0a5402b8985047a015432d80b3000a00240498677056a27ac093856900c206bc4838329294901863708011009e01742e0800900c2119c231852b09f6060c1ec82fd02ad0186008804f052a017429489ef233a025a02bc6e100aa196c008804f052a0174002800904620c9c22f86130c1a107c210828502ee27bc2b191bf109a1c7402b84f501262bb407c82c30a0613ec34789eb126e01dc47e89e91b1619c422982e080af013c14a8011083e0a144f7805d084205dc02a865b0b8200142de800913ee19ec0e584f7079a13044f088fd218a01841d580dc80ab0044029804f052a01742e08055169227ec02b898526ee117c309832702ee107c06584db050a21b44f781c5048e01a44e3934d299227ac24882c101260b5c85f89f7040e020c4d14069809e0a5402a8b4913f6015c3098011083e0a144f78563130a032c4368247038a01749bb845f02ee136c193860d0df6014c03482a7053607748df8937109a214c07c82670e3a4acc4fb868904f6082c16f89a280d3013c14a8055169227ec02b86130022107c14289ef0ac62614065886d048e117c9bb80b300ba04f401a8661058627da02bc05500a6013c14a85c10672015c09382bb036e271c2bf8579054a27ac23382aa80af013c14a80550022033c4f380c910da10b405980050012015c11994c92a3623f4049893713ee09441e44057809e0a5402a8011019e279c0648b4913f602cc02e8009138e01a4292806b02ee4be44f0805713d60b3499f80ee80af013c14a8055169227ec19180050012050402b88fc80d7013c14a8055169227ec1918011019e279c064886d085a07142b6860b0df602cc0048449088a27841ec89e502f627bc29a84d902e213b44f58141114901a6027829500aa2d244fd80110b8200242bf8579035e27ac23383dd0cd20854155405580a6013c14a85c1000a0024483805513f601a43048d1b067615f42bb89eb00d6155423383dd138e0aac09a82a7042901a6027829500aa27ec0048005120e004402e898501b2034423d841f0842180c0e3828527321be44f984db13de271c1ad835d0492159402d812b03aa13dc452405b809e0a544e38985064a00440598053000a00240d5876f0ee21d3c3cc82390536077449b81cd0412))) (q (q (ReplayFast.packedGroup 6 0x32c2018119092653d431080cc807b00cc07681190b920dd404f803c81db00cc07685d70ba2459489281bd1f0903b62eb94790bae032c2349169245a30b43f1878b236100f674e803d01da07e2066c095078500ce2e885d7216d005e00b8032817b033405e40db822e036a025c02501f100a6014804a8263172409840e5a6d60392098c3ff09324952097d02928d102fe05f91ec825b134433f4127a7da465a02bc02d0b92156a019c03300ad0496011801b1f01048614592c6822b145408a409386f2024a08ec01500723ac408dc3a12321046620191f8822f006c00f8f54822b0f3c2048150822312c457a410f81d20094038410d86ee0232014c02908b5042e26585e8820701f42dc865c8203120c1694005805a001207fc07f030609341ec40fd80360402076c01b01d9017614c805c81f703f40f681eb23a903e603d85490a9a51da078c01d272d0336011801d1ec1031e063827d019903969d081b3066a1a0a06cc27d1ff903361409098818f3f8c13f9002817b424c00d8f6e812f4b7498c9092812718ac05e408b8baa531a027c62d009d020e1b2814e80db172404540378bae0392015c43d02a5003e12c8192801b110407d40038ba2000c00a801f0036008c006800f006e0de401580830b92372a01bc5d722bd000e2eb80970ba2456c2eb80c70ba20424006800f01f203f401b804120ee457c036837901aa040c0498f3522ca000c0ae848f1af9031e06385d102120034007915f01f20de401b8f3522ca025400382631f0a11a407f9146818f17440848eb304fa4092042c0951dbd020e7ab80951dc500ae0158f8280c7018c048402b812a3cca006c5d70ba20034007810d001a003c015808506ea040406381f90b9607d2034c225057d00ae0078109001a03f40208375012a03c4015806902023d72034c03501b24592015c0cd1ead003600685d70ba2042a006c5d10c96175c08480010212003c080808304fe09c40348f8520ee40948b2807b0056003431485bb026e043c79a803701f9043e0ae8027179a3a4c0f783a9052e11a4a4d410d802a007c1ba810d00f6024a086c01b1f09042e01191468213175ca3e40ff87ca089407f410590724862034c27d00d601a207fd3070e0603fc3e14101819a03b638a877f01d903fe3c0871b296103f638a91b30f4607a207ccddd04fe01aa079c27f03b503c60f681e70ef903b620081e117a103360f581e70452085a007c5d7197a175c38b8015001e34f204dc5c90c21014e37581451ae1003e2eb8717003e006c011800f292a026c2e88f8500a60392036c6310199003e66c85d704d6175c07880ed003e008c007806d01d651f40fe81a080db144480b9117046e01b48d8817d0f1637fa078c09728f103b62eb87171f8e03b466c40efa7ce11a41cb83df094d03b604b9479007a51f49f38469000e3774a3f40c79f163dec0638ec281d718b4030406984fa01a206ec5d704d5025e2eb80972909036e7b280191fd1025e2eb809701b6003c00240db812e006c2e88f84818f09fc06340998056001204bc09727a60ddc02d8097013251fc06c81f71cda01fc06d8f7881b33e143b69124812f026404b947d06ee016c168947f01b23eec01e8ddc812f0374072862d012e01840ec809b28fa09fc1129197233246ba072c5d5034103761bb805b03f6025c06e40d980fa506438c803701b1038e03f846f27e50376893916b03fa3efa049cf350126409206dc0db01ba107c99440dd86ee451c585822528920f7c12f877f1e5e1cc40499181202d036e1bb8b0b083e0f7c9b8846908de001c8b293e5044a4fdc0498f36811701fc2dc808a81b300f402a8eca813717448a340998ba2457c2918631013246747de937f2532368c01e84f108d23e140dd809b204a4c140bf824d0bd602da029c62d091a118c8db84c7098214640eb80530349035e0c580a681ab01ec00640cd8a324c12006c02b0019032e2018eaa809700a42e4826f0096121423f8177098e2bdc064c57705c5031e01b8a84818b11bc1114005800a36da048c005012102f600291e08177001408740a5800a035a051c005020902860029262813f00146174099800a166204bc005269102560028d748127001493c408d800a4a0a044c0050c8902160028790801b0014006408380d201ae0f381ed1a8901a6011918703ca4b2a033cd2d2571018e002862d03c5018600291d280bb12ac928405b800a1d2202cc00506ea4a0a01ac0050b9600a41ba815d24f212741cb927502460c4401a4057a5b61c2202ac0050381014e1dc8288809f1bac5ba84fb05c500d62ab8099033100462e7849a801308948fa40058022013c14a805d0b82002402a806100ae1bd437b805908be05dc00289f30c0603645fe84c5076a0312002c04f052a01542e0806100ba015c37a801100b2117c0bb8da113d2136c4e38985063e196c0598053000a002430a82490c1e107c14289ef08ca00d415281dd126e018c43680cb04ca241c2b281ab00b61dbc04982df0e3a27dc16789a280c7013c14a8061138e014c00880590c2a183c20f85c100aa017402b86f508be05dc6d0828508ca00d415289ef0e0227a437b865b0012036c0e28439289604e426289ea80b3015402b86f70dea013c14a8061138e0044029805d0b8200243048605047627cc3808063018a024c09482f900ce) (ReplayFast.packedGroup 6 0x3c0bb819127ba04cc03d400f847a08ec09486d3044e0de41ba85bf0b760ddc2d684430a4e128495c8bd3001e1962013c3790056011c013833d066e01bc0a681652559009e028802b008e02a40068025047e183c01380f700f1014601580470152082c16c8144804f003401580470152009403985a3049e0594013812f06ea01dc33792f900a20272039c37906ea4ab403983bb0246058c03b40a9801a02a4311860e8153014c12c8165026101ce1bc92ad056e4e840a6406f867a0cdc0a34027804e011a029c025067608fc07a8aaa808f00ac0018379185a003426a82ab159228dc48c80c10172264c440833b01ea08fa015c003001a184c305825d034e08fc19683790056135415589ec80570ce419683790b7e0ddc037814d02ca133c2b980a8801b000c1bc85bf06ee003402980b70056011c9de807326ee15d42c0814d056e0cac054c6bf0199011e05b802b018605940ae8053001a000c005802501d2108420c80d1035a03fc0bb804b008e1be402f8221254a04cc9c182ec80bf0de41ba813900be4c8c14980c6808f02dc01580c302ca1064210817700960de4267800d001603a406881ad01fe02cc0ae805300060dd4012869d0272017c991814f131e291443e8a5513a2157c1238669027900ae05b800d0006002c040802b016603a4210841901a206b40548047098a068c0bb93bb179902a61bb83790c061bac2969105110a14bc5344047801603a406883750b7e1a0c33d813f0cde2f32015c0b7001a000c01580730b4a15d42c0860d0b7e19ec1bc8377008e1adc14a80cc80e7002c1bb802508460bbc2d68441087602a2015c00b06ee0094266802b084616b4220843b00e602a6054927102ba065a05bc05306ee00340018593016e04546168747033e037c08280d681bf16fc072837906ee0ad419b832b0c1a10fc21185751b3a247206bc3790b7e0ddc5c486830a5a441437b8148816f003400183790102012426a82bb0556264c06b80b301d202da06bc379055613542c98c2d033e059c48c4053801a000c1bc835b06c60bb406b85930a7630b40d9819f00a613540a0405386f20ddc06f857500a614b206fc37906ee36740a440d786b60d8c176800306f20ddc01281630186050c067c52d019b44144f840c386aa03ec9de82ee816f0de426a82ab1102275412380df063e1e5c39a408380ea0b94039400d804a181c0068083016e02cc074823d0016009404080c30266035c17640c390de14bc4fa40b7804a00340418409016e000c1bc8c2d025e08c41ba83770666371c2c980c30202008c8738f3921c902de1bb8747047e0964098400d80160ddc19c800d019e160c1a482ad0845020e1ba80030ab20ddc04180f701ea03a405b84228107181c2dd800b004a020c20280a90b5e17e2041c02506ee002c1bc800306ea156404180b7019a08f430385bb01ce149c9b0943902a6029c2d785fa82a70de42df85bb06ee17dc1a0813328363764882814e819b367c21185ad0876065c05440b78c0e08c42048421016e30b40d380c30199041e1bc83770a5a44140834151a20a052206cc0d921b1053e1bc8375264612945244149985a164c0d994da819b05342c9409d804a01dc1bc83750b76033425284f901390336012807101ee000c1bc83750b7e16ec32b9323019a26cc4a381cf12e105160b1835b0296051c38681b8818f031c4d941438b7e0ac4095921e82830aac48c40fb81d2043c5e681412772052c09180fb056d050600581af028104de0748379001605740878bcd026e13cc50c84cf02830d54069405f8b7e16ec09a805e82770dd4a238d8c82730de41ba85bf0b76002c25294b30942153c2a880af25e21952091c16305b2052a013c379004a05740138137024623bc9da82d900e603d4105412386f200949dc845900e6048c07a93fa826f4944a8d85b2804f05741ba802725be168c27982ee826b16fc2dd86570626194a098c3750016009407a825700ea0a5c055412782560de42df8261024d04ae1ba82e705d21a4c6c6412786d60d6c1bc85bf0cfe519c9d884d109ee13c417982f505be048c0f889a1120204ac450411786f216fc08880fd0cfe519c268818f02f1044617382e9021d000e0018110822b0de42df800b01d214ec06880fb011f2ff4047411186ee0de4296829513e20de41bb8834820f26ec4a681cf12ed040687490f30d5243f207fc0e90016083c29d40fd85b60b6408740fb80160ccc19a80d081f303ec0844003800604ba018c161006103b65e48fae81d73cbc0178ede81bb010c01d8fae8023004409740c9a1ba173c86b40c783e2031c06440cd852600940878071025e4b340019323136622cc47280c7020e3fda065c023025d032686a909121b63fdc870811121b902b62399426807f43cc2e79106807700fc01d905281470b4c080848902ee055c57b409f8a2a049a042c0851f29026e11d860e80ff01fc07f8517030901369aa810b009a4cd203dc07b2805022e3c587cf10660452036c10b26aa4cd42d185730191014e0298422805f00bc00180eb01150116a51923d04d900be017809b0c5e00da01ec04500825352017c1310b9200bc1ba803d07de190c0368a9d1d5647e4a7a80ad07120a0c20d817f0c4615dc01b8613034e08fc0518680807b037401e809f006617442eb80fd1f09027e2e483750fde)) (q (ReplayFast.packedGroup 6 0x3a004c03f000f001c014800902be451a004c025000e032ca348007004e00549aa8017003600240f286c280370894013806901e600ec2478010802f001c013801526aa11a4265837922e2019c87a8031185a005c78a8055011a006a018c3790016035478a803b2315001e81485d70ba6173c86e80150052024c00891970f4643ac88880230216001ca148c2c805301843178024803718bc02740078036141c003863100b60092003c011000e17240488b730b92011c006827f232e027c022879f0d820f7c3c593210c01001e0088047001a00a40039196805300341bc90d721aa30947b6800b01aa0134a68401b8a2e006c5858dd11b26107c9e982950b620284014802505620acc04880a30bea17cc2f58293032a0c6c04d81288053130c0a58dc90061009601b80568037147403f40158052005484a801500520094065801b21ca003c7b84025805200540128f71012606f40084025802a00a401280411e2a002c01e80931bba0042020c015004a4ba43d191970126004200ac029004a0104021804b054a0de40658015003e03ac0058051005e0124042404380525212020c02500820a9401493150196036c017812500c900a62eb806b004a024c2e7804300563c6c3178028808700442e78043212e50d4a0a406b8126009481485d70022010c0584025804a33cc8294067819603e2032d095005e42aa028d0e500a23eea031c097001602f202fc51100be4bbc1d2923080bf0e9c08d405b8996013e9aa804f00d9015e97e843280a70f9400e87c10fa21c540ef80f0807b00f406e4051a0f20422025d491021100ae2eb802a80930194084402d80d63aca012c5d728b5001e045879e80070f9487d80030f9a1ddc3de80f121ea42542ef8bd080070f2c8ed840921e64bf403190f88003000c0009094800712bc84a85c701760234001800d21f6143c22882950ec1000e00790e50002016c0038377000611a40068f151b4e1f843de802c8003000400790e5004600442378025001a47341ef800f21ca008c0008011004a0034288846f1b4e1f8c3e783cf0fc21ef43bb91ab075200b478a8067017e3eba016c70921e9009602a80e301d9003e84a8025001e43ca012c5c9012212ba007c025001e0042012d0950806172402b83750232022430090d70076087415f400f80ae11a40124001801e003400090e500ae100c234802d003e3fec8fc8011004b4bf403090f90c5a009486b40018a22008c253919107c20f8c0118e3f1c8631ac918846b0ace1c943f892fd097e000486b400fa12a003c879810321ca008c024400fa12a003c8728023012600446ee90d6809301f414890f7021a12ba016c451005a040c2e480ef0019011e88990fa80773fec13e90d68057173c2e99110804f042486b402584fe43ec22881031b820032008d43321ed003e00785c90122173425b400f8b92024497e9110801b43fc2e790f080170254001c3790b7e000c006800f004e02cc00586130c16097411f81a706720cb434180870022133401286bf0572152c0c3402586f20ddc0674011801a16fc005800f06f2009c05986130c1609740d38683047e0ce4043832d00060ddc2c98d850b1e067c882891c8017009c059800f00061bdc3758051001e1bdc02380f5004a1bd40088049025203dc01586eb004e02cc006800306f20ddc0ae816502ee002c9d091051472265c060891c801704bc1bc83750b7e16ec00583770a920db42a5803b009501261bc85bf02c605b409582db0259004600786eb0dee009c059800300920044158805186f20ddc29681508023003c0248025025600442df813b0cfd0126012801100ee011c07a800f0dea1bdc0058129009204840c592c7023e478c05a80ae8093003c37b804701ea04a4012801100ee03dc37a837500160124149803b016a19bc09a4049801e1bdc0238025002201dc006802b0c1e1bd43758027016604bc001800b009201441a080ae80a304bc1bc83750b7e16ec1bb85ed016a012e32c9323136628cc0f8840b01b10126a82810680774bc49c54011808e03d4006802b0c1e003c37a86f7004e02cc00185bf004a09d416c82e70cfe004412d921880230b9c2df82d90cfe0b7c1ba81ef016604bc6d084c505ea05a42c9803b024e15640089186808f0034015860f001e0dd42df8025009211240238071077619bc13a84f305b219fa024c00d0056183c0129461010617fa023c00d0056183c1ba8449289900ae00786f50dee009c059800b004a08fc12c825700a603d403a80a7015614042218dc4804f003c0068003001630b4074918901a600ac013800d231208ec00580e901a6011c07e813f0416043a023c00d0c1603a48c4823d0016034c00785bf0d0619f40d1811104ea043a015c37706f21bac14a8db30199009e0069189047a002c07480d3001e0de42df8117056a023a007c00d00060de40408049004e02cc0749189001e164c26a82bb055628dc4ea8881085a038439a88470fb600ac532860514b631dc2e790d7055243e2015c56d064647042e98412801f00340139189047a08ec00580e901a6000c1bc83750b7e0ddc012813701f606bc0b281630252089c007860b0d3a17b42228139026a05dc991804b14921adc882400f804e00348c4823d047603ec0b18129044e059400580e901a604dc5d681af000600945a4805f0442) (q (ReplayFast.packedGroup 4 0x2c28394370f461d1408983f11ee1002e003800321e600140088001015a3fea004c007000a000c00080111ff60a0487984732471001602c8024800700142e785d7000200ac80091c7282a0dd400b85d70b9e000c01c8001200243740099454800b175c00440038bae173c0008f1b200200248e394150006002c0528f73001a006402f40038bae173c78d8001200230b40018f73003250a4a15812e8007175c2e780012002000c00f812e8007175c02a800f001900060008033000217442eb8005228e000401180f8800300240008005282a00140018081017a00048148025018a0044086800d00a650aa001c0c90006001c0068001000a003c04b8063019630b4874840b1e7214448e4923f00ba4142001c0010b9e02647b94001800600047b84003a12a00148728027000600341bb8225003a03cc008808d0049000e00390f30b6a000a000c007000243ca007c05f0011001601780c9001e00bc0028f7125fa43e400a8375037a005e0468010802b003c0179094801f173c0178375001e40a4015808d21ba09fc008400f800a00bc2e790291ee601a40644005805e001400680150012003c81485cf023a3c6a00ac02f000a00340978009002a00d4008800f0b9e36fc91190dc802b00bc004800b185a001400680150b9e3ce482c4015805e) (ReplayFast.packedGroup 2 0x3004e000c00080050ba24094003827d000e007c0168004800f000ca42800580060004002803b21290016003800300023fec879800521ca11c4010923904da00343d187a50e8a1fa4089807d1ee100160038003000200140088ffb21e60a042398009001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34424 : (runProg 6 (evenMask 217) (s34424,get4 s34424 0) p34424).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [63] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6037 := (m.poolC false [5, 10] [15] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6077 := (m.poolC false [5, 51] [15] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6105 := (m.poolC false [6, 10] [15] 0 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [15] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 40] [63] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6225 := (m.poolC false [9, 58] [15] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [63] 0 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 57] [63] 0 0 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6665 := (m.poolC false [51, 58] [15] 0 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6701 := (m.poolC false [57, 58] [15] 0 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  intro h9 h13 h21 h29 h50 h51 h57 h67 h73 h77 h82 h83 h85 h89 h99 h116 h118 h119
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u21 (R u13 (R u1 Z211 1) 13) 21)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u51 Z2575 51)
  have u117 := (R u119 (R u118 (R u113 Z2708 113) 118) 119)
  have u54 := (R u118 Z2734 118)
  have u55 := (R u119 Z2787 119)
  have good : Claims4 f s34424 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),Z3760,(R (R Z7221 u83 83) u116 116),(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33)⟩,⟨Z1008,Z4558,Z1008,Z1008⟩,⟨Z1968,(R Z5211 u29 29),Z1968,Z1968⟩,⟨(R u118 (R Z2785 u117 117) 118),(R Z6242 u83 83),(R u118 (R Z2785 u117 117) 118),(R u118 (R Z2785 u117 117) 118)⟩⟩,⟨⟨Z247,Z4028,Z7376,Z247⟩,⟨Z1317,Z4734,Z1317,Z1317⟩,⟨Z2165,Z5384,Z2165,Z2165⟩,⟨(R Z3050 u115 115),(R Z6569 u99 99),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z405,Z4204,(R Z7609 u83 83),Z405⟩,⟨(R u32 Z1533 32),Z4927,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2286 112),Z5624,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z6795 u82 82) u89 89),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u13 Z677 13),Z4370,(R u13 Z677 13),(R u13 Z677 13)⟩,⟨Z1727,Z5070,Z1727,Z1727⟩,⟨(R u112 Z2435 112),(R Z5994 u99 99),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3496,(R Z6992 u99 99),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3858,Z7256,(R u1 Z44 1)⟩,⟨(R u21 Z1098 21),Z4600,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u119 Z2023 119),(R Z5260 u29 29),(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨(R u119 (R u118 Z2869 118) 119),(R Z6370 u82 82),(R u119 (R u118 Z2869 118) 119),(R u119 (R u118 Z2869 118) 119)⟩⟩,⟨⟨Z289,Z4072,(R (R Z7514 u82 82) u89 89),Z289⟩,⟨Z1372,Z4769,Z1372,Z1372⟩,⟨Z2184,Z5423,Z2184,Z2184⟩,⟨Z3105,Z6641,Z3105,Z3105⟩⟩,⟨⟨(R Z508 u73 73),Z4242,(R (R Z7697 u89 89) u99 99),(R Z508 u73 73)⟩,⟨(R u32 Z1578 32),Z4960,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2335,Z5673,Z2335,Z2335⟩,⟨Z3337,(R Z6817 u83 83),Z3337,Z3337⟩⟩,⟨⟨(R u13 Z736 13),Z4424,(R u13 Z736 13),(R u13 Z736 13)⟩,⟨(R u51 Z1782 51),Z5092,(R u51 Z1782 51),(R u51 Z1782 51)⟩,⟨(R u112 Z2472 112),Z6062,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3559,(R Z7059 u99 99),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3877,(R (R Z7309 u82 82) u89 89),(R u1 Z102 1)⟩,⟨Z1201,Z4646,Z1201,Z1201⟩,⟨(R u112 Z2065 112),Z5315,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z6414 u83 83) u99 99),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z320,Z4122,(R (R Z7540 u82 82) u116 116),Z320⟩,⟨Z1413,Z4816,Z1413,Z1413⟩,⟨Z2218,Z5472,Z2218,Z2218⟩,⟨Z3158,Z6721,Z3158,Z3158⟩⟩,⟨⟨Z545,Z4280,(R Z7730 u89 89),Z545⟩,⟨(R u32 Z1628 32),(R Z5003 u29 29),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2362 48),(R Z5745 u29 29),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3412,Z6867,Z3412,Z3412⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4462,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1868 u99 99) u116 116),Z5129,(R (R Z1868 u99 99) u116 116),(R (R Z1868 u99 99) u116 116)⟩,⟨(R u113 Z2519 113),Z6129,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3639,(R Z7143 u99 99),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z178,Z3988,(R Z7346 u89 89),Z178⟩,⟨(R u96 Z1241 96),Z4688,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R Z2131 u73 73),Z5354,(R Z2131 u73 73),(R Z2131 u73 73)⟩,⟨Z3006,(R (R Z6510 u89 89) u116 116),Z3006,Z3006⟩⟩,⟨⟨Z375,Z4158,(R (R Z7586 u83 83) u89 89),Z375⟩,⟨(R u96 Z1451 96),Z4906,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2248 48),Z5582,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3211,Z6757,Z3211,Z3211⟩⟩,⟨⟨Z595,(R Z4326 u29 29),(R Z7780 u99 99),Z595⟩,⟨(R u96 Z1647 96),Z5036,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2403 48),Z5819,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3451,(R (R Z6946 u82 82) u83 83),Z3451,Z3451⟩⟩,⟨⟨(R u51 Z943 51),(R Z4514 u29 29),(R u51 Z943 51),(R u51 Z943 51)⟩,⟨Z1925,Z5158,Z1925,Z1925⟩,⟨Z2645,Z6193,Z2645,Z2645⟩,⟨Z3697,Z7186,Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3764,(R (R Z7239 u89 89) u99 99),(R u65 Z29 65)⟩,⟨(R (R Z1036 u82 82) u83 83),Z4568,(R (R Z1036 u82 82) u83 83),(R (R Z1036 u82 82) u83 83)⟩,⟨Z1977,Z5215,Z1977,Z1977⟩,⟨(R u119 Z2833 119),(R Z6258 u99 99),(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨Z263,Z4038,Z7382,Z263⟩,⟨Z1333,Z4743,Z1333,Z1333⟩,⟨Z2169,Z5395,Z2169,Z2169⟩,⟨Z3075,(R (R Z6578 u99 99) u116 116),Z3075,Z3075⟩⟩,⟨⟨Z472,Z4214,(R Z7615 u83 83),Z472⟩,⟨(R u96 Z1547 96),Z4940,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u13 Z2302 13),Z5637,(R u13 Z2302 13),(R u13 Z2302 13)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z6799 u82 82),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z697,Z4386,Z697,Z697⟩,⟨(R (R Z1737 u33 33) u50 50),(R Z5077 u29 29),(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u48 Z2456 48),Z6018,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3517,Z7009,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3862,(R Z7263 u99 99),(R u65 Z65 65)⟩,⟨(R Z1121 u54 54),Z4610,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R u48 Z2035 48),(R Z5264 u29 29),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u113 Z2924 113),(R (R Z6380 u82 82) u116 116),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z295,Z4082,(R (R Z7521 u82 82) u89 89),Z295⟩,⟨Z1376,Z4775,Z1376,Z1376⟩,⟨Z2188,Z5436,Z2188,Z2188⟩,⟨Z3132,(R Z6662 u116 116),Z3132,Z3132⟩⟩,⟨⟨Z517,Z4254,(R (R Z7703 u89 89) u99 99),Z517⟩,⟨(R u32 Z1582 32),Z4979,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R Z2344 u77 77),(R Z5716 u29 29),(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3352,(R (R Z6833 u89 89) u116 116),Z3352,Z3352⟩⟩,⟨⟨(R u13 Z740 13),Z4432,(R u13 Z740 13),(R u13 Z740 13)⟩,⟨Z1818,Z5097,Z1818,Z1818⟩,⟨(R u112 Z2476 112),Z6070,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3566,(R (R Z7082 u82 82) u83 83),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z141,Z3881,(R (R Z7314 u82 82) u116 116),Z141⟩,⟨(R u32 Z1210 32),Z4656,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 Z2073 112),Z5326,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2984,(R Z6420 u83 83),Z2984,Z2984⟩⟩,⟨⟨Z334,Z4130,(R Z7549 u82 82),Z334⟩,⟨(R u32 Z1420 32),(R Z4854 u29 29),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2228,Z5480,Z2228,Z2228⟩,⟨Z3181,(R Z6737 u89 89),Z3181,Z3181⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z4290,(R Z7739 u99 99),(R (R Z560 u67 67) u73 73)⟩,⟨(R u32 Z1633 32),(R Z5007 u29 29),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2376 112),Z5764,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3427,(R Z6888 u83 83),Z3427,Z3427⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4474,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1873,(R Z5140 u29 29),Z1873,Z1873⟩,⟨(R u118 (R u113 Z2554 113) 118),Z6137,(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩,⟨Z3658,Z7155,Z3658,Z3658⟩⟩⟩,⟨⟨⟨Z184,Z4000,(R Z7353 u99 99),Z184⟩,⟨(R u96 Z1247 96),Z4696,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2136,(R Z5367 u29 29),Z2136,Z2136⟩,⟨Z3018,(R Z6534 u99 99),Z3018,Z3018⟩⟩,⟨⟨Z380,Z4170,(R Z7590 u83 83),Z380⟩,⟨(R u96 Z1458 96),Z4911,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2255 48),Z5592,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z3236 u55 55),Z6763,(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨Z605,Z4334,(R (R Z7786 u99 99) u116 116),Z605⟩,⟨(R u96 Z1651 96),Z5042,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2407 48),Z5858,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3456,(R Z6956 u82 82),Z3456,Z3456⟩⟩,⟨⟨(R u51 Z954 51),(R Z4526 u29 29),(R u51 Z954 51),(R u51 Z954 51)⟩,⟨(R Z1950 u54 54),Z5168,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u118 Z2771 118),Z6202,(R u118 Z2771 118),(R u118 Z2771 118)⟩,⟨Z3706,(R (R Z7206 u82 82) u99 99),Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3829,(R Z7245 u89 89),(R u1 Z36 1)⟩,⟨(R (R Z1040 u83 83) u116 116),Z4578,(R (R Z1040 u83 83) u116 116),(R (R Z1040 u83 83) u116 116)⟩,⟨(R Z2001 u55 55),Z5235,(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨(R u119 (R Z2838 u115 115) 119),Z6287,(R u119 (R Z2838 u115 115) 119),(R u119 (R Z2838 u115 115) 119)⟩⟩,⟨⟨(R Z270 u5 5),Z4052,(R (R (R Z7490 u82 82) u83 83) u89 89),(R Z270 u5 5)⟩,⟨(R Z1356 u89 89),Z4751,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨Z2176,Z5402,Z2176,Z2176⟩,⟨Z3082,(R Z6594 u99 99),Z3082,Z3082⟩⟩,⟨⟨(R Z481 u9 9),Z4222,(R (R Z7621 u83 83) u116 116),(R Z481 u9 9)⟩,⟨(R u96 Z1557 96),Z4946,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u13 Z2313 13),(R Z5654 u29 29),(R u13 Z2313 13),(R u13 Z2313 13)⟩,⟨Z3323,(R (R Z6807 u83 83) u89 89),Z3323,Z3323⟩⟩,⟨⟨Z717,Z4398,Z717,Z717⟩,⟨Z1760,Z5081,Z1760,Z1760⟩,⟨(R u48 Z2461 48),Z6035,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3525,(R Z7040 u83 83),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3868,(R Z7272 u116 116),(R Z87 u82 82)⟩,⟨Z1148,Z4622,Z1148,Z1148⟩,⟨(R u48 Z2044 48),Z5269,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u113 Z2936 113),(R Z6393 u82 82),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z299,Z4094,(R (R Z7525 u82 82) u116 116),Z299⟩,⟨Z1396,Z4782,Z1396,Z1396⟩,⟨Z2203,Z5447,Z2203,Z2203⟩,⟨Z3138,(R Z6668 u116 116),Z3138,Z3138⟩⟩,⟨⟨Z529,Z4264,(R Z7710 u89 89),Z529⟩,⟨(R u96 Z1602 96),Z4984,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2348,(R Z5727 u29 29),Z2348,Z2348⟩,⟨Z3378,Z6841,Z3378,Z3378⟩⟩,⟨⟨Z769,Z4442,Z769,Z769⟩,⟨Z1834,(R Z5116 u29 29),Z1834,Z1834⟩,⟨(R u112 Z2481 112),Z6090,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3615,(R (R Z7101 u83 83) u116 116),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z152,Z3885,(R Z7322 u83 83),Z152⟩,⟨(R u32 Z1218 32),Z4668,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2083,Z5342,Z2083,Z2083⟩,⟨Z2991,(R (R Z6428 u83 83) u116 116),Z2991,Z2991⟩⟩,⟨⟨(R Z347 u67 67),Z4140,(R (R Z7556 u82 82) u116 116),(R Z347 u67 67)⟩,⟨(R u32 Z1430 32),Z4863,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R Z2237 u99 99),Z5494,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z3190,Z6745,Z3190,Z3190⟩⟩,⟨⟨Z567,Z4302,Z7751,Z567⟩,⟨(R u32 Z1638 32),Z5015,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2386 112),Z5775,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3436,(R Z6906 u89 89),Z3436,Z3436⟩⟩,⟨⟨Z895,Z4488,Z895,Z895⟩,⟨Z1899,(R Z5145 u29 29),Z1899,Z1899⟩,⟨(R u51 (R u49 Z2579 49) 51),Z6158,(R u51 (R u49 Z2579 49) 51),(R u51 (R u49 Z2579 49) 51)⟩,⟨Z3668,(R Z7174 u82 82),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4010,Z7360,(R Z188 u67 67)⟩,⟨Z1307,Z4708,Z1307,Z1307⟩,⟨Z2145,Z5375,Z2145,Z2145⟩,⟨Z3029,Z6541,Z3029,Z3029⟩⟩,⟨⟨Z386,Z4182,(R (R Z7597 u83 83) u99 99),Z386⟩,⟨(R (R Z1515 u77 77) u89 89),Z4915,(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,⟨(R u112 Z2269 112),(R Z5602 u29 29),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u119 Z3251 119),Z6769,(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩,⟨⟨Z616,Z4344,(R Z7806 u116 116),Z616⟩,⟨(R u96 Z1656 96),Z5058,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2411 48),Z5958,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3464,(R (R Z6962 u83 83) u99 99),Z3464,Z3464⟩⟩,⟨⟨Z990,(R Z4536 u29 29),Z990,Z990⟩,⟨Z1957,Z5177,Z1957,Z1957⟩,⟨(R u118 Z2776 118),(R Z6210 u116 116),(R u118 Z2776 118),(R u118 Z2776 118)⟩,⟨Z3716,(R Z7212 u82 82),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3842,Z7249,(R u1 Z40 1)⟩,⟨(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u29 29) u53 53),Z4590,(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u29 29) u53 53),(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u29 29) u53 53)⟩,⟨(R u119 Z2013 119),(R Z5247 u29 29),(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨(R (R Z2862 u54 54) u55 55),(R Z6362 u82 82),(R (R Z2862 u54 54) u55 55),(R (R Z2862 u54 54) u55 55)⟩⟩,⟨⟨Z282,Z4062,(R (R Z7498 u82 82) u83 83),Z282⟩,⟨Z1360,Z4759,Z1360,Z1360⟩,⟨Z2180,Z5407,Z2180,Z2180⟩,⟨(R Z3100 u116 116),Z6618,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z501,Z4232,(R Z7689 u89 89),Z501⟩,⟨(R u96 Z1561 96),Z4956,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2327,Z5665,Z2327,Z2327⟩,⟨Z3327,(R Z6811 u83 83),Z3327,Z3327⟩⟩,⟨⟨(R Z721 u77 77),Z4410,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨Z1770,Z5087,Z1770,Z1770⟩,⟨(R u48 Z2466 48),(R Z6048 u82 82),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3540,Z7051,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3873,(R Z7280 u116 116),(R u1 Z92 1)⟩,⟨(R Z1173 u55 55),Z4632,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R u48 Z2050 48),Z5273,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2962,(R (R Z6406 u83 83) u89 89),Z2962,Z2962⟩⟩,⟨⟨Z309,Z4106,(R (R Z7536 u82 82) u99 99),Z309⟩,⟨(R Z1409 u89 89),Z4793,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2210,(R Z5455 u29 29),Z2210,Z2210⟩,⟨(R Z3153 u117 117),Z6714,(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨(R Z533 u9 9),(R Z4272 u29 29),(R Z7717 u89 89),(R Z533 u9 9)⟩,⟨(R u96 Z1606 96),Z4995,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2352 48),(R Z5738 u29 29),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3394,(R Z6854 u99 99),Z3394,Z3394⟩⟩,⟨⟨(R Z774 u77 77),Z4450,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨Z1859,Z5121,Z1859,Z1859⟩,⟨(R u113 Z2508 113),(R Z6113 u82 82),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3619,(R Z7125 u89 89),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z160,Z3978,(R (R Z7326 u83 83) u116 116),Z160⟩,⟨(R u96 Z1232 96),Z4678,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z5347,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z2997,(R (R Z6498 u89 89) u99 99),Z2997,Z2997⟩⟩,⟨⟨(R Z352 u67 67),Z4150,(R (R Z7580 u83 83) u89 89),(R Z352 u67 67)⟩,⟨(R u96 Z1444 96),Z4885,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R Z2241 u99 99),(R Z5537 u29 29),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R u118 Z3201 118),(R Z6751 u83 83),(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩,⟨⟨Z590,Z4314,(R Z7769 u99 99),Z590⟩,⟨(R u96 Z1643 96),Z5020,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2390 112),Z5801,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3445,Z6914,Z3445,Z3445⟩⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z4498,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨(R Z1920 u117 117),Z5150,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u51 Z2633 51),(R Z6180 u82 82),(R u51 Z2633 51),(R u51 Z2633 51)⟩,⟨Z3675,(R Z7179 u99 99),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4018,(R Z7367 u99 99),(R Z192 u67 67)⟩,⟨Z1313,Z4726,Z1313,Z1313⟩,⟨Z2159,Z5380,Z2159,Z2159⟩,⟨Z3044,Z6557,Z3044,Z3044⟩⟩,⟨⟨Z398,Z4196,(R (R Z7603 u83 83) u99 99),Z398⟩,⟨Z1519,Z4920,Z1519,Z1519⟩,⟨(R u112 Z2279 112),Z5611,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3260,(R Z6773 u116 116),Z3260,Z3260⟩⟩,⟨⟨(R (R u13 (R (R Z643 u5 5) u9 9) 13) u29 29),Z4354,Z7830,(R (R u13 (R (R Z643 u5 5) u9 9) 13) u29 29)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5064,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2431 112),(R Z5977 u83 83),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3489,(R (R Z6983 u89 89) u99 99),Z3489,Z3489⟩⟩,⟨⟨Z999,(R Z4546 u29 29),Z999,Z999⟩,⟨(R u118 Z1962 118),Z5188,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨(R u118 (R Z2781 u117 117) 118),Z6226,(R u118 (R Z2781 u117 117) 118),(R u118 (R Z2781 u117 117) 118)⟩,⟨Z3724,(R Z7217 u83 83),Z3724,Z3724⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3761,(R Z7224 u83 83),(R u65 Z20 65)⟩,⟨Z1010,Z4562,Z1010,Z1010⟩,⟨(R u118 Z1969 118),Z5212,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R u119 Z2821 119),Z6253,(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨Z258,Z4030,(R Z7377 u116 116),Z258⟩,⟨Z1321,Z4736,Z1321,Z1321⟩,⟨Z2166,Z5385,Z2166,Z2166⟩,⟨(R Z3051 u115 115),(R Z6570 u99 99),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z459,Z4206,(R Z7610 u83 83),Z459⟩,⟨(R u32 Z1534 32),Z4931,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2287 112),Z5632,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z6796 u82 82),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R u13 Z678 13),Z4374,(R u13 Z678 13),(R u13 Z678 13)⟩,⟨Z1730,Z5072,Z1730,Z1730⟩,⟨(R u112 Z2436 112),Z5998,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3510,(R Z6995 u116 116),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3859,(R Z7258 u99 99),(R u1 Z45 1)⟩,⟨(R u21 Z1100 21),Z4602,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R Z2025 u99 99),(R Z5261 u29 29),(R Z2025 u99 99),(R Z2025 u99 99)⟩,⟨(R u119 (R u118 Z2870 118) 119),(R Z6373 u82 82),(R u119 (R u118 Z2870 118) 119),(R u119 (R u118 Z2870 118) 119)⟩⟩,⟨⟨Z292,Z4074,(R (R (R Z7516 u82 82) u89 89) u116 116),Z292⟩,⟨Z1373,Z4771,Z1373,Z1373⟩,⟨Z2185,Z5431,Z2185,Z2185⟩,⟨Z3108,Z6642,Z3108,Z3108⟩⟩,⟨⟨(R Z509 u73 73),Z4246,(R (R Z7698 u89 89) u99 99),(R Z509 u73 73)⟩,⟨(R u32 Z1579 32),Z4961,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2338,Z5675,Z2338,Z2338⟩,⟨Z3339,(R Z6829 u89 89),Z3339,Z3339⟩⟩,⟨⟨(R u13 Z737 13),(R Z4426 u29 29),(R u13 Z737 13),(R u13 Z737 13)⟩,⟨Z1783,Z5093,Z1783,Z1783⟩,⟨(R u112 Z2473 112),(R Z6065 u99 99),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3560,Z7060,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3878,(R (R Z7311 u82 82) u99 99),(R u1 Z103 1)⟩,⟨(R u32 Z1203 32),Z4650,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u112 Z2067 112),Z5318,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2973,(R (R Z6415 u83 83) u99 99),Z2973,Z2973⟩⟩,⟨⟨(R Z326 u5 5),Z4124,(R Z7543 u82 82),(R Z326 u5 5)⟩,⟨(R u32 Z1414 32),Z4819,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2219,Z5474,Z2219,Z2219⟩,⟨Z3165,(R Z6725 u116 116),Z3165,Z3165⟩⟩,⟨⟨Z548,Z4282,(R Z7731 u89 89),Z548⟩,⟨(R u32 Z1629 32),(R Z5004 u29 29),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2363 48),(R Z5746 u29 29),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3417,(R Z6871 u116 116),Z3417,Z3417⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4466,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1869 u99 99) u116 116),Z5131,(R (R Z1869 u99 99) u116 116),(R (R Z1869 u99 99) u116 116)⟩,⟨(R u113 Z2520 113),Z6130,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3641,Z7145,Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z179,Z3990,(R (R Z7347 u89 89) u116 116),Z179⟩,⟨(R u96 Z1242 96),Z4690,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R Z2133 u73 73),Z5356,(R Z2133 u73 73),(R Z2133 u73 73)⟩,⟨Z3009,(R (R Z6512 u89 89) u116 116),Z3009,Z3009⟩⟩,⟨⟨Z377,Z4162,(R (R Z7587 u83 83) u89 89),Z377⟩,⟨(R u96 Z1452 96),Z4907,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2249 48),(R Z5587 u29 29),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3233 u55 55),(R Z6758 u116 116),(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩,⟨⟨Z599,(R Z4328 u29 29),(R Z7781 u99 99),Z599⟩,⟨(R u96 Z1648 96),Z5038,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2404 48),Z5833,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3452,(R (R Z6948 u82 82) u89 89),Z3452,Z3452⟩⟩,⟨⟨Z944,(R Z4516 u29 29),Z944,Z944⟩,⟨Z1929,Z5159,Z1929,Z1929⟩,⟨Z2646,Z6194,Z2646,Z2646⟩,⟨Z3701,(R (R Z7202 u82 82) u83 83),Z3701,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3823,(R Z7240 u89 89),(R u65 Z30 65)⟩,⟨(R (R (R Z1037 u82 82) u83 83) u116 116),Z4570,(R (R (R Z1037 u82 82) u83 83) u116 116),(R (R (R Z1037 u82 82) u83 83) u116 116)⟩,⟨Z1990,(R Z5224 u29 29),Z1990,Z1990⟩,⟨(R u119 (R (R Z2834 u115 115) u117 117) 119),(R Z6270 u116 116),(R u119 (R (R Z2834 u115 115) u117 117) 119),(R u119 (R (R Z2834 u115 115) u117 117) 119)⟩⟩,⟨⟨Z264,Z4042,(R Z7386 u116 116),Z264⟩,⟨Z1352,Z4744,Z1352,Z1352⟩,⟨Z2170,Z5397,Z2170,Z2170⟩,⟨Z3077,(R (R Z6580 u99 99) u116 116),Z3077,Z3077⟩⟩,⟨⟨Z473,Z4216,(R Z7616 u83 83),Z473⟩,⟨(R u96 Z1548 96),(R Z4941 u29 29),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u13 Z2304 13),Z5642,(R u13 Z2304 13),(R u13 Z2304 13)⟩,⟨Z3317,(R (R Z6800 u82 82) u116 116),Z3317,Z3317⟩⟩,⟨⟨Z714,Z4390,Z714,Z714⟩,⟨Z1749,Z5078,Z1749,Z1749⟩,⟨(R u48 Z2457 48),Z6029,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3521,(R Z7024 u116 116),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3863,Z7265,(R u65 Z66 65)⟩,⟨(R u118 Z1137 118),Z4614,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R u48 Z2038 48),(R Z5265 u29 29),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u113 Z2927 113),(R Z6389 u82 82),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z296,Z4084,(R (R Z7522 u82 82) u99 99),Z296⟩,⟨Z1380,Z4777,Z1380,Z1380⟩,⟨Z2189,Z5437,Z2189,Z2189⟩,⟨Z3134,(R Z6664 u116 116),Z3134,Z3134⟩⟩,⟨⟨Z518,Z4256,(R Z7705 u89 89),Z518⟩,⟨(R u96 Z1599 96),(R Z4980 u29 29),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R Z2345 u77 77),(R Z5719 u29 29),(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3359,(R Z6836 u89 89),Z3359,Z3359⟩⟩,⟨⟨Z749,Z4434,Z749,Z749⟩,⟨Z1821,Z5101,Z1821,Z1821⟩,⟨(R u112 Z2477 112),(R Z6077 u116 116),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3572,(R (R Z7089 u82 82) u116 116),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z146,Z3882,(R Z7317 u82 82),Z146⟩,⟨(R u32 Z1212 32),Z4658,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u112 Z2074 112),Z5331,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2985,(R Z6422 u83 83),Z2985,Z2985⟩⟩,⟨⟨Z335,Z4132,(R Z7550 u82 82),Z335⟩,⟨(R u32 Z1424 32),Z4860,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2231,Z5488,Z2231,Z2231⟩,⟨(R Z3182 u54 54),(R Z6739 u99 99),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z4294,Z7741,(R (R Z562 u67 67) u73 73)⟩,⟨(R u32 Z1634 32),(R Z5011 u29 29),(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u112 Z2377 112),Z5768,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3432,(R Z6890 u89 89),Z3432,Z3432⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4478,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R Z5141 u29 29),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2556 113),Z6142,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3660,Z7156,Z3660,Z3660⟩⟩⟩,⟨⟨⟨Z185,Z4002,Z7354,Z185⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z4698,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2138,(R Z5368 u29 29),Z2138,Z2138⟩,⟨(R u51 Z3019 51),(R Z6535 u99 99),(R u51 Z3019 51),(R u51 Z3019 51)⟩⟩,⟨⟨Z382,Z4172,(R (R Z7591 u83 83) u116 116),Z382⟩,⟨Z1463,Z4912,Z1463,Z1463⟩,⟨(R u48 Z2259 48),Z5597,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u119 Z3248 119),(R Z6765 u82 82),(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩,⟨⟨Z606,Z4336,(R Z7794 u99 99),Z606⟩,⟨(R u96 Z1652 96),Z5043,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2408 48),Z5887,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3460,(R Z6957 u82 82),Z3460,Z3460⟩⟩,⟨⟨(R u51 Z955 51),(R Z4530 u29 29),(R u51 Z955 51),(R u51 Z955 51)⟩,⟨Z1951,Z5172,Z1951,Z1951⟩,⟨(R u118 Z2772 118),Z6205,(R u118 Z2772 118),(R u118 Z2772 118)⟩,⟨Z3708,(R Z7207 u82 82),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3830,(R Z7246 u89 89),(R u1 Z37 1)⟩,⟨(R (R Z1041 u82 82) u116 116),Z4582,(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,⟨(R Z2002 u55 55),(R Z5236 u29 29),(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R u119 (R (R Z2839 u115 115) u117 117) 119),(R (R Z6350 u82 82) u83 83),(R u119 (R (R Z2839 u115 115) u117 117) 119),(R u119 (R (R Z2839 u115 115) u117 117) 119)⟩⟩,⟨⟨(R Z272 u5 5),Z4054,(R (R Z7491 u82 82) u83 83),(R Z272 u5 5)⟩,⟨(R (R Z1357 u82 82) u89 89),Z4752,(R (R Z1357 u82 82) u89 89),(R (R Z1357 u82 82) u89 89)⟩,⟨Z2177,Z5403,Z2177,Z2177⟩,⟨Z3088,(R Z6596 u99 99),Z3088,Z3088⟩⟩,⟨⟨(R Z484 u9 9),Z4226,(R (R Z7622 u83 83) u116 116),(R Z484 u9 9)⟩,⟨(R u96 Z1558 96),Z4951,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u13 Z2314 13),(R Z5656 u29 29),(R u13 Z2314 13),(R u13 Z2314 13)⟩,⟨Z3324,(R Z6808 u83 83),Z3324,Z3324⟩⟩,⟨⟨(R Z718 u77 77),Z4400,(R Z718 u77 77),(R Z718 u77 77)⟩,⟨Z1761,Z5082,Z1761,Z1761⟩,⟨(R u48 Z2462 48),Z6037,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3528,(R Z7042 u89 89),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3869,Z7275,(R u1 Z89 1)⟩,⟨(R u21 Z1149 21),Z4624,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u48 Z2045 48),Z5270,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2946,(R Z6394 u82 82),Z2946,Z2946⟩⟩,⟨⟨Z300,Z4096,(R Z7528 u82 82),Z300⟩,⟨Z1405,Z4789,Z1405,Z1405⟩,⟨Z2204,Z5448,Z2204,Z2204⟩,⟨Z3141,(R Z6672 u116 116),Z3141,Z3141⟩⟩,⟨⟨Z530,Z4266,(R Z7711 u89 89),Z530⟩,⟨(R u96 Z1603 96),Z4985,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2349 48),(R Z5732 u29 29),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3385,(R Z6842 u116 116),Z3385,Z3385⟩⟩,⟨⟨(R Z771 u77 77),Z4444,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨Z1837,Z5117,Z1837,Z1837⟩,⟨(R u112 Z2483 112),Z6094,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3616,(R Z7105 u83 83),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z156,Z3886,(R (R Z7323 u83 83) u99 99),Z156⟩,⟨(R u32 Z1219 32),Z4670,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2084,Z5343,Z2084,Z2084⟩,⟨Z2993,(R Z6446 u83 83),Z2993,Z2993⟩⟩,⟨⟨(R Z348 u67 67),Z4142,(R Z7565 u82 82),(R Z348 u67 67)⟩,⟨(R u32 Z1431 32),Z4864,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2238,Z5498,Z2238,Z2238⟩,⟨Z3191,Z6746,Z3191,Z3191⟩⟩,⟨⟨Z586,Z4306,Z7752,Z586⟩,⟨(R u32 Z1639 32),Z5016,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2387 112),Z5777,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3437,Z6907,Z3437,Z3437⟩⟩,⟨⟨Z897,Z4490,Z897,Z897⟩,⟨Z1906,(R Z5146 u29 29),Z1906,Z1906⟩,⟨(R u51 (R u49 Z2589 49) 51),Z6162,(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩,⟨Z3670,(R Z7175 u83 83),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4012,Z7361,(R Z189 u67 67)⟩,⟨Z1309,Z4710,Z1309,Z1309⟩,⟨Z2146,Z5376,Z2146,Z2146⟩,⟨Z3031,Z6543,Z3031,Z3031⟩⟩,⟨⟨Z389,Z4186,(R (R Z7598 u83 83) u99 99),Z389⟩,⟨(R (R Z1516 u77 77) u85 85),Z4916,(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨(R u112 Z2273 112),(R Z5603 u29 29),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u119 Z3252 119),(R Z6770 u99 99),(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩,⟨⟨Z617,Z4346,Z7817,Z617⟩,⟨(R u96 Z1658 96),Z5059,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2428 112),Z5962,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3465,(R (R Z6965 u83 83) u116 116),Z3465,Z3465⟩⟩,⟨⟨Z991,(R Z4538 u29 29),Z991,Z991⟩,⟨(R u118 Z1958 118),Z5179,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u118 Z2777 118),Z6221,(R u118 Z2777 118),(R u118 Z2777 118)⟩,⟨Z3719,(R Z7213 u82 82),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3848,Z7250,(R u1 Z41 1)⟩,⟨(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u29 29) u53 53),Z4594,(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u29 29) u53 53),(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u29 29) u53 53)⟩,⟨(R u119 Z2017 119),Z5248,(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨(R (R Z2864 u54 54) u55 55),(R (R Z6365 u82 82) u99 99),(R (R Z2864 u54 54) u55 55),(R (R Z2864 u54 54) u55 55)⟩⟩,⟨⟨Z283,Z4064,(R (R Z7499 u82 82) u83 83),Z283⟩,⟨Z1362,Z4761,Z1362,Z1362⟩,⟨Z2181,Z5411,Z2181,Z2181⟩,⟨Z3101,Z6622,Z3101,Z3101⟩⟩,⟨⟨Z504,Z4234,(R (R Z7691 u89 89) u116 116),Z504⟩,⟨Z1570,Z4957,Z1570,Z1570⟩,⟨Z2329,Z5666,Z2329,Z2329⟩,⟨Z3328,(R (R Z6812 u83 83) u116 116),Z3328,Z3328⟩⟩,⟨⟨Z723,Z4414,Z723,Z723⟩,⟨Z1772,Z5089,Z1772,Z1772⟩,⟨(R u48 Z2467 48),(R Z6050 u83 83),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3543,(R Z7054 u82 82),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3874,Z7290,(R u1 Z99 1)⟩,⟨(R u119 Z1184 119),Z4634,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨(R u112 Z2058 112),Z5279,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2965,(R (R Z6407 u83 83) u89 89),Z2965,Z2965⟩⟩,⟨⟨Z310,Z4110,(R (R Z7537 u82 82) u99 99),Z310⟩,⟨(R (R Z1410 u83 83) u89 89),Z4797,(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,⟨Z2211,(R Z5458 u29 29),Z2211,Z2211⟩,⟨(R Z3155 u117 117),(R Z6717 u82 82),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R Z534 u9 9),Z4274,(R (R Z7720 u89 89) u116 116),(R Z534 u9 9)⟩,⟨(R u96 Z1607 96),Z4996,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2359 48),(R Z5742 u29 29),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3395,(R Z6857 u116 116),Z3395,Z3395⟩⟩,⟨⟨Z775,Z4452,Z775,Z775⟩,⟨(R (R Z1865 u99 99) u116 116),Z5122,(R (R Z1865 u99 99) u116 116),(R (R Z1865 u99 99) u116 116)⟩,⟨(R u113 Z2509 113),(R Z6114 u82 82),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3620,(R Z7128 u99 99),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z161,Z3982,(R Z7330 u83 83),Z161⟩,⟨(R u96 Z1235 96),Z4680,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z5351,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z2999,(R (R Z6500 u89 89) u99 99),Z2999,Z2999⟩⟩,⟨⟨Z353,Z4152,(R (R Z7581 u83 83) u89 89),Z353⟩,⟨(R u96 Z1445 96),Z4899,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2242,Z5543,Z2242,Z2242⟩,⟨(R u118 Z3202 118),(R Z6753 u89 89),(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩,⟨⟨Z591,Z4318,(R (R Z7770 u99 99) u116 116),Z591⟩,⟨(R u96 Z1644 96),Z5029,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2399,Z5802,Z2399,Z2399⟩,⟨Z3446,Z6915,Z3446,Z3446⟩⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z4502,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨(R Z1922 u117 117),Z5151,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u51 Z2634 51),(R Z6182 u83 83),(R u51 Z2634 51),(R u51 Z2634 51)⟩,⟨Z3680,Z7181,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4022,(R Z7368 u99 99),(R u65 Z221 65)⟩,⟨Z1314,Z4730,Z1314,Z1314⟩,⟨Z2161,Z5381,Z2161,Z2161⟩,⟨(R Z3046 u115 115),Z6558,(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨Z401,Z4198,(R (R Z7604 u83 83) u99 99),Z401⟩,⟨(R u32 Z1530 32),Z4922,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2280 112),Z5616,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z6777,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R (R u13 (R (R Z644 u5 5) u9 9) 13) u29 29),Z4358,Z7832,(R (R u13 (R (R Z644 u5 5) u9 9) 13) u29 29)⟩,⟨Z1712,Z5065,Z1712,Z1712⟩,⟨(R u112 Z2432 112),(R Z5979 u83 83),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3491,(R (R Z6986 u89 89) u116 116),Z3491,Z3491⟩⟩,⟨⟨Z1001,(R Z4550 u29 29),Z1001,Z1001⟩,⟨Z1963,Z5195,Z1963,Z1963⟩,⟨(R u118 (R Z2782 u117 117) 118),Z6230,(R u118 (R Z2782 u117 117) 118),(R u118 (R Z2782 u117 117) 118)⟩,⟨Z3756,(R (R Z7218 u83 83) u99 99),Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3762,(R Z7225 u83 83),(R u65 Z22 65)⟩,⟨Z1014,Z4564,Z1014,Z1014⟩,⟨(R u118 Z1970 118),Z5213,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R u119 Z2822 119),Z6254,(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨Z261,Z4032,Z7380,Z261⟩,⟨Z1327,(R Z4740 u29 29),Z1327,Z1327⟩,⟨Z2167,Z5389,Z2167,Z2167⟩,⟨Z3052,(R Z6571 u99 99),Z3052,Z3052⟩⟩,⟨⟨Z470,(R Z4210 u29 29),(R Z7611 u83 83),Z470⟩,⟨(R u32 Z1535 32),Z4937,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2292,Z5633,Z2292,Z2292⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z6797 u82 82) u99 99),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u13 Z679 13),(R Z4378 u29 29),(R u13 Z679 13),(R u13 Z679 13)⟩,⟨(R (R Z1735 u33 33) u50 50),Z5073,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u112 Z2437 112),(R Z6005 u116 116),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3514,(R (R Z7003 u99 99) u116 116),Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3860,(R (R Z7259 u99 99) u116 116),(R u65 Z62 65)⟩,⟨(R u21 Z1101 21),Z4604,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z2030,(R Z5262 u29 29),Z2030,Z2030⟩,⟨(R u119 Z2876 119),(R (R Z6377 u82 82) u116 116),(R u119 Z2876 119),(R u119 Z2876 119)⟩⟩,⟨⟨Z293,(R Z4078 u29 29),(R (R Z7519 u82 82) u89 89),Z293⟩,⟨Z1374,(R Z4773 u29 29),Z1374,Z1374⟩,⟨Z2186,(R Z5432 u29 29),Z2186,Z2186⟩,⟨(R (R (R Z3130 u29 29) u53 53) u57 57),Z6646,(R (R (R Z3130 u29 29) u53 53) u57 57),(R (R (R Z3130 u29 29) u53 53) u57 57)⟩⟩,⟨⟨(R Z510 u73 73),Z4248,(R (R (R Z7699 u89 89) u99 99) u116 116),(R Z510 u73 73)⟩,⟨(R u32 Z1580 32),Z4965,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2342,(R Z5711 u29 29),Z2342,Z2342⟩,⟨Z3340,(R (R Z6830 u89 89) u99 99),Z3340,Z3340⟩⟩,⟨⟨(R u13 Z738 13),(R Z4428 u29 29),(R u13 Z738 13),(R u13 Z738 13)⟩,⟨(R u51 Z1784 51),Z5095,(R u51 Z1784 51),(R u51 Z1784 51)⟩,⟨(R u112 Z2474 112),(R Z6066 u99 99),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3561,Z7066,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3879,(R Z7312 u82 82),(R u1 Z104 1)⟩,⟨(R u32 Z1206 32),Z4652,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u112 Z2070 112),Z5320,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2978,(R Z6417 u83 83),Z2978,Z2978⟩⟩,⟨⟨Z328,Z4126,(R Z7545 u82 82),Z328⟩,⟨(R u32 Z1418 32),Z4829,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2225,Z5475,Z2225,Z2225⟩,⟨(R Z3179 u54 54),Z6732,(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩,⟨⟨Z557,Z4286,(R Z7733 u99 99),Z557⟩,⟨(R u32 Z1630 32),(R Z5005 u29 29),(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2364 48),(R Z5747 u29 29),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3418,(R Z6872 u116 116),Z3418,Z3418⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4468,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R Z1870 u116 116),(R Z5138 u29 29),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R (R (R u113 Z2521 113) u115 115) u117 117),(R Z6133 u99 99),(R (R (R u113 Z2521 113) u115 115) u117 117),(R (R (R u113 Z2521 113) u115 115) u117 117)⟩,⟨Z3654,Z7151,Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z180,Z3994,(R Z7350 u89 89),Z180⟩,⟨(R u96 Z1244 96),Z4692,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R Z2134 u73 73),Z5357,(R Z2134 u73 73),(R Z2134 u73 73)⟩,⟨(R u51 Z3016 51),(R Z6525 u89 89),(R u51 Z3016 51),(R u51 Z3016 51)⟩⟩,⟨⟨Z378,Z4164,(R (R Z7588 u83 83) u99 99),Z378⟩,⟨(R u96 Z1456 96),Z4908,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2253 48),Z5589,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3234,Z6761,Z3234,Z3234⟩⟩,⟨⟨Z600,Z4330,(R (R Z7784 u99 99) u116 116),Z600⟩,⟨(R u96 Z1649 96),Z5040,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2405 48),Z5839,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3454,(R (R Z6950 u82 82) u99 99),Z3454,Z3454⟩⟩,⟨⟨(R u51 Z945 51),(R Z4518 u29 29),(R u51 Z945 51),(R u51 Z945 51)⟩,⟨Z1931,Z5160,Z1931,Z1931⟩,⟨Z2647,(R Z6197 u99 99),Z2647,Z2647⟩,⟨Z3703,(R (R Z7204 u82 82) u89 89),Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u73 73),Z3826,(R Z7241 u89 89),(R (R (R u65 Z34 65) u67 67) u73 73)⟩,⟨(R (R (R Z1038 u82 82) u83 83) u116 116),Z4572,(R (R (R Z1038 u82 82) u83 83) u116 116),(R (R (R Z1038 u82 82) u83 83) u116 116)⟩,⟨Z1992,Z5225,Z1992,Z1992⟩,⟨(R u119 (R (R Z2835 u115 115) u117 117) 119),(R Z6272 u116 116),(R u119 (R (R Z2835 u115 115) u117 117) 119),(R u119 (R (R Z2835 u115 115) u117 117) 119)⟩⟩,⟨⟨Z267,Z4046,Z7395,Z267⟩,⟨(R (R Z1354 u82 82) u89 89),Z4745,(R (R Z1354 u82 82) u89 89),(R (R Z1354 u82 82) u89 89)⟩,⟨Z2171,Z5398,Z2171,Z2171⟩,⟨Z3078,(R Z6590 u99 99),Z3078,Z3078⟩⟩,⟨⟨Z475,Z4218,(R Z7617 u83 83),Z475⟩,⟨(R u96 Z1549 96),Z4942,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u13 Z2305 13),Z5646,(R u13 Z2305 13),(R u13 Z2305 13)⟩,⟨Z3320,(R Z6803 u82 82),Z3320,Z3320⟩⟩,⟨⟨Z715,Z4394,Z715,Z715⟩,⟨Z1755,Z5079,Z1755,Z1755⟩,⟨(R u48 Z2458 48),Z6030,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3522,(R Z7025 u116 116),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3864,Z7269,(R u65 Z68 65)⟩,⟨(R u118 Z1141 118),Z4616,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R u48 Z2039 48),(R Z5266 u29 29),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u113 Z2930 113),(R Z6390 u82 82),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z297,Z4086,(R Z7523 u82 82),Z297⟩,⟨Z1381,Z4778,Z1381,Z1381⟩,⟨Z2198,Z5442,Z2198,Z2198⟩,⟨Z3135,(R Z6665 u116 116),Z3135,Z3135⟩⟩,⟨⟨Z519,Z4258,(R (R Z7706 u89 89) u116 116),Z519⟩,⟨(R u96 Z1600 96),Z4981,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R Z2346 u77 77),(R Z5720 u29 29),(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨Z3375,(R Z6837 u89 89),Z3375,Z3375⟩⟩,⟨⟨Z767,Z4436,Z767,Z767⟩,⟨Z1822,(R Z5104 u29 29),Z1822,Z1822⟩,⟨(R u112 Z2478 112),(R Z6078 u116 116),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3613,(R Z7093 u82 82),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z147,Z3883,(R Z7318 u82 82),Z147⟩,⟨(R u32 Z1215 32),Z4662,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2076 112),Z5333,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2988,(R (R Z6425 u83 83) u116 116),Z2988,Z2988⟩⟩,⟨⟨Z336,Z4134,(R Z7551 u82 82),Z336⟩,⟨(R u32 Z1425 32),Z4861,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2234,Z5489,Z2234,Z2234⟩,⟨(R Z3184 u54 54),Z6741,(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z4296,Z7745,(R (R Z564 u67 67) u73 73)⟩,⟨(R u32 Z1636 32),Z5013,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2378 112),Z5770,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3433,Z6899,Z3433,Z3433⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4482,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R Z5143 u29 29),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u51 (R u49 Z2577 49) 51),(R Z6146 u116 116),(R u51 (R u49 Z2577 49) 51),(R u51 (R u49 Z2577 49) 51)⟩,⟨Z3661,Z7157,Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z186,(R Z4006 u29 29),Z7355,Z186⟩,⟨(R (R (R (R Z1279 u9 9) u17 17) u29 29) u57 57),Z4702,(R (R (R (R Z1279 u9 9) u17 17) u29 29) u57 57),(R (R (R (R Z1279 u9 9) u17 17) u29 29) u57 57)⟩,⟨Z2141,(R Z5372 u29 29),Z2141,Z2141⟩,⟨Z3026,(R Z6536 u99 99),Z3026,Z3026⟩⟩,⟨⟨Z383,Z4174,(R Z7594 u83 83),Z383⟩,⟨(R (R (R Z1513 u77 77) u85 85) u89 89),Z4913,(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,⟨(R u48 Z2260 48),(R Z5598 u29 29),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3249,(R Z6766 u83 83),Z3249,Z3249⟩⟩,⟨⟨Z611,Z4338,(R Z7796 u99 99),Z611⟩,⟨(R u96 Z1653 96),Z5052,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2409 48),Z5954,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3462,(R (R Z6960 u83 83) u89 89),Z3462,Z3462⟩⟩,⟨⟨(R u51 Z956 51),(R Z4532 u29 29),(R u51 Z956 51),(R u51 Z956 51)⟩,⟨(R u118 Z1953 118),Z5173,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R u118 Z2774 118),Z6206,(R u118 Z2774 118),(R u118 Z2774 118)⟩,⟨Z3710,(R Z7208 u82 82),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3831,(R Z7247 u89 89),(R u1 Z38 1)⟩,⟨(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u29 29),Z4584,(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u29 29),(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u29 29)⟩,⟨(R u119 Z2006 119),Z5237,(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨Z2840,(R (R Z6358 u82 82) u89 89),Z2840,Z2840⟩⟩,⟨⟨Z275,Z4058,(R (R (R Z7492 u82 82) u83 83) u99 99),Z275⟩,⟨(R (R Z1358 u82 82) u89 89),(R Z4757 u29 29),(R (R Z1358 u82 82) u89 89),(R (R Z1358 u82 82) u89 89)⟩,⟨Z2178,Z5404,Z2178,Z2178⟩,⟨Z3094,(R Z6600 u99 99),Z3094,Z3094⟩⟩,⟨⟨Z497,Z4228,(R Z7630 u83 83),Z497⟩,⟨(R u96 Z1559 96),Z4953,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u13 Z2315 13),(R Z5657 u29 29),(R u13 Z2315 13),(R u13 Z2315 13)⟩,⟨Z3325,(R (R Z6809 u83 83) u99 99),Z3325,Z3325⟩⟩,⟨⟨(R Z719 u77 77),Z4402,(R Z719 u77 77),(R Z719 u77 77)⟩,⟨Z1762,Z5083,Z1762,Z1762⟩,⟨(R u48 Z2464 48),Z6038,(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3533,(R Z7044 u99 99),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3871,Z7276,(R u1 Z90 1)⟩,⟨(R u21 Z1159 21),Z4626,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨(R u48 Z2047 48),Z5271,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2958,(R Z6398 u82 82),Z2958,Z2958⟩⟩,⟨⟨Z305,Z4098,(R Z7530 u82 82),Z305⟩,⟨(R (R Z1407 u83 83) u89 89),Z4790,(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨Z2205,Z5449,Z2205,Z2205⟩,⟨Z3147,Z6701,Z3147,Z3147⟩⟩,⟨⟨Z531,Z4268,(R Z7715 u89 89),Z531⟩,⟨(R u96 Z1604 96),Z4990,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2350 48),(R Z5733 u29 29),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3392,(R (R Z6850 u99 99) u116 116),Z3392,Z3392⟩⟩,⟨⟨(R Z772 u77 77),Z4446,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨Z1843,Z5118,Z1843,Z1843⟩,⟨(R u112 Z2485 112),Z6102,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3617,(R (R Z7119 u89 89) u99 99),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z158,Z3974,(R Z7324 u83 83),Z158⟩,⟨(R u32 Z1221 32),Z4672,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R (R Z2105 u9 9) u33 33),Z5345,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z2994,(R Z6494 u89 89),Z2994,Z2994⟩⟩,⟨⟨(R Z349 u67 67),(R Z4146 u29 29),(R (R Z7578 u83 83) u89 89),(R Z349 u67 67)⟩,⟨(R u32 Z1432 32),Z4867,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R Z2239 u99 99),Z5512,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨(R u118 Z3192 118),Z6748,(R u118 Z3192 118),(R u118 Z3192 118)⟩⟩,⟨⟨Z587,Z4310,Z7753,Z587⟩,⟨(R u32 Z1640 32),Z5017,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2388 112),Z5784,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3439,(R Z6908 u99 99),Z3439,Z3439⟩⟩,⟨⟨Z900,Z4492,Z900,Z900⟩,⟨(R Z1918 u117 117),(R Z5147 u29 29),(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨(R u51 (R u49 Z2590 49) 51),Z6170,(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩,⟨Z3672,(R Z7177 u89 89),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4014,(R Z7363 u99 99),(R Z190 u67 67)⟩,⟨Z1310,Z4714,Z1310,Z1310⟩,⟨Z2156,Z5378,Z2156,Z2156⟩,⟨Z3032,(R Z6546 u116 116),Z3032,Z3032⟩⟩,⟨⟨Z391,Z4190,(R (R (R Z7599 u83 83) u99 99) u116 116),Z391⟩,⟨(R (R (R Z1517 u77 77) u85 85) u89 89),Z4917,(R (R (R Z1517 u77 77) u85 85) u89 89),(R (R (R Z1517 u77 77) u85 85) u89 89)⟩,⟨(R u112 Z2274 112),(R Z5607 u29 29),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u119 Z3254 119),Z6771,(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩,⟨⟨(R u13 Z622 13),Z4348,(R Z7820 u116 116),(R u13 Z622 13)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5062 u29 29),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2429 112),Z5966,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3467,(R Z6968 u83 83),Z3467,Z3467⟩⟩,⟨⟨Z992,(R Z4540 u29 29),Z992,Z992⟩,⟨Z1959,Z5182,Z1959,Z1959⟩,⟨(R u118 Z2779 118),Z6222,(R u118 Z2779 118),(R u118 Z2779 118)⟩,⟨Z3721,(R Z7214 u82 82),Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3849,(R Z7251 u116 116),(R u1 Z42 1)⟩,⟨Z1095,Z4596,Z1095,Z1095⟩,⟨Z2018,(R Z5258 u29 29),Z2018,Z2018⟩,⟨(R Z2865 u55 55),(R (R Z6366 u82 82) u99 99),(R Z2865 u55 55),(R Z2865 u55 55)⟩⟩,⟨⟨Z287,Z4066,(R (R Z7512 u82 82) u89 89),Z287⟩,⟨Z1363,Z4762,Z1363,Z1363⟩,⟨Z2182,Z5413,Z2182,Z2182⟩,⟨(R Z3103 u116 116),Z6626,(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨(R Z506 u73 73),Z4236,(R Z7694 u89 89),(R Z506 u73 73)⟩,⟨Z1572,Z4958,Z1572,Z1572⟩,⟨Z2332,Z5667,Z2332,Z2332⟩,⟨Z3333,(R Z6815 u83 83),Z3333,Z3333⟩⟩,⟨⟨Z724,Z4418,Z724,Z724⟩,⟨(R u51 Z1773 51),Z5090,(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R u48 Z2469 48),(R Z6058 u89 89),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3553,(R Z7055 u83 83),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3875,Z7291,(R u1 Z100 1)⟩,⟨(R u119 Z1194 119),Z4638,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨(R u112 Z2061 112),Z5298,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z6410 u83 83),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z317,Z4114,(R (R Z7538 u82 82) u99 99),Z317⟩,⟨(R Z1411 u83 83),(R Z4802 u29 29),(R Z1411 u83 83),(R Z1411 u83 83)⟩,⟨Z2212,(R Z5459 u29 29),Z2212,Z2212⟩,⟨(R Z3156 u117 117),(R Z6718 u83 83),(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨Z537,Z4276,(R (R Z7721 u89 89) u116 116),Z537⟩,⟨(R u96 Z1608 96),Z4997,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2360 48),(R Z5743 u29 29),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3397,(R Z6863 u116 116),Z3397,Z3397⟩⟩,⟨⟨Z777,Z4454,Z777,Z777⟩,⟨(R Z1866 u99 99),Z5126,(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨(R u113 Z2510 113),(R Z6115 u82 82),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3632,(R (R Z7139 u99 99) u116 116),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z164,Z3984,(R Z7331 u83 83),Z164⟩,⟨(R u96 Z1236 96),Z4682,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2110,(R Z5352 u29 29),Z2110,Z2110⟩,⟨(R u51 Z3004 51),(R Z6501 u89 89),(R u51 Z3004 51),(R u51 Z3004 51)⟩⟩,⟨⟨Z366,Z4154,(R (R (R Z7582 u83 83) u89 89) u116 116),Z366⟩,⟨(R u96 Z1446 96),Z4904,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2243 48),Z5544,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u118 Z3204 118),Z6754,(R u118 Z3204 118),(R u118 Z3204 118)⟩⟩,⟨⟨Z593,Z4320,(R Z7775 u99 99),Z593⟩,⟨(R u96 Z1645 96),Z5030,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2401,Z5806,Z2401,Z2401⟩,⟨Z3447,(R Z6926 u116 116),Z3447,Z3447⟩⟩,⟨⟨Z941,Z4506,Z941,Z941⟩,⟨(R Z1923 u117 117),Z5153,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u51 Z2636 51),(R Z6184 u83 83),(R u51 Z2636 51),(R u51 Z2636 51)⟩,⟨Z3683,(R Z7182 u116 116),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4024,Z7370,(R u65 Z227 65)⟩,⟨Z1315,Z4732,Z1315,Z1315⟩,⟨Z2162,Z5382,Z2162,Z2162⟩,⟨(R Z3047 u115 115),Z6561,(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z403,Z4200,(R Z7605 u83 83),Z403⟩,⟨(R u32 Z1531 32),Z4924,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2281 112),Z5618,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z6778,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z671,Z4362,Z671,Z671⟩,⟨Z1723,Z5067,Z1723,Z1723⟩,⟨(R u112 Z2433 112),(R Z5986 u89 89),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3493,(R Z6989 u89 89),Z3493,Z3493⟩⟩,⟨⟨Z1002,Z4554,Z1002,Z1002⟩,⟨(R u118 Z1966 118),Z5198,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R u118 (R Z2783 u117 117) 118),(R Z6237 u82 82),(R u118 (R Z2783 u117 117) 118),(R u118 (R Z2783 u117 117) 118)⟩,⟨Z3758,(R Z7219 u83 83),Z3758,Z3758⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3763,(R Z7238 u89 89),(R u65 Z23 65)⟩,⟨Z1015,Z4566,Z1015,Z1015⟩,⟨Z1972,Z5214,Z1972,Z1972⟩,⟨(R u119 Z2823 119),Z6255,(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨Z262,Z4034,Z7381,Z262⟩,⟨Z1330,Z4741,Z1330,Z1330⟩,⟨Z2168,Z5393,Z2168,Z2168⟩,⟨Z3054,(R Z6574 u99 99),Z3054,Z3054⟩⟩,⟨⟨Z471,(R Z4212 u29 29),(R (R Z7612 u83 83) u116 116),Z471⟩,⟨(R u96 Z1546 96),Z4939,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2295,Z5635,Z2295,Z2295⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z6798 u82 82),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u13 Z680 13),Z4382,(R u13 Z680 13),(R u13 Z680 13)⟩,⟨(R (R Z1736 u33 33) u50 50),Z5075,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨Z2453,(R Z6006 u116 116),Z2453,Z2453⟩,⟨Z3515,(R Z7006 u99 99),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3861,(R Z7262 u99 99),(R u65 Z63 65)⟩,⟨Z1107,Z4606,Z1107,Z1107⟩,⟨(R u48 Z2032 48),(R Z5263 u29 29),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u113 Z2921 113),(R (R Z6378 u82 82) u116 116),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z294,(R Z4080 u29 29),(R (R Z7520 u82 82) u89 89),Z294⟩,⟨Z1375,Z4774,Z1375,Z1375⟩,⟨Z2187,Z5434,Z2187,Z2187⟩,⟨(R (R (R Z3131 u29 29) u53 53) u57 57),Z6650,(R (R (R Z3131 u29 29) u53 53) u57 57),(R (R (R Z3131 u29 29) u53 53) u57 57)⟩⟩,⟨⟨Z512,Z4250,(R (R Z7702 u89 89) u99 99),Z512⟩,⟨(R u32 Z1581 32),Z4972,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R Z2343 u77 77),(R Z5712 u29 29),(R Z2343 u77 77),(R Z2343 u77 77)⟩,⟨Z3351,(R Z6832 u89 89),Z3351,Z3351⟩⟩,⟨⟨(R u13 Z739 13),Z4430,(R u13 Z739 13),(R u13 Z739 13)⟩,⟨(R u51 Z1785 51),Z5096,(R u51 Z1785 51),(R u51 Z1785 51)⟩,⟨(R u112 Z2475 112),(R Z6068 u99 99),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3564,Z7067,Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z113,Z3880,(R Z7313 u82 82),Z113⟩,⟨(R u32 Z1209 32),Z4654,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2071 112),Z5321,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2982,(R Z6418 u83 83),Z2982,Z2982⟩⟩,⟨⟨Z330,Z4128,(R (R Z7546 u82 82) u116 116),Z330⟩,⟨(R u32 Z1419 32),(R Z4849 u29 29),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2227,Z5476,Z2227,Z2227⟩,⟨(R Z3180 u54 54),(R Z6735 u83 83),(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z4288,(R (R Z7735 u99 99) u116 116),(R (R Z559 u67 67) u73 73)⟩,⟨(R u32 Z1632 32),(R Z5006 u29 29),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2375 112),Z5761,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3424,(R Z6887 u82 82),Z3424,Z3424⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z4470 u29 29),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1871,(R Z5139 u29 29),Z1871,Z1871⟩,⟨(R u118 (R u113 Z2553 113) 118),(R Z6134 u99 99),(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩,⟨Z3656,(R Z7152 u116 116),Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z182,Z3998,(R Z7351 u89 89),Z182⟩,⟨(R u96 Z1245 96),Z4694,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R Z2135 u73 73),(R Z5363 u29 29),(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨(R u51 Z3017 51),(R Z6533 u99 99),(R u51 Z3017 51),(R u51 Z3017 51)⟩⟩,⟨⟨Z379,Z4166,(R Z7589 u83 83),Z379⟩,⟨(R u96 Z1457 96),(R Z4910 u29 29),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2254 48),Z5591,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z3235 u55 55),Z6762,(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨Z601,Z4332,(R (R Z7785 u99 99) u116 116),Z601⟩,⟨(R u96 Z1650 96),Z5041,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2406 48),Z5848,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3455,(R (R Z6953 u82 82) u116 116),Z3455,Z3455⟩⟩,⟨⟨(R u51 Z946 51),(R Z4522 u29 29),(R u51 Z946 51),(R u51 Z946 51)⟩,⟨(R Z1948 u54 54),Z5164,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨Z2648,(R Z6198 u99 99),Z2648,Z2648⟩,⟨Z3704,(R Z7205 u82 82),Z3704,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3828,(R (R Z7242 u89 89) u116 116),Z35⟩,⟨(R (R (R Z1039 u82 82) u83 83) u116 116),Z4574,(R (R (R Z1039 u82 82) u83 83) u116 116),(R (R (R Z1039 u82 82) u83 83) u116 116)⟩,⟨(R Z1998 u55 55),Z5228,(R Z1998 u55 55),(R Z1998 u55 55)⟩,⟨(R u119 (R (R Z2836 u115 115) u117 117) 119),Z6285,(R u119 (R (R Z2836 u115 115) u117 117) 119),(R u119 (R (R Z2836 u115 115) u117 117) 119)⟩⟩,⟨⟨(R Z268 u5 5),Z4050,Z7397,(R Z268 u5 5)⟩,⟨(R (R Z1355 u82 82) u89 89),Z4749,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨Z2172,Z5401,Z2172,Z2172⟩,⟨Z3081,(R Z6592 u99 99),Z3081,Z3081⟩⟩,⟨⟨Z478,Z4220,(R (R Z7620 u83 83) u116 116),Z478⟩,⟨(R u96 Z1556 96),Z4945,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2312,(R Z5653 u29 29),Z2312,Z2312⟩,⟨Z3321,(R Z6804 u82 82),Z3321,Z3321⟩⟩,⟨⟨Z716,Z4396,Z716,Z716⟩,⟨Z1759,Z5080,Z1759,Z1759⟩,⟨(R u48 Z2460 48),Z6034,(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3524,Z7034,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3866,Z7270,(R u65 Z70 65)⟩,⟨(R (R Z1142 u82 82) u85 85),Z4618,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R u48 Z2041 48),(R Z5267 u29 29),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u113 Z2933 113),(R Z6391 u82 82),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z298,Z4090,(R Z7524 u82 82),Z298⟩,⟨Z1385,Z4779,Z1385,Z1385⟩,⟨Z2202,Z5445,Z2202,Z2202⟩,⟨Z3137,(R Z6666 u116 116),Z3137,Z3137⟩⟩,⟨⟨Z522,Z4262,(R Z7709 u89 89),Z522⟩,⟨(R u96 Z1601 96),Z4982,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R Z2347 u77 77),(R Z5724 u29 29),(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨Z3376,(R Z6839 u99 99),Z3376,Z3376⟩⟩,⟨⟨Z768,Z4438,Z768,Z768⟩,⟨Z1828,Z5115,Z1828,Z1828⟩,⟨(R u112 Z2480 112),(R Z6080 u116 116),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3614,(R (R Z7098 u83 83) u99 99),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z150,Z3884,(R Z7319 u82 82),Z150⟩,⟨(R u32 Z1216 32),Z4666,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2079,Z5340,Z2079,Z2079⟩,⟨Z2989,(R (R Z6426 u83 83) u116 116),Z2989,Z2989⟩⟩,⟨⟨Z346,Z4138,(R (R Z7555 u82 82) u116 116),Z346⟩,⟨(R u32 Z1426 32),Z4862,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R Z2236 u99 99),Z5493,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨(R u118 Z3189 118),(R Z6742 u116 116),(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩,⟨⟨Z565,Z4298,Z7747,Z565⟩,⟨(R u32 Z1637 32),Z5014,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u112 Z2385 112),Z5772,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3434,(R Z6903 u82 82),Z3434,Z3434⟩⟩,⟨⟨Z894,Z4486,Z894,Z894⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R Z5144 u29 29),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u51 (R u49 Z2578 49) 51),(R Z6148 u116 116),(R u51 (R u49 Z2578 49) 51),(R u51 (R u49 Z2578 49) 51)⟩,⟨Z3665,(R Z7161 u116 116),Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z187,(R Z4008 u29 29),Z7359,Z187⟩,⟨(R (R (R (R Z1280 u9 9) u17 17) u29 29) u57 57),Z4706,(R (R (R (R Z1280 u9 9) u17 17) u29 29) u57 57),(R (R (R (R Z1280 u9 9) u17 17) u29 29) u57 57)⟩,⟨Z2144,Z5374,Z2144,Z2144⟩,⟨Z3028,Z6538,Z3028,Z3028⟩⟩,⟨⟨Z385,Z4178,(R Z7595 u83 83),Z385⟩,⟨(R (R Z1514 u85 85) u89 89),Z4914,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u48 Z2261 48),(R Z5601 u29 29),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3250,(R Z6768 u89 89),Z3250,Z3250⟩⟩,⟨⟨Z614,Z4342,Z7801,Z614⟩,⟨(R u96 Z1655 96),Z5057,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2410 48),Z5955,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3463,(R Z6961 u83 83),Z3463,Z3463⟩⟩,⟨⟨Z989,(R Z4534 u29 29),Z989,Z989⟩,⟨(R u118 Z1956 118),Z5174,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R u118 Z2775 118),Z6207,(R u118 Z2775 118),(R u118 Z2775 118)⟩,⟨Z3715,(R (R Z7209 u82 82) u116 116),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3832,(R Z7248 u99 99),(R u1 Z39 1)⟩,⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z4586,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨Z2007,Z5241,Z2007,Z2007⟩,⟨(R (R Z2861 u54 54) u55 55),(R Z6361 u82 82),(R (R Z2861 u54 54) u55 55),(R (R Z2861 u54 54) u55 55)⟩⟩,⟨⟨Z277,Z4060,(R (R (R Z7495 u82 82) u83 83) u116 116),Z277⟩,⟨(R Z1359 u82 82),Z4758,(R Z1359 u82 82),(R Z1359 u82 82)⟩,⟨Z2179,Z5406,Z2179,Z2179⟩,⟨(R Z3099 u116 116),(R Z6606 u116 116),(R Z3099 u116 116),(R Z3099 u116 116)⟩⟩,⟨⟨Z498,Z4230,(R (R Z7688 u89 89) u99 99),Z498⟩,⟨(R u96 Z1560 96),Z4954,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2326,(R Z5658 u29 29),Z2326,Z2326⟩,⟨Z3326,(R Z6810 u83 83),Z3326,Z3326⟩⟩,⟨⟨(R Z720 u77 77),Z4404,(R Z720 u77 77),(R Z720 u77 77)⟩,⟨Z1763,Z5086,Z1763,Z1763⟩,⟨(R u48 Z2465 48),(R Z6046 u82 82),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3536,Z7050,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3872,Z7277,(R u1 Z91 1)⟩,⟨(R u21 Z1160 21),Z4628,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u48 Z2048 48),Z5272,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2959,(R (R Z6405 u83 83) u89 89),Z2959,Z2959⟩⟩,⟨⟨Z308,Z4102,(R (R (R Z7533 u82 82) u99 99) u116 116),Z308⟩,⟨(R (R Z1408 u83 83) u89 89),Z4791,(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨Z2209,(R Z5454 u29 29),Z2209,Z2209⟩,⟨(R Z3152 u117 117),Z6702,(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨Z532,(R Z4270 u29 29),(R Z7716 u89 89),Z532⟩,⟨(R u96 Z1605 96),(R Z4991 u29 29),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2351 48),(R Z5737 u29 29),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3393,(R Z6853 u99 99),Z3393,Z3393⟩⟩,⟨⟨(R Z773 u77 77),Z4448,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨Z1857,Z5120,Z1857,Z1857⟩,⟨(R u112 Z2487 112),Z6105,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3618,(R (R Z7122 u89 89) u116 116),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z159,Z3976,(R Z7325 u83 83),Z159⟩,⟨(R u96 Z1229 96),Z4674,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z5346,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z2996,(R (R Z6497 u89 89) u99 99),Z2996,Z2996⟩⟩,⟨⟨(R Z351 u67 67),(R Z4148 u29 29),(R (R (R Z7579 u83 83) u89 89) u99 99),(R Z351 u67 67)⟩,⟨(R u96 Z1440 96),Z4869,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R Z2240 u99 99),Z5525,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨(R u118 Z3193 118),(R Z6750 u82 82),(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩,⟨⟨Z588,Z4312,Z7768,Z588⟩,⟨(R u32 Z1642 32),Z5019,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2389 112),Z5797,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3443,(R Z6911 u116 116),Z3443,Z3443⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z4494,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨Z1919,Z5149,Z1919,Z1919⟩,⟨(R u51 (R u49 Z2591 49) 51),(R Z6178 u82 82),(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩,⟨Z3674,Z7178,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z4016,(R (R Z7364 u99 99) u116 116),(R Z191 u67 67)⟩,⟨Z1312,Z4722,Z1312,Z1312⟩,⟨Z2158,Z5379,Z2158,Z2158⟩,⟨Z3035,(R Z6548 u116 116),Z3035,Z3035⟩⟩,⟨⟨Z392,Z4194,(R (R Z7602 u83 83) u99 99),Z392⟩,⟨(R (R (R Z1518 u77 77) u85 85) u89 89),Z4919,(R (R (R Z1518 u77 77) u85 85) u89 89),(R (R (R Z1518 u77 77) u85 85) u89 89)⟩,⟨(R u112 Z2275 112),Z5610,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u119 Z3255 119),Z6772,(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩,⟨⟨(R (R u13 (R (R Z639 u5 5) u9 9) 13) u29 29),Z4352,(R Z7821 u116 116),(R (R u13 (R (R Z639 u5 5) u9 9) 13) u29 29)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5063,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2430 112),(R Z5974 u82 82),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3488,(R Z6969 u83 83),Z3488,Z3488⟩⟩,⟨⟨Z993,(R Z4542 u29 29),Z993,Z993⟩,⟨(R u118 Z1960 118),Z5186,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u118 Z2780 118),Z6225,(R u118 Z2780 118),(R u118 Z2780 118)⟩,⟨Z3722,(R (R Z7216 u83 83) u89 89),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3854,Z7254,(R u1 Z43 1)⟩,⟨(R u21 Z1096 21),Z4598,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R u119 Z2019 119),(R Z5259 u29 29),(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨(R Z2866 u54 54),(R (R Z6368 u82 82) u99 99),(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨Z288,Z4070,(R (R (R Z7513 u82 82) u89 89) u99 99),Z288⟩,⟨Z1371,Z4768,Z1371,Z1371⟩,⟨Z2183,Z5416,Z2183,Z2183⟩,⟨(R Z3104 u116 116),(R Z6630 u116 116),(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨(R Z507 u73 73),Z4238,(R Z7695 u89 89),(R Z507 u73 73)⟩,⟨(R u32 Z1577 32),Z4959,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2333,Z5671,Z2333,Z2333⟩,⟨Z3335,(R Z6816 u83 83),Z3335,Z3335⟩⟩,⟨⟨(R u13 Z735 13),Z4422,(R u13 Z735 13),(R u13 Z735 13)⟩,⟨(R u51 Z1775 51),(R Z5091 u29 29),(R u51 Z1775 51),(R u51 Z1775 51)⟩,⟨(R u48 Z2471 48),Z6061,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3557,Z7058,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3876,(R (R Z7307 u82 82) u83 83),(R u1 Z101 1)⟩,⟨(R (R Z1195 u83 83) u85 85),Z4642,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨(R u112 Z2064 112),Z5314,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R Z6413 u83 83) u99 99),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z318,Z4118,(R Z7539 u82 82),Z318⟩,⟨(R (R Z1412 u83 83) u89 89),Z4807,(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,⟨Z2214,(R Z5463 u29 29),Z2214,Z2214⟩,⟨(R Z3157 u117 117),(R Z6720 u89 89),(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨Z544,Z4278,(R (R Z7722 u89 89) u116 116),Z544⟩,⟨(R u32 Z1627 32),(R Z5002 u29 29),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2361 48),(R Z5744 u29 29),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3399,Z6866,Z3399,Z3399⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4458,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1867 u99 99) u116 116),(R Z5127 u29 29),(R (R Z1867 u99 99) u116 116),(R (R Z1867 u99 99) u116 116)⟩,⟨(R u113 Z2518 113),(R Z6126 u89 89),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3635,(R Z7142 u99 99),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z165,Z3986,(R (R Z7344 u89 89) u99 99),Z165⟩,⟨(R u96 Z1238 96),Z4686,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2130,Z5353,Z2130,Z2130⟩,⟨Z3005,(R Z6502 u89 89),Z3005,Z3005⟩⟩,⟨⟨Z374,Z4156,(R (R Z7585 u83 83) u89 89),Z374⟩,⟨(R u96 Z1450 96),Z4905,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2247 48),Z5547,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3207,(R Z6755 u99 99),Z3207,Z3207⟩⟩,⟨⟨Z594,Z4322,(R (R Z7776 u99 99) u116 116),Z594⟩,⟨(R u96 Z1646 96),Z5032,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2402 48),Z5810,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3449,Z6930,Z3449,Z3449⟩⟩,⟨⟨Z942,Z4510,Z942,Z942⟩,⟨Z1924,Z5155,Z1924,Z1924⟩,⟨(R u51 Z2638 51),(R Z6190 u89 89),(R u51 Z2638 51),(R u51 Z2638 51)⟩,⟨Z3684,Z7185,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4026,Z7375,(R u65 Z233 65)⟩,⟨Z1316,Z4733,Z1316,Z1316⟩,⟨Z2164,Z5383,Z2164,Z2164⟩,⟨(R Z3049 u115 115),Z6566,(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z404,Z4202,(R (R Z7606 u83 83) u116 116),Z404⟩,⟨(R u32 Z1532 32),(R Z4926 u29 29),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2285 112),Z5619,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z6793 u82 82) u83 83),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u13 Z676 13),Z4366,(R u13 Z676 13),(R u13 Z676 13)⟩,⟨Z1725,Z5069,Z1725,Z1725⟩,⟨(R u112 Z2434 112),Z5990,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3495,(R Z6990 u89 89),Z3495,Z3495⟩⟩,⟨⟨Z1005,Z4556,Z1005,Z1005⟩,⟨(R u118 Z1967 118),Z5208,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R u118 (R Z2784 u117 117) 118),(R Z6238 u82 82),(R u118 (R Z2784 u117 117) 118),(R u118 (R Z2784 u117 117) 118)⟩,⟨Z3759,(R Z7220 u83 83),Z3759,Z3759⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34424 ok34424)
