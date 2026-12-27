import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s23082 : Store4 := (node (node (node (node (node (node (lf 17314365450) (lf 1135039055815114810) (lf 17314365450) (lf 17314365450)) (node (lf 12416524441) (lf 9076689873965052117004) (lf 12416524441) (lf 12416524441)) (lf 17114587295) (lf 3277139)) (node (node (lf 918820095555379332) (lf 9372081014206750490710) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 179226167328839) (lf 1098956382189486094) (lf 179226167328839) (lf 179226167328839)) (lf 8523751531) (lf 918817891967852568)) (node (node (lf 1294492) (lf 1157552657650221078) (lf 1294492) (lf 1294492)) (node (lf 990906280989769868) (lf 9002758795676143108132) (lf 990906280989769868) (lf 990906280989769868)) (lf 2056315) (lf 1080983764853276707)) (node (node (lf 128104447402149) (lf 9076437670186895654920) (lf 128104447402149) (lf 128104447402149)) (node (lf 5839052823) (lf 1126007667170312260) (lf 5839052823) (lf 5839052823)) (lf 3490065) (lf 1080956277062320168))) (node (node (node (lf 11208417415) (lf 9372026963314640552008) (lf 11208417415) (lf 11208417415)) (node (lf 4228341815) (lf 1107963581577723918) (lf 4228341815) (lf 4228341815)) (lf 1990885) (lf 3260771)) (node (node (lf 26939175854093) (lf 141296371138568) (lf 26939175854093) (lf 26939175854093)) (node (lf 99135754527527676485877768) (lf 909818389160312852) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 2023667) (lf 92362869375011)) (node (node (lf 10671546511) (lf 1157532867514368038) (lf 10671546511) (lf 10671546511)) (node (lf 999913480378728646) (lf 9002920925262728740900) (lf 999913480378728646) (lf 999913480378728646)) (lf 9445872513900345000124) (lf 9371765723749927010320)) (node (node (lf 1564815) (lf 747672312182259720) (lf 1564815) (lf 1564815)) (node (lf 8120901719) (lf 1107996566927278154) (lf 8120901719) (lf 8120901719)) (lf 3408159) (lf 9298122875837170237480))) (node (node (node (lf 110512261111943) (lf 9298239989218691383372) (lf 110512261111943) (lf 110512261111943)) (node (lf 2105535) (lf 8560027918612425900046) (lf 2105535) (lf 2105535)) (lf 16577781959) (lf 3539313)) (node (node (lf 1243039678521868309) (lf 1157532865769537548) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 1663051) (lf 7305649325995941199894) (lf 1663051) (lf 1663051)) (lf 2023543) (lf 1144014369366392867)) (node (node (lf 160531382312994) (lf 1157562556342026308) (lf 160531382312994) (lf 160531382312994)) (node (lf 16174948559) (lf 9002893904764476096550) (lf 16174948559) (lf 16174948559)) (lf 1056889) (lf 7822338305145354944536)) (node (node (lf 16443187381) (lf 8559928838321111941132) (lf 16443187381) (lf 16443187381)) (lf 14832853195) (lf 3522857) (lf 9298113875234985246772))) (node (node (node (lf 5033271307) (lf 9298276019115222040654) (lf 5033271307) (lf 5033271307)) (node (lf 125907840344261) (lf 9076680867865308987406) (lf 125907840344261) (lf 125907840344261)) (lf 9150666052579048063144) (lf 3391869)) (node (node (lf 100615985488007) (lf 1157559254183215118) (lf 100615985488007) (lf 100615985488007)) (node (lf 1679437) (lf 7453376400973216923670) (lf 1679437) (lf 1679437)) (lf 9150697582724241866934) (lf 1117004865827602467)) (node (node (lf 12282306727) (lf 141303753916524) (lf 12282306727) (lf 12282306727)) (node (lf 64327135043605) (lf 1107976775717978150) (lf 64327135043605) (lf 64327135043605)) (lf 3350935) (lf 7896026205547059920926)) (node (node (lf 135802505322647) (lf 738667311950757900) (lf 135802505322647) (lf 135802505322647)) (lf 14832803997) (lf 3211591) (lf 9371909859828724056118)))) (node (node (node (node (lf 11074084997) (lf 9371864833728054919240) (lf 11074084997) (lf 11074084997)) (node (lf 4094124085) (lf 9076707888363561631756) (lf 4094124085) (lf 4094124085)) (lf 1827033) (lf 3424597)) (node (node (lf 9961593097067841052682) (lf 9372081016405773746266) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 118211393151111) (lf 9224470993237368012814) (lf 118211393151111) (lf 118211393151111)) (lf 201219084468302) (lf 1134990677302861848)) (node (node (lf 1286173) (lf 1157562553255018518) (lf 1286173) (lf 1286173)) (node (lf 5436465223) (lf 7453367401470543560740) (lf 5436465223) (lf 5436465223)) (lf 69827243499579) (lf 1117024657037197347)) (node (node (lf 828755251310133384) (lf 6124994647185017716744) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 135804250415303) (lf 8560199086184591867974) (lf 135804250415303) (lf 135804250415303)) (lf 3211543) (lf 8043681228427855724584))) (node (node (node (lf 1122313) (lf 7822347340931912024140) (lf 1122313) (lf 1122313)) (node (lf 8523341855) (lf 7231799294908138962958) (lf 8523341855) (lf 8523341855)) (lf 1990851) (lf 3211625)) (node (node (lf 82209907429036952849072136) (lf 1157533965012746248) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 128106595147973) (lf 1125991174495322132) (lf 128106595147973) (lf 128106595147973)) (lf 68727597867061) (lf 981877083783626787)) (node (node (lf 8191210140627843072142) (lf 141298385125414) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 999913480378695822) (lf 9003056033251550101540) (lf 999913480378695822) (lf 999913480378695822)) (lf 8523833439) (lf 9371900831738748370960)) (node (node (lf 7583703057) (lf 9224263824355973709832) (lf 7583703057) (lf 7583703057)) (node (lf 14564384981) (lf 9224480049914646020200) (lf 14564384981) (lf 14564384981)) (lf 3227941) (lf 9371927866530652176424))) (node (node (node (lf 110511187370117) (lf 9372081008709192351820) (lf 110511187370117) (lf 110511187370117)) (node (lf 2105505) (lf 9224110705267177717774) (lf 2105505) (lf 2105505)) (lf 1908841) (lf 3277175)) (node (node (lf 30238650343447) (lf 1157559254048997388) (lf 30238650343447) (lf 30238650343447)) (node (lf 58829040082955) (lf 9076536757075279380502) (lf 58829040082955) (lf 58829040082955)) (lf 69826975031351) (lf 116553870164003)) (node (node (lf 11342749829) (lf 1157560357452955718) (lf 11342749829) (lf 11342749829)) (node (lf 14027432081) (lf 891803992932794406) (lf 14027432081) (lf 14027432081)) (lf 2105593) (lf 9372026936926361485336)) (node (node (lf 134702591025317) (lf 738667307118788620) (lf 134702591025317) (lf 134702591025317)) (lf 6241869901) (lf 3350935) (lf 9372080995515052818484))) (node (node (node (lf 42333143932939) (lf 9150666041026793046100) (lf 42333143932939) (lf 42333143932939)) (node (lf 125907571875973) (lf 891790798793261070) (lf 125907571875973) (lf 125907571875973)) (lf 9150666052578913616040) (lf 3359103)) (node (node (lf 963870386419859607) (lf 141300398063636) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 59929625469003) (lf 9224263832052555104278) (lf 59929625469003) (lf 59929625469003)) (lf 66528440393817) (lf 963883583041880142)) (node (node (lf 1035927981128999046) (lf 1157562559697469558) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1098999269854716100) (lf 9224480013630762303526) (lf 1098999269854716100) (lf 1098999269854716100)) (lf 3514795) (lf 9371864810638310735902)) (node (node (lf 3825639449) (lf 7305658327697637818380) (lf 3825639449) (lf 3825639449)) (lf 8523604055) (lf 3342663) (lf 9372080996614564446262)))) (node (node (node (node (lf 13221798021) (lf 9150539933640156676168) (lf 13221798021) (lf 13221798021)) (node (lf 8389107765) (lf 1125976880844734476) (lf 8389107765) (lf 8389107765)) (lf 1810641) (lf 3440993)) (node (node (lf 113810124972175) (lf 9372081032898448162936) (lf 113810124972175) (lf 113810124972175)) (node (lf 8486466154191170060422) (lf 882795691481792532) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 111225898279994892218925104) (lf 981870486713819164)) (node (node (lf 85837127663781805736230924) (lf 1157532867380150308) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 5302214671) (lf 9224254832549881741348) (lf 5302214671) (lf 5302214671)) (lf 138555311407322) (lf 1135043453861691427)) (node (node (lf 1044936279962452104) (lf 6125057697579801018376) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 135804116066455) (lf 9224281872839343685702) (lf 135804116066455) (lf 135804116066455)) (lf 3408153) (lf 9371864816135868874792))) (node (node (node (lf 40134926082057) (lf 8043735291414593568844) (lf 40134926082057) (lf 40134926082057)) (node (lf 1564831) (lf 675618016679084046) (lf 1564831) (lf 1564831)) (lf 15638241445) (lf 3211631)) (node (node (lf 720655664502898824) (lf 1157559253780561928) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 128106595147913) (lf 1126007667169984532) (lf 128106595147913) (lf 128106595147913)) (lf 1675405039931916340) (lf 98959939239971)) (node (node (lf 270353) (lf 1125991174965772326) (lf 270353) (lf 270353)) (node (lf 5436448841) (lf 1125990074984267812) (lf 5436448841) (lf 5436448841)) (lf 1153061709118619870) (lf 9298275985030361579536)) (node (node (lf 16241836212) (lf 1107960283043561480) (lf 16241836212) (lf 16241836212)) (lf 14564368585) (lf 3162407) (lf 9298275998224501112872))) (node (node (node (lf 110512261243017) (lf 9150548944137946316878) (lf 110512261243017) (lf 110512261243017)) (node (lf 1663171) (lf 8560036925811680657422) (lf 1663171) (lf 1663171)) (lf 66527500509225) (lf 3408249)) (node (node (lf 1252030385236410391) (lf 747675606019481614) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 12175328513094859710474) (lf 9002758787979561713686) (lf 12175328513094859710474) (lf 12175328513094859710474)) (lf 136905775538391) (lf 136347495383075)) (node (node (lf 15369412773) (lf 1157559258209747018) (lf 15369412773) (lf 15369412773)) (node (lf 185823505596500) (lf 909818391442309158) (lf 185823505596500) (lf 185823505596500)) (lf 3195139) (lf 7527172387765978988572)) (node (node (lf 12416639143) (lf 7305586270103599759372) (lf 12416639143) (lf 12416639143)) (lf 6241755165) (lf 3547567) (lf 9371864823832450269238))) (node (node (node (lf 86321394720901) (lf 9372081013107238862932) (lf 86321394720901) (lf 86321394720901)) (node (lf 8412670172896167502018) (lf 8560199055398266290190) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 1007723) (lf 79168729800720)) (node (node (lf 13745439023113) (lf 17247862804) (lf 13745439023113) (lf 13745439023113)) (node (lf 100344827939109294114947084) (lf 9224281846451064619030) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 113643749955258445145505848) (lf 1144027563506122787)) (node (node (lf 57727112241161) (lf 7305541231908302716936) (lf 57727112241161) (lf 57727112241161)) (node (lf 134155184283844) (lf 9076689904751377694788) (lf 134155184283844) (lf 134155184283844)) (lf 3211529) (lf 9372080983420424912926)) (node (node (lf 8120639513) (lf 9002758782482003574796) (lf 8120639513) (lf 8120639513)) (lf 14967070927) (lf 3244363) (lf 1144026463994478650)))) (node (node (node (node (lf 13355786375) (lf 8855419050058031251528) (lf 13355786375) (lf 13355786375)) (node (lf 16980091061) (lf 747675606019375118) (lf 16980091061) (lf 16980091061)) (lf 2105553) (lf 3539297)) (node (node (lf 13892706439) (lf 141303753916449) (lf 13892706439) (lf 13892706439)) (node (lf 40136939708425) (lf 1107975676205760532) (lf 40136939708425) (lf 40136939708425)) (lf 16577896691) (lf 954849988058570782)) (node (node (lf 52228882882575) (lf 1157559255659610148) (lf 52228882882575) (lf 52228882882575)) (node (lf 122609439695047) (lf 9002902910864219226148) (lf 122609439695047) (lf 122609439695047)) (lf 68727329366077) (lf 8855139796094808195088)) (node (node (lf 12684927117) (lf 9076536749378697986056) (lf 12684927117) (lf 12684927117)) (node (lf 1108004270018969750) (lf 9224471024023693590598) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 3391773) (lf 8855392010868080934952))) (node (node (node (lf 1188989886728962057) (lf 9298122895628379537484) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 499761) (lf 6125057700878335901710) (lf 499761) (lf 499761)) (lf 1099005867796758692) (lf 3408241)) (node (node (lf 29139004497941) (lf 1157507577001721868) (lf 29139004497941) (lf 29139004497941)) (node (lf 8560262142083443769540) (lf 1126027458379579412) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 9298276040563618513076) (lf 1144013269854748707)) (node (node (lf 1319057) (lf 1157552660737228868) (lf 1319057) (lf 1319057)) (node (lf 5436416017) (lf 7305793449980110340134) (lf 5436416017) (lf 5436416017)) (lf 1153061708849987774) (lf 6198817661073102192664)) (node (node (lf 64324987297813) (lf 6124958620587021942796) (lf 64324987297813) (lf 64324987297813)) (lf 1794139) (lf 3326247) (lf 9298059832039456702516))) (node (node (node (lf 7379454317793297612932) (lf 9371927887421373104206) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 178125984563269) (lf 9224119712466432475150) (lf 178125984563269) (lf 178125984563269)) (lf 128108608430249) (lf 3506553)) (node (node (lf 118208171548823) (lf 1157532865903755278) (lf 118208171548823) (lf 118208171548823)) (node (lf 981897982156300482) (lf 7453367393773962166294) (lf 981897982156300482) (lf 981897982156300482)) (lf 135805189939383) (lf 1135017065582231587)) (node (node (lf 1324087979945549858) (lf 1157559260223012968) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 1744981) (lf 1044926380263669798) (lf 1744981) (lf 1744981)) (lf 3260675) (lf 9372026939125384740892)) (node (node (lf 16577454263) (lf 6125057699778824273932) (lf 16577454263) (lf 16577454263)) (lf 16980353243) (lf 3260741) (lf 9371873831031705026614))) (node (node (node (lf 10537246853) (lf 9298239994716249522262) (lf 10537246853) (lf 10537246853)) (node (lf 8412670172895966150788) (lf 9224281842053018107918) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 68727060930637) (lf 1134986279256350736)) (node (node (lf 972878685320454294) (lf 1157516373765963798) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 121509793849541) (lf 7305658340891777351716) (lf 121509793849541) (lf 121509793849541)) (lf 136905775456473) (lf 1144030862041055267)) (node (node (lf 89464347826477860678582280) (lf 6124958618387998687240) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 5973401623) (lf 9076707919149887209540) (lf 5973401623) (lf 5973401623)) (lf 3211535) (lf 8855256902879259574312)) (node (node (lf 16711622839) (lf 7453376395475658784780) (lf 16711622839) (lf 16711622839)) (lf 17114587351) (lf 3457357) (lf 1135024762163740730))))) (node (node (node (node (node (lf 1106053) (lf 1144046255204073530) (lf 1106053) (lf 1106053)) (node (lf 16711622825) (lf 9224263826554996965388) (lf 16711622825) (lf 16711622825)) (lf 778329) (lf 3293523)) (node (node (lf 1171471) (lf 9150666044325327929434) (lf 1171471) (lf 1171471)) (node (lf 118211393167559) (lf 1107963581578444814) (lf 118211393167559) (lf 118211393167559)) (lf 8523751503) (lf 927825091356811288)) (node (node (lf 14631026844) (lf 141297311383574) (lf 14631026844) (lf 14631026844)) (node (lf 990906280989720716) (lf 9076545771971115532324) (lf 990906280989720716) (lf 990906280989720716)) (lf 69827377979483) (lf 1117012562409111587)) (node (node (lf 128104447402121) (lf 9224011622776840503304) (lf 128104447402121) (lf 128104447402121)) (node (lf 7986667543) (lf 9076897070334237114436) (lf 7986667543) (lf 7986667543)) (lf 3522833) (lf 1116985074618155048))) (node (node (node (lf 13355901063) (lf 9298276015816687157320) (lf 13355901063) (lf 13355901063)) (node (lf 4228341791) (lf 1125977980355641358) (lf 4228341791) (lf 4228341791)) (lf 1876163) (lf 3309923)) (node (node (lf 26939175854089) (lf 1157507576733286408) (lf 26939175854089) (lf 26939175854089)) (node (lf 99135754527527676485861384) (lf 91266713174036) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 2056435) (lf 918826688060915747)) (node (node (lf 14966579351) (lf 1157533967026012198) (lf 14966579351) (lf 14966579351)) (node (lf 8191291231262545068174) (lf 9076707901557701165092) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 1153060609606779068) (lf 9150485859658302554128)) (node (node (lf 12752044174) (lf 9224119709167897591816) (lf 12752044174) (lf 12752044174)) (node (lf 8120901717) (lf 1126010965705195594) (lf 8120901717) (lf 8120901717)) (lf 3522847) (lf 9371909852132142661672))) (node (node (node (lf 92918464454789) (lf 9372026965513663807564) (lf 92918464454789) (lf 92918464454789)) (node (lf 1548473) (lf 738668411462385678) (lf 1548473) (lf 1548473)) (lf 16577781927) (lf 3178869)) (node (node (lf 1243039680132481045) (lf 1157536164304470028) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 43435877294091) (lf 7453223278585886048278) (lf 43435877294091) (lf 43435877294091)) (lf 69827109511255) (lf 1144021519950659638)) (node (node (lf 1315079681179164706) (lf 1157536168196784198) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 14027448465) (lf 9076680881059448520742) (lf 14027448465) (lf 14027448465)) (lf 1056881) (lf 9298077831044803428376)) (node (node (lf 12685058213) (lf 639588120148426764) (lf 12685058213) (lf 12685058213)) (lf 14967070923) (lf 3391797) (lf 9371900851529957670964))) (node (node (node (lf 5033287691) (lf 9372062995410194464846) (lf 5033287691) (lf 5033287691)) (node (lf 112713432342661) (lf 9224254820455253835790) (lf 112713432342661) (lf 112713432342661)) (lf 8855486620552901755048) (lf 3416479)) (node (node (lf 118209782210711) (lf 1157560353694859278) (lf 118209782210711) (lf 118209782210711)) (node (lf 59928820162635) (lf 891795196839772182) (lf 59928820162635) (lf 59928820162635)) (lf 9372063017957162926262) (lf 1135019264605519907)) (node (node (lf 11342766215) (lf 141304022384748) (lf 11342766215) (lf 11342766215)) (node (lf 102762974726248130400518164) (lf 1125991174495895590) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3416479) (lf 9150404802561591132190)) (node (node (lf 9076653869361651826838) (lf 9076536751577721241612) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 14832738461) (lf 3227975) (lf 9150666024534118629430)))) (node (node (node (node (lf 13221568645) (lf 8855365006862502707272) (lf 13221568645) (lf 13221568645)) (node (lf 4094124061) (lf 9224281840953506480140) (lf 4094124061) (lf 4094124061)) (lf 1827025) (lf 3391835)) (node (node (lf 1216014781417381898) (lf 9298276037806919712880) (lf 1216014781417381898) (lf 1216014781417381898)) (node (lf 8486466157489772093634) (lf 9224480000436622770190) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 1974385) (lf 1143997876691820568)) (node (node (lf 51129237020685) (lf 747687706754334756) (lf 51129237020685) (lf 51129237020685)) (node (lf 5302214727) (lf 882795694166409252) (lf 5302214727) (lf 5302214727)) (lf 1144052860663513306) (lf 1135039055815114787)) (node (node (lf 1044936279962468516) (lf 7305586267904576503816) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 119311441649815) (lf 909835983628353606) (lf 119311441649815) (lf 119311441649815)) (lf 3277079) (lf 9371846801737359360040))) (node (node (node (lf 22541666230281) (lf 8855365009061525962828) (lf 22541666230281) (lf 22541666230281)) (node (lf 1564855) (lf 7305586271203111387150) (lf 1564855) (lf 1564855)) (lf 133056343867586) (lf 3178861)) (node (node (lf 82209907429036952849055752) (lf 1157536164036034568) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 110514274869385) (lf 891820483057057812) (lf 110514274869385) (lf 110514274869385)) (lf 66528305913909) (lf 1116985074618007587)) (node (node (lf 270367) (lf 1157559255793827878) (lf 270367) (lf 270367)) (node (lf 999912930287337614) (lf 9076843009546522525732) (lf 999912930287337614) (lf 999912930287337614)) (lf 8523833407) (lf 9371909838938003128336)) (node (node (lf 16308953269) (lf 9076707886164538376200) (lf 16308953269) (lf 16308953269)) (node (lf 14564384969) (lf 1126035154961088620) (lf 14564384969) (lf 14564384969)) (lf 3260709) (lf 9150666016837537234984))) (node (node (node (lf 110512261111941) (lf 8855392031758801862734) (lf 110512261111941) (lf 110512261111941)) (node (lf 1153025970829459616) (lf 7231871352502177021966) (lf 1153025970829459616) (lf 1153025970829459616)) (lf 66528037642313) (lf 3309943)) (node (node (lf 47830836387863) (lf 1157562552583929868) (lf 47830836387863) (lf 47830836387863)) (node (lf 50033081278475) (lf 9224110709665224228886) (lf 50033081278475) (lf 50033081278475)) (lf 1684415537923154006) (lf 117653516009507)) (node (node (lf 15369314469) (lf 1157562556476244038) (lf 15369314469) (lf 15369314469)) (node (lf 16174948553) (lf 9002902911963730853926) (lf 16174948553) (lf 16174948553)) (lf 2105585) (lf 9298275989428408090648)) (node (node (lf 1098981675520925860) (lf 747674506507747340) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 8389369941) (lf 3408193) (lf 8855337975369133785142))) (node (node (node (lf 42333143965709) (lf 9298239993616737894484) (lf 42333143965709) (lf 42333143965709)) (node (lf 125908377247941) (lf 9002902898769591320590) (lf 125908377247941) (lf 125908377247941)) (lf 893035) (lf 3383707)) (node (node (lf 963870386017198214) (lf 141300532297748) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 59928551710733) (lf 8560199059796312801302) (lf 59928551710733) (lf 59928551710733)) (lf 66528440393785) (lf 981897974504865827)) (node (node (lf 1384489) (lf 5239505895649074839560) (lf 1384489) (lf 1384489)) (node (lf 120960776315076) (lf 7453376426261984362564) (lf 120960776315076) (lf 120960776315076)) (lf 3547567) (lf 9371909846634584522782)) (node (node (lf 8120639541) (lf 7453232280287582666764) (lf 8120639541) (lf 8120639541)) (lf 6375989279) (lf 3457353) (lf 1080973869248479290)))) (node (node (node (node (lf 9597689991) (lf 9298113886230101524552) (lf 9597689991) (lf 9597689991)) (node (lf 8389107741) (lf 9224479999337111142412) (lf 8389107741) (lf 8389107741)) (lf 2105565) (lf 3473761)) (node (node (lf 13892722831) (lf 141296371245064) (lf 13892722831) (lf 13892722831)) (node (lf 8486466157489704943750) (lf 891802890870751252) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 17181843688) (lf 1144000075715076124)) (node (node (lf 990895282853224588) (lf 1157536165915082788) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 5302181903) (lf 7453376408669798318116) (lf 5302181903) (lf 5302181903)) (lf 139654823035098) (lf 1144050653250650147)) (node (node (lf 1548453) (lf 7305649318299359805448) (lf 1548453) (lf 1548453)) (node (lf 1108007568621101254) (lf 9224416980828165046342) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 3424537) (lf 7896134297435675148328))) (node (node (node (lf 1188972293469110281) (lf 8855392030659290234956) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 2089151) (lf 9002686725987477143566) (lf 2089151) (lf 2089151)) (lf 16443547845) (lf 3244399)) (node (node (lf 936836693155233932) (lf 1157560353292206088) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 128107132035269) (lf 909835981346619412) (lf 128107132035269) (lf 128107132035269)) (lf 1675407238955171892) (lf 954862082686615587)) (node (node (lf 1319071) (lf 1157562554328760358) (lf 1319071) (lf 1319071)) (node (lf 7583965261) (lf 9076897052742051069988) (lf 7583965261) (lf 7583965261)) (lf 1153061709118619838) (lf 9372062961325334003728)) (node (node (lf 1982644) (lf 1125974681821478920) (lf 1982644) (lf 1982644)) (lf 16711885013) (lf 3211559) (lf 9372062974519473537064))) (node (node (node (lf 6198790635083801870468) (lf 9298122896727891165262) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1613893) (lf 747675610717143054) (lf 1613893) (lf 1613893)) (lf 1621361844068098120) (lf 3424633)) (node (node (lf 1252047979033067543) (lf 747675612126429198) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 12175328519691929477130) (lf 9076545764274534137878) (lf 12175328519691929477130) (lf 12175328519691929477130)) (lf 136905775308983) (lf 139646432919587)) (node (node (lf 15369281669) (lf 1157560357721391178) (lf 15369281669) (lf 15369281669)) (node (lf 22683500628) (lf 9002920926362240368678) (lf 22683500628) (lf 22683500628)) (lf 3219847) (lf 7822338307344378200092)) (node (node (lf 12416639127) (lf 7453160222693544607756) (lf 12416639127) (lf 12416639127)) (lf 8389369885) (lf 3178821) (lf 7896134305132256542774))) (node (node (node (lf 9731940485) (lf 9298140915524447191126) (lf 9731940485) (lf 9731940485)) (node (lf 7822338331541218279556) (lf 909805197302775822) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 876619) (lf 927820693310300176)) (node (node (lf 84628054252200188107210772) (lf 141303619682324) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 100344827939109294114897932) (lf 1125982378402873366) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 113643749955257345633878072) (lf 1080980466318344227)) (node (node (lf 57727112224777) (lf 7453115184498247565320) (lf 57727112224777) (lf 57727112224777)) (node (lf 1098999269854716100) (lf 9224263857341322543172) (lf 1098999269854716100) (lf 1098999269854716100)) (lf 3293449) (lf 7379517376979811090472)) (node (node (lf 12416639157) (lf 9224119711366920847372) (lf 12416639157) (lf 12416639157)) (lf 17114587355) (lf 3293515) (lf 963883575726948410)))) (node (node (node (node (lf 10134610055) (lf 9150566955237920948296) (lf 10134610055) (lf 10134610055)) (node (lf 1548445) (lf 891790796242714638) (lf 1548445) (lf 1548445)) (lf 9445732885817342951584) (lf 3162467)) (node (node (lf 13892837519) (lf 141304022384673) (lf 13892837519) (lf 13892837519)) (node (lf 57729259986953) (lf 1125990074983677972) (lf 57729259986953) (lf 57729259986953)) (lf 16846332147) (lf 981871586225446942)) (node (node (lf 10551816850933027094542) (lf 1157560355171254308) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 113813078204559) (lf 9076689887159191650340) (lf 113813078204559) (lf 113813078204559)) (lf 114852675792889672658288700) (lf 7895963147455695224848)) (node (node (lf 12617810060) (lf 9224110701968642834440) (lf 12617810060) (lf 12617810060)) (node (lf 9076798002144061472918) (lf 9224480031222948347974) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3440925) (lf 9150539916047970631720))) (node (node (node (lf 92918464454791) (lf 8855419052257054507084) (lf 92918464454791) (lf 92918464454791)) (node (lf 96718788214909369626001440) (lf 7231862345302922264590) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 16577798375) (lf 3441009)) (node (node (lf 46731190542357) (lf 738678858970333196) (lf 46731190542357) (lf 46731190542357)) (node (lf 7969930299079227113608) (lf 137447141638164) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 9298276040563618382004) (lf 981884780365135907)) (node (node (lf 303139) (lf 141300398391364) (lf 303139) (lf 303139)) (node (lf 7583965201) (lf 7453367402570055188518) (lf 7583965201) (lf 7583965201)) (lf 2105473) (lf 6715371531134182948888)) (node (node (lf 11363716799950966136868) (lf 7231763265011608305676) (lf 11363716799950966136868) (lf 11363716799950966136868)) (lf 67626206978123) (lf 3424553) (lf 7822338320538517733428))) (node (node (node (lf 7379454317793767399558) (lf 9150666037728258162766) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 178126521434181) (lf 7305793436785970806798) (lf 178126521434181) (lf 178126521434181)) (lf 136904835899593) (lf 3539321)) (node (node (lf 100615582834823) (lf 1157533965415399438) (lf 100615582834823) (lf 100615582834823)) (node (lf 113263389532354) (lf 9002893895968383074326) (lf 113263389532354) (lf 113263389532354)) (lf 9372063017957968363734) (lf 954875276826345507)) (node (node (lf 161630893957154) (lf 1157560359734657128) (lf 161630893957154) (lf 161630893957154)) (node (lf 7852433477) (lf 9003056034351061729318) (lf 7852433477) (lf 7852433477)) (lf 3293443) (lf 9372080982320913285148)) (node (node (lf 12282290327) (lf 7305649320498383061004) (lf 12282290327) (lf 12282290327)) (lf 14832853149) (lf 3293509) (lf 9371900852629469298742))) (node (node (node (lf 112710479093893) (lf 9372026971011221946454) (lf 112710479093893) (lf 112710479093893)) (node (lf 1630279) (lf 9003056021156922195982) (lf 1630279) (lf 1630279)) (lf 1639378441600868458) (lf 1143993478645309456)) (node (node (lf 7969822190145161576584) (lf 1157533965952270358) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 112713566560397) (lf 7453232293481722200100) (lf 112713566560397) (lf 112713566560397)) (lf 136905641238745) (lf 1117010363385823267)) (node (node (lf 89464347826477860678565896) (lf 7305550239107557474312) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 6376054855) (lf 9224281871739832057924) (lf 6376054855) (lf 6376054855)) (lf 3408145) (lf 9150404808059149271080)) (node (node (lf 12416622761) (lf 8560181039900245147660) (lf 12416622761) (lf 12416622761)) (lf 14967038111) (lf 3162451) (lf 1144031961552699450))))) (node (node (node (node (node (lf 13020217476) (lf 9150503904843137646664) (lf 13020217476) (lf 13020217476)) (node (lf 16711622809) (lf 8560199054298754662412) (lf 16711622809) (lf 16711622809)) (lf 106390194915959185433296928) (lf 3342675)) (node (node (lf 43431850270731) (lf 9298239996915272777818) (lf 43431850270731) (lf 43431850270731)) (node (lf 113812943986823) (lf 1125977980356362254) (lf 113812943986823) (lf 113812943986823)) (lf 201219084517482) (lf 954846689523687448)) (node (node (lf 1786012) (lf 1157559254720086038) (lf 1786012) (lf 1786012)) (node (lf 1695823) (lf 9224119724561060380708) (lf 1695823) (lf 1695823)) (lf 69827377979451) (lf 1135026961187029027)) (node (node (lf 101716168319113) (lf 747672307484491784) (lf 101716168319113) (lf 101716168319113)) (node (lf 65427317907479) (lf 9224471022924181962820) (lf 65427317907479) (lf 65427317907479)) (lf 3178773) (lf 7600959370658021179432))) (node (node (node (lf 13356032135) (lf 9372062992111659581512) (lf 13356032135) (lf 13356032135)) (node (lf 8523341883) (lf 6051207674188580175886) (lf 8523341883) (lf 8523341883)) (lf 1990887) (lf 3342691)) (node (node (lf 82208726765350394861289480) (lf 1157516372826439688) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 114912455614661) (lf 1098969576328445972) (lf 114912455614661) (lf 114912455614661)) (lf 2007157) (lf 927833887449874467)) (node (node (lf 12819095695) (lf 1157536166049300518) (lf 12819095695) (lf 12819095695)) (node (lf 936862535504150670) (lf 9224281854147646013476) (lf 936862535504150670) (lf 936862535504150670)) (lf 1153060609204125884) (lf 9298077826646756917264)) (node (node (lf 3288670225) (lf 7305793433487435923464) (lf 3288670225) (lf 3288670225)) (node (lf 8120901705) (lf 9224480033421971603530) (lf 8120901705) (lf 8120901705)) (lf 3178789) (lf 8855419032465845207080))) (node (node (node (lf 110510650499205) (lf 9298276018015710412876) (lf 110510650499205) (lf 110510650499205)) (node (lf 2105533) (lf 9002749776382260445198) (lf 2105533) (lf 2105533)) (lf 15503777959) (lf 3309941)) (node (node (lf 1243039680132513813) (lf 1157552656979132428) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 58829979623499) (lf 738672809508896790) (lf 58829979623499) (lf 58829979623499)) (lf 69827109511223) (lf 109955995090979)) (node (node (lf 160532187619362) (lf 1157552660871446598) (lf 160532187619362) (lf 160532187619362)) (node (lf 14027432137) (lf 9224254833649393369126) (lf 14027432137) (lf 14027432137)) (lf 2105599) (lf 9371864807339775852568)) (node (node (lf 16443220149) (lf 9002650696090946486284) (lf 16443220149) (lf 16443220149)) (lf 16846119115) (lf 3359035) (lf 9298239976024551850036))) (node (node (node (lf 1155085) (lf 9372081009808703979598) (lf 1155085) (lf 1155085)) (node (lf 125908377215173) (lf 7453376396575170412558) (lf 125908377215173) (lf 125908377215173)) (lf 9150634525732254580904) (lf 3473789)) (node (node (lf 819742003801809030) (lf 1157562552718147598) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 59928551710789) (lf 9002902903167637831702) (lf 59928551710789) (lf 59928551710789)) (lf 2039929) (lf 1144026463994478627)) (node (node (lf 12282290311) (lf 1157560360539963508) (lf 12282290311) (lf 12282290311)) (node (lf 134704738771141) (lf 9076897053841562697766) (lf 134704738771141) (lf 134704738771141)) (lf 3449251) (lf 9150485867354883948574)) (node (node (lf 1515577) (lf 9224110704167666089996) (lf 1515577) (lf 1515577)) (lf 16980353181) (lf 3260743) (lf 9372026953419035902006)))) (node (node (node (node (lf 11074117765) (lf 9150512912042392404040) (lf 11074117765) (lf 11074117765)) (node (lf 8389107771) (lf 9076842996352382992396) (lf 8389107771) (lf 8389107771)) (lf 2105567) (lf 3318163)) (node (node (lf 9731956871) (lf 9372063014101892137072) (lf 9731956871) (lf 9731956871)) (node (lf 7896134315035445444742) (lf 747680004065902612) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 7584194665) (lf 85765799567388)) (node (node (lf 10478164998020239958036) (lf 1157516374705487908) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 43435743043599) (lf 9002893903664964468772) (lf 43435743043599) (lf 43435743043599)) (lf 139654890217714) (lf 1144046255204073507)) (node (node (lf 1044928033423917192) (lf 9076473698983914684424) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 135804653068487) (lf 9002920943954426413126) (lf 135804653068487) (lf 135804653068487)) (lf 3293463) (lf 8855355982071061905448))) (node (node (node (lf 40133852274697) (lf 9150512914241415659596) (lf 40133852274697) (lf 40133852274697)) (node (lf 12819292319) (lf 7453160223793056235534) (lf 12819292319) (lf 12819292319)) (lf 16443580645) (lf 3244397)) (node (node (lf 79724190736521) (lf 1157552656710696968) (lf 79724190736521) (lf 79724190736521)) (node (lf 128107132035271) (lf 1044942872669356052) (lf 128107132035271) (lf 128107132035271)) (lf 68727329169461) (lf 1134999473395925027)) (node (node (lf 270365) (lf 1157560355305472038) (lf 270365) (lf 270365)) (node (lf 7583965263) (lf 9224416962136467374116) (lf 7583965263) (lf 7583965263)) (lf 115457138711704186634616894) (lf 9150666003643397701648)) (node (node (lf 1491124) (lf 9224281838754483224584) (lf 1491124) (lf 1491124)) (lf 16711885015) (lf 3309861) (lf 9298239969427482083368))) (node (node (node (lf 110511187435657) (lf 9150539936938691559502) (lf 110511187435657) (lf 110511187435657)) (node (lf 1614019) (lf 7305658328797149446158) (lf 1614019) (lf 1614019)) (lf 66528037642281) (lf 3342711)) (node (node (lf 47832447000599) (lf 141296773791758) (lf 47832447000599) (lf 47832447000599)) (node (lf 58829979607051) (lf 7231871356900223533078) (lf 58829979607051) (lf 58829979607051)) (lf 1684415537923153974) (lf 119852807700515)) (node (node (lf 99517145063557) (lf 1157552661139882058) (lf 99517145063557) (lf 99517145063557)) (node (lf 14027399313) (lf 9224263840848648126502) (lf 14027399313) (lf 14027399313)) (lf 3162371) (lf 9372080980121890029592)) (node (node (lf 1499191) (lf 909804095509004300) (lf 1499191) (lf 1499191)) (lf 6241820701) (lf 3440961) (lf 9150485880549023481910))) (node (node (node (lf 1207006482650996746) (lf 9372026969911710318676) (lf 1207006482650996746) (lf 1207006482650996746)) (node (lf 117111747289221) (lf 9076689875064563744782) (lf 117111747289221) (lf 117111747289221)) (lf 8255283307) (lf 3506559)) (node (node (lf 963870386419851398) (lf 141300800765972) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 59928551661581) (lf 909809595349286934) (lf 59928551661581) (lf 59928551661581)) (lf 113643749955258445950943288) (lf 1080977167783411747)) (node (node (lf 22542605918217) (lf 6051162634893771505672) (lf 22542605918217) (lf 22542605918217)) (node (lf 134155184308437) (lf 8560181070686570725444) (lf 134155184308437) (lf 134155184308437)) (lf 3383707) (lf 9150666011339979096094)) (node (node (lf 3825541145) (lf 8560036924712169029644) (lf 3825541145) (lf 3825541145)) (lf 8523603999) (lf 3490121) (lf 981896874993221690)))) (node (node (node (node (lf 10134560903) (lf 8855401035659521736776) (lf 10134560903) (lf 10134560903)) (node (lf 1548469) (lf 675618010907705358) (lf 1548469) (lf 1548469)) (lf 1777873) (lf 3490145)) (node (node (lf 10671480967) (lf 141302814277665) (lf 10671480967) (lf 10671480967)) (node (lf 1646665) (lf 909817289648668692) (lf 1646665) (lf 1646665)) (lf 17181843664) (lf 86865311195166)) (node (node (lf 1302559) (lf 1157552658589745188) (lf 1302559) (lf 1302559)) (node (lf 114912858300615) (lf 8560181053094384680996) (lf 114912858300615) (lf 114912858300615)) (lf 68727732084845) (lf 1144052852273938467)) (node (node (lf 1351821) (lf 7453223270889304653832) (lf 1351821) (lf 1351821)) (node (lf 999917878962077846) (lf 1126008766681940038) (lf 999917878962077846) (lf 999917878962077846)) (lf 3473689) (lf 8855364989270316662824))) (node (node (node (lf 1188989885655154697) (lf 9371900864724097204300) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 17114325151) (lf 9076473702282449567758) (lf 17114325151) (lf 17114325151)) (lf 16443547813) (lf 3285391)) (node (node (lf 936836693155233928) (lf 1157562552315494408) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 128107668906181) (lf 1107994367903711252) (lf 128107668906181) (lf 128107668906181)) (lf 136905641205941) (lf 981883680853491747)) (node (node (lf 1319069) (lf 1157533969039278148) (lf 1319069) (lf 1319069)) (node (lf 5436448785) (lf 9224471005331995918372) (lf 5436448785) (lf 5436448785)) (lf 9445881521099733975230) (lf 9372080975723843518480)) (node (node (lf 1982646) (lf 9224479997138087886856) (lf 1982646) (lf 1982646)) (lf 16711885001) (lf 3260711) (lf 9372080988917983051816))) (node (node (node (lf 7379382255801213173892) (lf 9371909873022863589454) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 46734412161093) (lf 9002758783581515202574) (lf 46734412161093) (lf 46734412161093)) (lf 1621357445551554600) (lf 3449251)) (node (node (lf 1252047979033116695) (lf 1157516373229092878) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 12175328519692063694858) (lf 9224119716864478986262) (lf 12175328519692063694858) (lf 12175328519692063694858)) (lf 135805995245751) (lf 918844280247222307)) (node (node (lf 1026919682362613892) (lf 1157562556744679498) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 22683533396) (lf 9076707902657212792870) (lf 22683533396) (lf 22683533396)) (lf 3227907) (lf 9298077833243826683932)) (node (node (lf 12819292327) (lf 9076473701182937939980) (lf 12819292327) (lf 12819292327)) (lf 14832853205) (lf 3195205) (lf 8855364996966898057270))) (node (node (node (lf 10537279629) (lf 9371927891819419615318) (lf 10537279629) (lf 10537279629)) (node (lf 8412634141899923931268) (lf 9002920913168100835342) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 8255266891) (lf 954842291477176336)) (node (node (lf 84628054252200188107210760) (lf 141303753916436) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 114912724082885) (lf 9224480004834669281302) (lf 114912724082885) (lf 114912724082885)) (lf 136905775554793) (lf 1117009263874179107)) (node (node (lf 57728185999369) (lf 9076428662987640897544) (lf 57728185999369) (lf 57728185999369)) (node (lf 1761367) (lf 8560199085085080240196) (lf 1761367) (lf 1761367)) (lf 3244301) (lf 7600878305864728363048)) (node (node (lf 12416639145) (lf 7305793435686459179020) (lf 12416639145) (lf 12416639145)) (lf 14967070879) (lf 3342667) (lf 981902372551442490)))) (node (node (node (node (lf 11208351879) (lf 9150666034429723279432) (lf 11208351879) (lf 11208351879)) (node (lf 2072765) (lf 909805195020632078) (lf 2072765) (lf 2072765)) (lf 23757406242) (lf 3195235)) (node (node (lf 927828394321764486) (lf 1157502079175065608) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 57729259970569) (lf 882796790993436692) (lf 57729259970569) (lf 57729259970569)) (lf 2007283) (lf 1134993975837745182)) (node (node (lf 10551960982613844549646) (lf 1125990077601628196) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 122609439694991) (lf 9224263839749136498724) (lf 122609439694991) (lf 122609439694991)) (lf 114852675792886373586534460) (lf 7896026197850478526480)) (node (node (lf 1564839) (lf 7231871349203642138632) (lf 1564839) (lf 1564839)) (node (lf 1108007568553853078) (lf 9076843030437243453514) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3490077) (lf 9371900844932887904296))) (node (node (node (lf 110510650499207) (lf 9298140910026889052236) (lf 110510650499207) (lf 110510650499207)) (node (lf 1564861) (lf 7305649321597894688782) (lf 1564861) (lf 1564861)) (lf 15638257863) (lf 3457393)) (node (node (lf 46732801155093) (lf 1157515273583230988) (lf 46732801155093) (lf 46732801155093)) (node (lf 8560262142083443769480) (lf 6125057705276382412822) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 9150688575524852891828) (lf 1116992771199516707)) (node (node (lf 319523) (lf 1157559257807093828) (lf 319523) (lf 319523)) (node (lf 14027448525) (lf 8560172046994641551398) (lf 14027448525) (lf 14027448525)) (lf 1056895) (lf 7527082313574408159256)) (node (node (lf 93091568025198314593222676) (lf 7305550241306580729868) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 8255135819) (lf 3457321) (lf 9371864822732938641460))) (node (node (node (lf 7379454317793767399556) (lf 9298239990318203011150) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 178126521466949) (lf 7453367389375915655182) (lf 178126521466949) (lf 178126521466949)) (lf 128108474212521) (lf 3187075)) (node (node (lf 118207768879239) (lf 1157536164438687758) (lf 118207768879239) (lf 118207768879239)) (node (lf 119860459299010) (lf 9076680872263355498518) (lf 119860459299010) (lf 119860459299010)) (lf 9372063017957968363702) (lf 981896874993221667)) (node (node (lf 1324087979945549858) (lf 1157562558757945448) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 5704818709) (lf 9224416963235979001894) (lf 5704818709) (lf 5704818709)) (lf 3318163) (lf 6715371534432717832222)) (node (node (lf 16577388711) (lf 7453223273088327909388) (lf 16577388711) (lf 16577388711)) (lf 14832804045) (lf 3342661) (lf 8855401025763917086774))) (node (node (node (lf 13758472325) (lf 9298276023513268551766) (lf 13758472325) (lf 13758472325)) (node (lf 179225630408775) (lf 9076842997451894620174) (lf 179225630408775) (lf 179225630408775)) (lf 1639371844329750604) (lf 83566776311832)) (node (node (lf 972878685320454280) (lf 1157536164975558678) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 121509793849485) (lf 8560036937906308562980) (lf 121509793849485) (lf 121509793849485)) (lf 9445854497302812229816) (lf 1135024762163740707)) (node (node (lf 101716168335525) (lf 7453124191697502322696) (lf 101716168335525) (lf 101716168335525)) (node (lf 6376054807) (lf 9076843027138708570180) (lf 6376054807) (lf 6376054807)) (lf 3440913) (lf 9371765736944066543656)) (node (node (lf 12416622745) (lf 891789699281633292) (lf 12416622745) (lf 12416622745)) (lf 17114587343) (lf 3195219) (lf 1080983764853276730))))) (node (node (node (node (node (lf 9463472261) (lf 9298077857433082495048) (lf 9463472261) (lf 9463472261)) (node (lf 172627486801979) (lf 909804097791148044) (lf 172627486801979) (lf 172627486801979)) (lf 1827037) (lf 3391829)) (node (node (lf 43432789811215) (lf 9372063002007264231514) (lf 43432789811215) (lf 43432789811215)) (node (lf 118210990497927) (lf 9076897040647423164430) (lf 118210990497927) (lf 118210990497927)) (lf 201218144944206) (lf 981868287690563608)) (node (node (lf 1786014) (lf 1157560354231730198) (lf 1786014) (lf 1786014)) (node (lf 5436465227) (lf 7305793448880598712356) (lf 5436465227) (lf 5436465227)) (lf 68727731871803) (lf 1144034160575987747)) (node (node (lf 128104447385737) (lf 882780298318872584) (lf 128104447385737) (lf 128104447385737)) (node (lf 65426780905495) (lf 9224480030123436720196) (lf 65426780905495) (lf 65426780905495)) (lf 3277077) (lf 7822320299542938452008))) (node (node (node (lf 7305658333200028598407) (lf 9372081006510169096264) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 4228309023) (lf 6124994650483552600078) (lf 4228309023) (lf 4228309023)) (lf 1892547) (lf 3178857)) (node (node (lf 82209907429036952849072140) (lf 1157532865501102088) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 119310502125765) (lf 1107976775717404692) (lf 119310502125765) (lf 119310502125765)) (lf 68727597867093) (lf 954855485616750627)) (node (node (lf 14966579343) (lf 1157552658723962918) (lf 14966579343) (lf 14966579343)) (node (lf 999913480378728590) (lf 1044925280752042020) (lf 999913480378728590) (lf 999913480378728590)) (lf 8523833463) (lf 9371864802941729341456)) (node (node (lf 7583703081) (lf 7453376393276635529224) (lf 7583703081) (lf 7583703081)) (node (lf 8120901657) (lf 1126027458379612264) (lf 8120901657) (lf 8120901657)) (lf 3195173) (lf 9150566937645734903848))) (node (node (node (lf 92919001325701) (lf 9372062994310682837068) (lf 92919001325701) (lf 92919001325701)) (node (lf 2105529) (lf 9076536752677232869390) (lf 2105529) (lf 2105529)) (lf 1108013067185733798) (lf 3252619)) (node (node (lf 1237015) (lf 141296640294924) (lf 1237015) (lf 1237015)) (node (lf 50032947060747) (lf 9002749780780306956310) (lf 50032947060747) (lf 50032947060747)) (lf 66528440148023) (lf 113254932627491)) (node (node (lf 12148088997) (lf 141300532609094) (lf 12148088997) (lf 12148088997)) (node (lf 16174948557) (lf 7453376409769309945894) (lf 16174948557) (lf 16174948557)) (lf 2105597) (lf 9150666008041444212760)) (node (node (lf 16443154597) (lf 9224011624975863758860) (lf 16443154597) (lf 16443154597)) (lf 1126021967399051466) (lf 3391803) (lf 9372026952319524274228))) (node (node (node (lf 42332338626571) (lf 9371927890719907987540) (lf 42332338626571) (lf 42332338626571)) (node (lf 117111478853765) (lf 8560181040999756775438) (lf 117111478853765) (lf 117111478853765)) (lf 9150666052579047833768) (lf 3506557)) (node (node (lf 963857191877664902) (lf 141298384551956) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 42336231399437) (lf 9076689879462610255894) (lf 42336231399437) (lf 42336231399437)) (lf 66528440393833) (lf 1144026468625399884)) (node (node (lf 15503646887) (lf 1157562559563251828) (lf 15503646887) (lf 15503646887)) (node (lf 134705007206597) (lf 9224471006431507546150) (lf 134705007206597) (lf 134705007206597)) (lf 3482023) (lf 9298077834343338311710)) (node (node (lf 8120639543) (lf 7231871351402665394188) (lf 8120639543) (lf 8120639543)) (lf 6376087639) (lf 3293511) (lf 9372062982216054931510)))) (node (node (node (node (lf 13221601413) (lf 8855392028460266979400) (lf 13221601413) (lf 13221601413)) (node (lf 4094074909) (lf 9224416948942327840780) (lf 4094074909) (lf 4094074909)) (lf 1810649) (lf 3408225)) (node (node (lf 10671497359) (lf 9372081028500401651824) (lf 10671497359) (lf 10671497359)) (node (lf 8486430125394151096454) (lf 747687700647411732) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 7584194641) (lf 927827290380066844)) (node (node (lf 10478164998020239958028) (lf 882795697723179044) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 6375989323) (lf 9076680879959936892964) (lf 6375989323) (lf 6375989323)) (lf 139654890217690) (lf 1144046259834699888)) (node (node (lf 1044936279962468488) (lf 9224047651573859532808) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 122609976533143) (lf 9076707920249398837318) (lf 122609976533143) (lf 122609976533143)) (lf 3326231) (lf 9298077839840896450600))) (node (node (node (lf 40134926016521) (lf 9298086866831360507980) (lf 40134926016521) (lf 40134926016521)) (node (lf 17114325175) (lf 8559964868217642598414) (lf 17114325175) (lf 17114325175)) (lf 15638241477) (lf 3309933)) (node (node (lf 114908697043081) (lf 141296371859464) (lf 114908697043081) (lf 114908697043081)) (node (lf 128107668906183) (lf 1107993268392067092) (lf 128107668906183) (lf 128107668906183)) (lf 1675407239156768852) (lf 1144006672784883747)) (node (node (lf 270361) (lf 1125991174495322145) (lf 270361) (lf 270361)) (node (lf 5436465169) (lf 1107975676206350372) (lf 5436465169) (lf 5436465169)) (lf 140204578889919) (lf 9372026932528314974224)) (node (node (lf 16241836212) (lf 9224416946743304585224) (lf 16241836212) (lf 16241836212)) (lf 14564384921) (lf 3326245) (lf 9372026945722454507560))) (node (node (node (lf 110512261177481) (lf 8855401038958056620110) (lf 110512261177481) (lf 110512261177481)) (node (lf 1630403) (lf 7453232281387094294542) (lf 1630403) (lf 1630403)) (lf 62129453998121) (lf 3375481)) (node (node (lf 47832447049751) (lf 1157507577135939598) (lf 47832447049751) (lf 47832447049751)) (node (lf 12175328519692063703115) (lf 7453232285785140805654) (lf 12175328519692063703115) (lf 12175328519692063703115)) (lf 1684415537855774774) (lf 131948912001059)) (node (node (lf 12148056197) (lf 141300801044554) (lf 12148056197) (lf 12148056197)) (node (lf 16174948497) (lf 8560199068592405823526) (lf 16174948497) (lf 16174948497)) (lf 3187075) (lf 9371765730346996776988)) (node (node (lf 65424633159703) (lf 6051207673089068548108) (lf 65424633159703) (lf 65424633159703)) (lf 8389369933) (lf 3522881) (lf 9371846809433940754486))) (node (node (node (lf 1207006483456303114) (lf 9372062998708729348180) (lf 1207006483456303114) (lf 1207006483456303114)) (node (lf 125907840311429) (lf 9224263827654508593166) (lf 125907840311429) (lf 125907840311429)) (lf 7315742795) (lf 119859854393379)) (node (node (lf 1253401) (lf 141302814277652) (lf 1253401) (lf 1253401)) (node (lf 59929625468941) (lf 9076707893861119770646) (lf 59929625468941) (lf 59929625468941)) (lf 113643749955258445950812216) (lf 1135020364117164067)) (node (node (lf 57727112241189) (lf 6124949611188743929864) (lf 57727112241189) (lf 57727112241189)) (node (lf 134154915848388) (lf 9002902928456405270596) (lf 134154915848388) (lf 134154915848388)) (lf 3178761) (lf 9372026940224896368670)) (node (node (lf 8120639529) (lf 747674511205515276) (lf 8120639529) (lf 8120639529)) (lf 14967070935) (lf 3539273) (lf 1135019264605519930)))) (node (node (node (node (lf 11208302727) (lf 9298122893429356281928) (lf 11208302727) (lf 11208302727)) (node (lf 12685058205) (lf 738668406630416398) (lf 12685058205) (lf 12685058205)) (lf 2105561) (lf 3514795)) (node (node (lf 113810124955783) (lf 141303619682337) (lf 113810124955783) (lf 113810124955783)) (node (lf 57729259987013) (lf 1098968476816801812) (lf 57729259987013) (lf 57729259987013)) (lf 140753663492304) (lf 918821190502735902)) (node (node (lf 34636696838159) (lf 141298250907684) (lf 34636696838159) (lf 34636696838159)) (node (lf 114912858267791) (lf 891802893421166628) (lf 114912858267791) (lf 114912858267791)) (lf 68727329366109) (lf 1144052856904466556)) (node (node (lf 1548429) (lf 738665112927502344) (lf 1548429) (lf 1548429)) (node (lf 1108007568621101206) (lf 9076897071433748742214) (lf 1108007568621101206) (lf 1108007568621101206)) (lf 3490073) (lf 9150512894450206359592))) (node (node (node (lf 1188989886728896521) (lf 8855401037858544992332) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 516145) (lf 9224047654872394416142) (lf 516145) (lf 516145)) (lf 15369543845) (lf 3309935)) (node (node (lf 936836693155217544) (lf 141296639574028) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 128106595131529) (lf 1099005860212703252) (lf 128106595131529) (lf 128106595131529)) (lf 9298276040563618513108) (lf 1135006070465789987)) (node (node (lf 1319065) (lf 1157536168062566468) (lf 1319065) (lf 1319065)) (node (lf 7583965257) (lf 9224480012531250675748) (lf 7583965257) (lf 7583965257)) (lf 1153061709118423230) (lf 9297861658262689251352)) (node (node (lf 1482805) (lf 6051171644292049518604) (lf 1482805) (lf 1482805)) (lf 16711884953) (lf 3309863) (lf 9371765743541136310324))) (node (node (node (lf 7379454313395251101828) (lf 8855419053356566134862) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1459212463857270853) (lf 9076545759876487626766) (lf 1459212463857270853) (lf 1459212463857270853)) (lf 1621361843598065704) (lf 3473785)) (node (node (lf 87421443301511) (lf 882794047180668942) (lf 87421443301511) (lf 87421443301511)) (node (lf 120410416455883) (lf 7305793441184017317910) (lf 120410416455883) (lf 120410416455883)) (lf 140204310323383) (lf 1080973869248479267)) (node (node (lf 1368103) (lf 141302814310504) (lf 1368103) (lf 1368103)) (node (lf 22683533398) (lf 9224281855247157641254) (lf 22683533398) (lf 22683533398)) (lf 3252619) (lf 9371864809538799108124)) (node (node (lf 12819292311) (lf 9224047653772882788364) (lf 12819292311) (lf 12819292311)) (lf 14832853197) (lf 3227973) (lf 9150512902146787754038))) (node (node (node (lf 13758505101) (lf 9150666042126304673878) (lf 13758505101) (lf 13758505101)) (node (lf 8412670170696942895236) (lf 9076707889463073259534) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 68727060930667) (lf 981863889644052496)) (node (node (lf 84628054252200188107194376) (lf 141304022384660) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 114912724082829) (lf 7231871364596804927524) (lf 114912724082829) (lf 114912724082829)) (lf 136905775554745) (lf 1135023662652096547)) (node (node (lf 89462576903014139050622984) (lf 6051171642093026263048) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 5973401671) (lf 909834884116725828) (lf 5973401671) (lf 5973401671)) (lf 3326221) (lf 7896026211044618059816)) (node (node (lf 12416639129) (lf 7453367388276404027404) (lf 12416639129) (lf 12416639129)) (lf 14967038159) (lf 3391821) (lf 1117010363385823290)))) (node (node (node (node (lf 13355835527) (lf 9298239987019668127816) (lf 13355835527) (lf 13355835527)) (node (lf 16980091037) (lf 1098956382188765198) (lf 16980091037) (lf 16980091037)) (lf 1892581) (lf 3228003)) (node (node (lf 9346855575561) (lf 1157503178686709768) (lf 9346855575561) (lf 9346855575561)) (node (lf 99135754527527676485877828) (lf 891803990382395412) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 16846348531) (lf 1144001175226703902)) (node (node (lf 86441664369572614550765582) (lf 1157562554194542628) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 122609439662223) (lf 8560199067492894195748) (lf 122609439662223) (lf 122609439662223)) (lf 1153060609606975676) (lf 9150404794865009737744)) (node (node (lf 1368207) (lf 7453232278088559411208) (lf 1368207) (lf 1368207)) (node (lf 5973401673) (lf 9224416983027188301898) (lf 5973401673) (lf 5973401673)) (lf 3359007) (lf 8855401018067335692328))) (node (node (node (lf 92919001325703) (lf 9150666036628746534988) (lf 92919001325703) (lf 92919001325703)) (node (lf 1564857) (lf 7453223274187839537166) (lf 1564857) (lf 1564857)) (lf 15638257831) (lf 3482023)) (node (node (lf 46732801187861) (lf 882794047046451212) (lf 46732801187861) (lf 46732801187861)) (node (lf 8560262142083443753096) (lf 7231862349700968775702) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 9298276040562678857908) (lf 1135007169977434147)) (node (node (lf 1351717) (lf 1157560357318737988) (lf 1351717) (lf 1351717)) (node (lf 14027448521) (lf 882796793678037030) (lf 14027448521) (lf 14027448521)) (lf 1056893) (lf 9371765728147973521432)) (node (node (lf 12416622757) (lf 7453124193896525578252) (lf 12416622757) (lf 12416622757)) (lf 12765696389844770185290) (lf 3506473) (lf 8855392017465150701620))) (node (node (node (lf 1006739467) (lf 9372026966613175435342) (lf 1006739467) (lf 1006739467)) (node (lf 117111747322053) (lf 9002893891570336563214) (lf 117111747322053) (lf 117111747322053)) (lf 9150666052579048063176) (lf 3219847)) (node (node (lf 118209782161559) (lf 1157552657113350158) (lf 118209782161559) (lf 118209782161559)) (node (lf 119860593516738) (lf 9224254824853300346902) (lf 119860593516738) (lf 119860593516738)) (lf 9372063017957968232630) (lf 1080976068271767587)) (node (node (lf 161631833481250) (lf 141303619682412) (lf 161631833481250) (lf 161631833481250)) (node (lf 7852433429) (lf 1098969576329019430) (lf 7852433429) (lf 7852433429)) (lf 3326211) (lf 7895963155152276619294)) (node (node (lf 16577388695) (lf 8560027917512914272268) (lf 16577388695) (lf 16577388695)) (lf 16980353237) (lf 3162439) (lf 9150548930943806783542))) (node (node (node (lf 13758603405) (lf 9372062999808240975958) (lf 13758603405) (lf 13758603405)) (node (lf 179226167279687) (lf 9224416950041839468558) (lf 179226167279687) (lf 179226167279687)) (lf 1639378441399517260) (lf 900803493189935128)) (node (node (lf 14698143901) (lf 1044923634303172630) (lf 14698143901) (lf 14698143901)) (node (lf 990906280989769924) (lf 747687705345048612) (lf 990906280989769924) (lf 990906280989769924)) (lf 9445854496202495295672) (lf 1144031961552699427)) (node (node (lf 92919941079177) (lf 9002650693891923230728) (lf 92919941079177) (lf 92919941079177)) (node (lf 7986667591) (lf 9224416979728653418564) (lf 7986667591) (lf 7986667591)) (lf 3457297) (lf 900812289283145768)) (node (node (lf 16711622837) (lf 9002902897670079692812) (lf 16711622837) (lf 16711622837)) (lf 14966972575) (lf 3227987) (lf 1117024657037197370))))))
set_option maxRecDepth 524288 in
private def p23082 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa42a487e70a76105c2098249048e0914129825f0fb6129c1d183cb065a112427986510ac6181c1b180fd0e7e02ec63b432d8a8e15143f4825f0fb615243f384a704c2152c3f282f10052091c0c88147097e12344ac42f18a8a15243f3854b0fca151c3f48419082e091c1968449089a1df417888af057e064423c84370fa2051c12f87b7097e12a445842f18a8a152c3f285490fce0cb4226877d0892151c3f4853b19063224028804f0e7e1c8409783a7067618ec3e883cf08f2315c03280ab0af615f42bf85630aca159c2fb85930c260bcc17880f5080a094c18787d9175a1f8426f838512c1315e2a2854b0fca151c3f48479118e01ac63d463b8a8a152c3f285490fce0cb4226877d009e1c84028873f19061064209863b0606097c1308c5698f731643a74c578a8a152c3f285490fce11343be8547048a066c62b8147097d18ee2a2854b0fca0cec0978065015615ec2b185990c7601fc3a7463b8a8e15143f483d30426043a196c4170826177c1968c7f06d5177e2a285490fce105c124824703e23224638432d8a8a15243f387db0746151c3f484a70a961f9419684790fa214ec12284f30ca615942be863b115a31bc4588721085a06a425f84b70bbe10940cd814708c118ee2a285490fce1f6c1d185470fd2129c29d84f30cae159c2de86530aca15f42a587e5065a11e43e884190826091464185df0606066c13082b7027e25640bd84bf028e1df22efc06500ee1c840988c7a865b15142a487e70a961f942a387e90a7622bc4ab82b1056e320c196863b0aca194c64485df0fb6129c1d184f28bbf15142a487e7115e32244ab82b1056e24ec4a3829506b2321c1d0827f04b62f142ef4c8983de07c43be80510e7d321e457895705620adc2a2854b0fca320c196863b0aca194c2a487e70a76105c20984f3190b12941b9432d8a8a152c3f2853b0832104c206849106660cb419d87d10fb21c8418180ad0651320e0d381a90efa013c3904c81882e092412380fc98ff15142a587e50a8e1fa412f87d108f222bc15b895698fb06a463dc33b015531e612f836a98ef1d3c03f811298eb084c1e984f30a3a1944331866098e731bc390802b18e303f439f4c6f8832092403b80b698db16b42edc60d0bb531ae63487b698af151c2a287e90a921f9c3ed84a718ad31a60a381ca98cf0d744794c6580960012631c8f509ce23ba630c25918bf10742e98c5d8cba186a62bc545048a104c12481130e9e23cc20b8c5718b61cfc05d836d0fb5316e20b8249048e03e400a80fc98af151436184130492091c122800511e6044c3a78c57039606b262cc413049209140894c578a8a105c124824717aa00243ed80fd01761cfa62ac4a30369314e03182d098a30c2c4a54bcd886a180624e8bcc8ab3000430086350ab1313e20c8417001e001c15f456f8cba15ba5efcbdf02bd302e03881128b7316e4605827e989b06e40a24c4b828e0622149c24f052531161a28c44987308ac0b08c389893126c2154c4584be0aea61dc3b106d92306126833f07e2311461d841b05ae0ec413c44978a960d2c24b48bf917e23041254c478a96125a622c3d507ae09e2621c5cb04753106246848698770cfc61d841a987f093413b4c3d828e064260fc4df183e13742148005050e0e5261dc2a70645138e12782850009137e26f842509c530e60f18c37894206ca61ac429000930ce24f84da986315ac30c46158aca194a2b4c5690c2a1012335c381163519a633586688b13197c2c44c2f8cc6170a616c18f004a0af2487c911121e092a615c40f057d22f62178276917708540a388bd1176092a48ec91d123e092a614c1371842105c1254c27893e10aa612c2150495308e21b82fe97f72fec2c44c21826e03ea60fc4270886110401380048bff17c42ff4c1d84a20b7a1bec37d06f2101260dc66b0b890a2e127828a98330934154828a982f1284215462b8cba18aa60acbdf02b5304e30e841c8b1718d42c54c118832104c00a80050016001c1814c0f848a0044007819a8f071064124878180ee02ca3bfc54b0a921e0c3bf844b0f01179e30685e69807152c2a48c028ac315842dc4c0d8b720a04605c5610bd130262a985e1050115e632f857897f30c345fc4c078ab20002602c00b00091f8e2a58549089e11443f14c03889e114443b4c0186fe2ffe140835717fb17845fdc65f0bf92fe62378bca8be3191c2f84bf784ba2fd62e9854f0a9b153400045af8ac216ba5f9c4a308552fc62a38545084214325f7c5470a8a128c2864bed84a2003c17d827897d72f142fd45858cba16125f4c01500092f9e30686028c43188420e4be5883a0d54310c62117c718d43004be18552117a0acc15917bf10742d9865f0c392f76239846b129d2f6e007800497b302f44794bd7883e152c2a48419082e10f415d846897ab105c209801106e52f4e310841c97a319742d24bcf88de155a431c4c710c52f362a48547038e12e25e5cbb705a917ce30685f29793244c0b7894c978f007c002455785a617c42ab85558aaa00025dbcbb70be12f1632e85d28abb1074311855b8aba156c0004bc3803600125e0c01300092efe1408bbd8bc2154c2a8c55100012eee30e8bb98cbe17825dbc5570c3f187c20e4bb589b6077c1ca4bb38c8e187a5d8c65f0b652ebe09e815e975b106420b82830571) (q (ReplayFast.packedGroup 6 0x224c07e8745074e07c403984f30e4e196c0d4833b015615ac2c147578a8a30b43f885490a8a211c12482470052105c61680fd0e8a003c3b481bd0fb21e440c4843f0a8e2124016880908ba01e43ab8c6b0f7a1edc637c4a9017223ca635c245037a151437382470396315e24e842a985b06f460dc24503351f6601485450832105c1248247183602dc3ec4c1b8a8a00a420b8249048e03f43a2802b0fe301cc3934769837a15242a288470a96210c122819b185a1e442268769189e001c0398809115a00bc39347698a921514423854b108630b43c8844d11de06f448a86e7000a18ec3a287f112021da4078801311591fc600a8021115a05b449347698a8a151c42481bd0a92211c2a58843185a1e4422686e70fe2083431d8745074e07bc29d840d0492090409487690fa2088c27982071836193a617c02b115930b60de82450336151437382470322062c5ddc0170fcf001c00245c3977610720ddc5630b8606ea3dbc5490a8e105c20985b386d612ea23bc01b016906f60ca813f0a92151442385471092152c421841708260924123824508ee112c22688090f2216f439385b30262051c3de821102261d5c0de80fd0e8a02e424688f0837b07ac01480510e8a0e9c05c80f7037a30bc2c846e58832105c123804118591876012818e8b6715142a488470a96210c23b844d0f22151c42484a90b6516f620c8249009e02da23bc4770c3a15142a488470a8e212420b84130b7a129c1b688348b7b1f9c2a585490a8a211c3c881ef08d2154c09f85bc8c3b1f9c2a98545027e1524423854b094a11dc3c8846903de16f62a28245082609240898757025a105c12385bd0e4e187401487b68c3b152c2a288430676069c120817b0b7615942be80a90106068a2dec54b0a8a210c0d38549108e14ec20c8249016e00a4026817b0e8a16f41d385670cae13ca23bc54508ee16ce0a387bc8aa710c42a58549087e060423044778a9215144238547109212a423b8bcd12bd11de5e685450a96210c2a3884908ee152442381eb042212a40db87e7086204fc372853b0376170c2b1865109e60e8c1d2883510122f5420e815508b218742a985b30a9215144238547109212a43f384310dca152c230816b0302056c49547e78a8a151c4248957179a1f964ac85150fc32fbc4ae47db8c3610723ecc7270f6f00ac3db47d18a92151442385471092091c12284a50952072c3de47cf8b32198c2c847b781fa1d123bec01d01691d3e123824503951cfe1228005029e001c0cd47218a961524230805108bd1b0e2a5854912b224640c3846988d2107c23346659152229c14b88ac8bd713cc1518657097f18fc2f544bb897e108425d45f9801a00122bdc2470316063c196c009178105462a5854902a2051c234407780ee0cb411cc41708260db203bc5f9085a15242a3854b0472117c21284b9087e11a425285450d86091c1228c4b028e00a40cd800700ee18ec39f407780ca15142a587e50a921f9c11c87cf08960e9419b853b03e213cc329856500ee04bc2be874f00ea1c840d480aa80ef01942a2854b0fca15243f382390f9e112c1d285470fd214ec63a857b08f21c8403b87d08c77316c00245f98a8a152c3f285470fd215243f382390f9e112c4ab84790fa212941d286c3082e092412385f900ca01dc03f87210e9e15ec0f8863a8bf315142a587e50a921f9c11c87cf089623bc2a387e912ae11e43e886c3082e104c1248247048a066c089874f0bf218ee39f80fd0c73304407c45f9827e15142a587e50a921f9c11c87cf08960e9429d81f1017213cc3db8657028e159c3be85bd034e00c40bd432d8a8a152c3f285490fce08e43e7844b0a8e1fa436187db094e0cb460785f784ee22f42198958865b151c2a287e90a921f9c3ed854b0fca08e43e7844b0832104c1238245065a1f4418180650bee177c03b807f0e421d3c31d81ef03d631ac3be45f7882610642a285470fd2152c3f282390f9e0cb43e8830300ca15243f3844b0d86091c03b807d00fe1c843a7863b03de07c40f5877d0e7e1edc0a38191007e00122efc54b0a92151c21684b7084a117a196c47904aa24ea11cc5450a921f9c2a587e50a8e1fa419687d108f208e43ed84a712be0bc41e7c93b05e70d7447842f18a92151c21987e0847310641788029082e315c15e84490bbe094c2a2854b0fca0cb43e883330a8e1fa423c83cf0a921f9c29d8247048a1f6403282f30bee17e42b185670c7219942488239034e14743be84a5095231aa62bc5df0a8a152c3f285470fd20cb43e8847905e200a42a487e7048e0aa44ab844d0efa06440ca87d98a8a0cb43e882f10052106412480b718ae1c822efc41708260daa196c545065a1df41788029082e09241238c72865b0bc401485450d86106420b8247065a112415f82bd031e098c0128004865b0cb42ef895f12ae11743ec85490a8e1f8624e84b68fb3105c2098c788bbf15142a487e70a8e1fa420b8413094a129c3ed825f06e50cb617880290a8a106420b84130bbe31bc390832d06060afc032807f08921d3c31d87db0fb232142bd47d985e200a42a285490fce105c1248247074e31c22bdc5470a8a1fa410983d3026215243f3853b0af518ee2a385450fd2084c1e981310a921f9c29d84a7074615ee27986510ac61664087432d8a8a151c3f485df05e2) (ReplayFast.packedGroup 6 0x104c088806b185a0c0c12f8821023715142a584190492029405b872f082e091c07e88a1005a1d2206cc5450a96106412480a5016e1cbc30385990a8e223c1e9812d0a92223420984a707460374088836300d6094c06c40dd8a96151420b8249048e02ec07e8748814715142a584190492029405b872f0092158c2cc8547111e084c1e9812d0146097c01f806b021d03661818c2c8147105c2098bcd06e501262a2854b025a02942a4888d083209242c8865101461f1c0248749074e07c407a8029016e1cbc01587af028e14ec123824503960644252844909e5012620b8249048e03e42a285490a96223402481ef01ba1eba024c5450a96028c3e380d910f615142a5853b0ca2152444683a1082e0924123824501fa202400480490396129427940dd8492091c20b80fd18b615142a5870f023d03662a2854b0b96151c4478213025a1524446853b01b2037c06e876f00ee079c113823b0a8a152c2d0812d014a106420b8249048e03f40f5872f0166020c08d41eb8a96151438781a50f5e047e02380048147172c2d085910a8e15142a5888f042604b40528549111a14ec20c824903d6200c3a4883508060e841d2887b10421f6406c80df0ede01dc113823b023e020c059872f0146152c2a28417048e08dc0d280a10f5e047c028876f01b23082051c5450a9615244468835074a20841d0887b08061644401874903d6172c2d08547111e084c09680a50a7622e406c80df0ede01dc113823b023e069405187af00a2227241ac5450a92152c44681eb0a8e223c254853b0ca213cc2c888030e92105c124824701fa2024024c049008e1d12404cc5b1011200e0f5812d074e02e4079479198c623ca3bec5490a8a110c0ee859f894213722b6c12f0f21029605285450a961c3c002800f001a20d43a48547111e152444684170826091c122856d093a2f342a48547082e104c1238007001e167c0c8842d0b8b0dac25b459f801e001c41a854b0a92106420b8031189e0aec21e842d08c115b61b981cb10da1df43e34117885e117a052c5450a9620d43a480a5011a15142a4854b111a07c41d3853b083210341248241016a005400c8017007a00ec094874508d21dbc48088df108e045c26084f10c9e15b42e285470a8a152c4478803041a081a052c241014a0fae009832f802e068a052c0a50a8a152c39788350e920cd41978821005a0fac44f88a90a96151420c840d06520c4c42f43eb8a9615143878549048e006c00e857b1146062442384310876117a197c0a50a8a152c3978549111a20d43a481f1074e04bc2a3888f0a76091c372844917b2020c00e8c6b10be0cbc04a876f07d630f411b8c4b0f8e12a4279864f0ada167a61ec5450a9620d43a4812f00ca30f40534c6b81322f6261ec5450a92152c44681f1074e151c447853b048e15f42b2865309e612a462587c697b3029419cc24102c7058c0d143358006152c2a28549081a092412382410046007c0128129031e06243b7843d08620ce422f887b09c6032c42f8087119d02962a2854b0e5e000c41a8749025e01943d7802b034a2f640188c3d0aca15f405580a5065e020c42f84e3066930f60d2802b0a8a15242a5888d03e20e9c097853b0832105c2c985bb0ca603d40638c2f057a11240bc84f102ae13044234c2f8006152c2a2840d04920904271801f10be227c09480870edd2f662a2854b0e5e1ebc0d288350e9200ac2a4888d03e20e9c0978065082e103412482410026005400c81290ede2f64055857d0aca164c07a80cb072a21ea5ecc5450a961064206832f0652217a449c12f01ee02ac2c986550af9211e2a58545082e103412382410736078c421c87b019a01da19cc54b0a8a1064124828900320a1c42f80b510421cbc0168087113d0cd62a2854b0832092405a872f082e10341978339066a217c410803f06460bec15d483598b61fc4404c54b0a8a1c3c00247f1882e0924123800701f91f661248247082e03e23c5c38110f51c9e22787268223084c088466583d613ca06dc0db0cca24d414d89388e8b152c2a2874508961e2a3a2c54b0a8a1d1441047d1848e30f23dec44d185d159e2b3857e81af105c2068249048e090406b8c21002604a22cfc59f02391e4607b87cf0221036e332829d01b51e2e22887ae8ed324fc17289528e8b11343c54727805e22b2373c5470a8a1524448854b111e106420b82bf104e112c01688ac8cb715242a385451122131c4404615880a13cc30a8610837b091c1228241002e008461440db85322512018c54b0a9211a42a2888d0e921ebc4108451006222b201fc03f0f7a129461680650ed211240de85490a8a211c2a588430a76091c32d8c5b0e8a04bc1d384f30ca615942be86e701b61c9c0d4833b015600a40b181888dcf196c3b487bd085a152c2a482470482118421f843b0dce078c00d81a28dcf1ef42a48769085a152c2308073884a06d201fc54500e61b9c2a4884703de1e4401f80048f7b06f42a28547109201cc3738549108e105c2098247048a072c31d836d0f7a1d1441a877d89522f6206dc4190492091c01d877d031100fe2a48545108e105c12381f103ce1d1403b803f01b630823abc54b0a9210fc0c184608cb701cc2a286e7000901ce0de824503361d5c3b48449037a15242a288470a96210c29d84170492091c03280070fa2))) (q (ReplayFast.packedGroup 6 0x1cd21bec5470a8a15244488031049210642768c5b0e9a0df423b83d1104e02dc37287350f7a1ed21bec5470a8a152444884ed18b61d340f8875b094a00c429d802900320df42f5c8270896174c12985ea86fb106420b837d05710f462a2854709da316c3a680030eb6092420c84170c1211dc41382bd07a2007c05a808088ef15142a38c5b0e9a18241298549112207c425280310a76092420c844b0ba623bc01680f10e6a11dc48046098a8e15141248419082e0afc37388270e6a036c00f80b489db15142a38549112200c420c841709da18e415f86088c7313b42a285470eb615244488031082e104c014863903e20e9c32d844b089a209c3da804f00921cd403281a90676224c05d836b10e1196e27685ea8ca30bb418188488c7313b42a385450a922244018874d0c7201443da844d0bd518e62a2854709da152444880310c13209c22585eb8a8e151420b841306d6166c43844ed8a8a151c38b8bdb00910f462d185490a8e1514209840d04be0bec43884b70176126c47b88ed078e0ef4444437d8a8e15142a4889106fa0e160f781f10f6a01443a6437d855600a425285470a8a152444880310a76105c20684ed0e9a0e9c1be844d0f6a013c39a81a90676182427784c1072622041c2884904be21c405d85eb11d50e1609683d100d602ac2c1857f0ba218fc30c8595080a0e1407a460980620cec0d485470a8a152444883a7025a194c32c86550c2e15f42cb80ab01ee01ac05d884904be21c21bec5470a8a152444884ed0e9a0e9c1558029025a1294018853b082e103447784f30176194c32c88710caa185c12f86110b2e212407a833307a2031c1be8607872a2202276c2ab005204b42d184a50a8e15142a48891006214ec02680510e6a1ed40d4833b089a25142f5895b09da126432984b70caa097c2be884900d602aa2f5c5470a8a105c20684c106fe0e4c44045d3866e112c1d285ea8b97127425c45a3885a10cc2a385450a9222440188419082e104c1b588710b36112c22688270f6a0afc020804b0b43151c2a2859d8e2e00122cdc8ef06ba24e22ccc94512020e04440459189be07aa2b5c1eb0fd1159624c842d0ac710ec215454f88321034193451d8062151c2a28419082e091c0c882bd0f6a116639388268807093c00582ab04e907ae2a385450cb607ac44043638c2e167219ac43d057d0b7e2a58549087a118213bc2ab00b109b624c842a83d7033448341e783c606ae09081a2823f123449440dd886610aa06cc24f06360b7a052c56b0b45028e01885490a8a209439987270f6500c62a585450826092412280a50062044c3ac4049848a2f340cd40318092031c2a385450a96223c10983d30a92223420b8249048e00c401480a310da037406bc3a3025a07c405d80f70f9e0432051c0310092105c209836b018e152c2a2870f082e103412482470482002c0028013003204a41ca876f10f6032c06e40318a96151406b886d048209141238049018e30a43878549082e104c0518421084a0364018811f08be00140c8801106d503662a5854501ae21b420c8249014a02dc39781110e1e0a5406c889d03ce01ac1aa80050bf6099c2a788a70ba6095a06cc54b0a8a035c43680a30a9222341208245048e01240638c290e9207c41d384190492029405b872f0a8e223c10983d3025a1c3c29d8417081a03c4015810d0f5e16642b1865101b2112427984f1095213043e383970356210a06cc419082e0afc37282670009035e2a285490a9622341208245048e01240638c290e9207c41d384190492029405b872f0a8e223c10983d3025a14ec20b84a70176036408685630b361644328856501ee13cc304802d08920d8c4108253057d028e2a2854b048209141238049018e30a43a484190492029405b872f0e1e105c20680a3000a047c0f3802b0f5e1b9419a8459072a035c43d80cb0edd079e2a2854b0832092405280b70e5e01240638417113a30bc0358c451859047e2a2854b0482091412380c718521d2420c8249014a02dc3978417081a2084018802d066a0e543c588a881470d642a2854b048209141238049018e30a43a484190492029405b872f0222046c410802d113a01ac1aa8c2d0bf6028c2a788a70ba6097208dc4170826099c1b541118772042408240d7881a031c12082490252152c2a48545082e035c00f801d0e920e5426d884681bb03e43a440a38a961514005826304da208443680dd0235012602480a51835012608f80a30092158c30385470a8a152c44783d3014a1c3c2a4888d0832105c2098249048e0444181825304be21b425383a306c602ec31c8748822301242b180a30222105c20981e7094a0db20f3c1e7014a2f3446441e78a8a152c01f811f01460024387806b0e5e00f40024111807e002433085470a8a152c447821307a61524446853b10da129c1d1851d03ce181c2cc83d3025a0444176836283cf152c2a2870f017607aa08fc0a30012151c2a2854b111e02943878549111a10642098821023e21b42538227060600fc12a893d0976051c0f34227886e09da0f5c63b0e91079e05180090a9615143878549111a1d142348be91201047e5e682388147152c2a280490ac603644368599023e028c2a2854b0492091c20b80fd0e9202e43e381470061047e2a2854b0832092405280b70e5e151c44783d3025a) (q (ReplayFast.packedGroup 6 0x151c2a2803d082e104c1b9887106be05ee479835b11d103d607a800d00e21682055c5450a8e0924123841701fa1d3401e8549112200c401680ab1162036c45040f58a8a151c1248247082e03f43a6813f009a00f40188413048a044c0bd875b017602e443887c906e610dc07a806b1092051c12f87b505be116207ac5470a8a091c120889d005622ec3da404d807a151c2a282490832105c2098247048a013405a873501ea03f4089874d0eb605ec05d836d10e105ee45b88a1013e2332085c2fb010103d62a3854502f61064124804d016a1cd420b824701fa1d34085802b0f6a061c07a410b809a227c08588a881570e9c19d81a90262112c01680ab0546160c2e885ee82f701c42a385450e2e01e400240f5919a042c475404d8a8e15142a488910062092420b840d048200a4026844b089a209c3da832f00a2013c3a68735025e07c41d3833b02f602ac2bf863f0b2a03d406381290ee2032c3034187807a151c2a28247048a1d6c05c8c690f9105ee2a2854700621524448804d089a1ed40bd817f037905ee03280310a8a151c2a48891009a112c413844d0f6a01443a68449048e062c0548179807a151c2a2854911221df43c840a9807a151c2a282490826091c122811303961d6c05c87c8809b151c2a28549112207ac1c281eb065e0c8c15b83330a8a151c0268735026200a40bd86170b0202a405584910c8217442e0863d0c7e195c2a488910a7605e43da8051030e1d341d3816509e5124603280310a8e151429d8419082612440858651126905e60bc8157037905ee2a2854703d60c8c19780290a9222442df81bd02ae060c3da81ef02f101360f58323056e0cbc014803d0a8e15142a4889104921064059804f009a01943da874d03de04bc1d3856b10e201d43ad80bb09da03dc10785970f92185c3a785bf027e05ea2b5c03d0a3b105c209837289db02ec1e6856c8667151c2a280310492106419d83330e6a1e0442443eb91de072c0dc87c8865f00c42a38545034e06a43da804f0e6907ae0f5832391be2514085c5470a8a106420683130215036e01e85470a8a105c209825306c2036a0f5c5490a9611a40c181bd8482068a0b2c03d0a8e15142a48891082e104c123824503960dcc0b1c7c9095621c208dc95f122e06e4478410b8652219206dc37310e101c6120832f048201c4046c025034501c601885470a8a15244488071104e112c20c840d01b6237c4a2808d129a0c8c186886481b701c42a585490482058c234408d8a8a151c20c8249016a1cd40188549112201c4413844b00061c5c46f88ad0a3a036c04f843704ea0bec46240718006151c2a28549082e103412081a3037a05940108017004a1d343f48c1f03d500f62a385450a922244018853b094a01c4224811b18b61d3409781f1074e13cc32986550afa042c032808d007a1cd40d4833b015600ac19c87b4807b152c2a48249083202d401e803b08d1023608580650a8e15142a48891094a046c62d874d03e201c4224853b074e13cc32986550afa04bc01880830232023439a411983520cec053410b8a8e15142a48891094a046c62d874d03e201c4224853b074e13cc32986550afa04bc0188249082e104c123824502261d6c276873503520cec1f5810b0106007c00e80a7015201ac016802b1092209c3da8c4b188a12ea085c5450a8e046c276873518b61d34120810b023200840d141198232027c46680f1119d046645b80f11171042e2a28547023613b439a83eb00620cec12284130492044c3ad85491122129462d874d03e201c4224853b074e13cc32c86170b2e194c32a8611025e1034120889f113a228407a810b018e101409481190ee10fae08d824107d513b61248419016e004c059411b80e211242d184a50a8e15142a488910a9614ec12484170826103412382450482046c014875709da174c15885eb02261d6c09686010e9a07c41d384f30cb2185c2cb80f5018e18e42de846108760e6c0f1856a8c7309140298187033518062a3841300e2046c2e982b70b46152420b86008bd701c408d85d3056e168c2a385450a92105c20985eb0e9a180639084250b8917ae032811b005201c422484a50a8e15142a48891006214ec09781f1074e13cc32986550afa17ac63e87348bd7151c2a2854911220e9c0f8811b005204bc2528071089214ec27986590c2e165c07a80c70ba60ac42d1854b0492105c2068241015a013c09484610ee210ec065839b1101174e2a384ed0a8a1c5c2e985df8c761d322e9c071023615242a385df0a8a209c01484a5112200c429d8417082607c42e9825306d513b608d85470a8a1c5c005873f0f6d0df613382f0823716841be85470a92168c24e811b096d0f462a485450876136a1bec549048e01c42d1854b08d2117c21f8601031107ae1cd81ea80e3151c2a2854911221c5c0188249082e104c123824506fa044c1e884ed01fa1d342f58827089622b4016873500e200122f5c5470a8a09241e8824508260df408987170b33313c00244ed87a20914209824906fa044c2a385450e2e1f9a1e8c4a50a8e15142a48891006214ec62d874d03e20f4401485eb07a2005400c85470a8a15244488031082e103402087b5072a11342cc4477870224021e8c5450a8e316c3a68549112200c41248419082e11dc41386e5057a1ed400f87bd016a) (ReplayFast.packedGroup 6 0x7c62a3854503e204643fd85030ff10f5e1eb82808ad7191c3194447888e109c212856a8afb19742d281408ad7091c12081b503c6006c002856b0af915fe23c803e8afb0914607819b029200245eb456d829e066a2b5c427000a091c5ed8007001a06245eb4507852a05ac23441f18a8e15140f887f489e71fc462c44ed8a96152440c888308a21e9208fc11f0709124609e8bde866f006c19b4489808e03f21ebc5e308e2149c323863309110e9e1eb83a712910f5e1bf83d688b304f419143eb8fa6131442843a7870623ea1cac54b074d0e1612f854b0a92058c282877f0ffe11443f541638a9615242a38162843f0e1412f85030a4e0e5410f43d78702241a1e8c5e705010e9e3cf8c0310290e6e20684170736239446f88e311b6233c293838706650e161c2825f0a4e0e5648383811291097e2a4854500621d1412f844f10490e162a583330a4e25241ab85fd0cbe1784140827f0906300c3cf4337824203b2199c5490a8a00c443f844d0f450cbe0908106864718841ab42df8a96152416f87e30f9611343e642df8a9615243bc877b08961dca151c7dd0eee11343ef42678f2a1e5c225878484bf15242a287450f6508e62938488843f151c3d08c03102d083e32f863083e321cc282887482f3109c21282490826091c1228241036a078c00d8121000a05e404e41eb8c4a10720c3cbcd122505ee004800482f3302c080416391161eb4228881e82a3109c20c841705720af40a6c0131809046628485070039044e2128247048206d4083812103c503ee185894681ef109c20f800f04e903ce2a3803f0fde140c3f640e991960bac4b1405d827a305202dc05d0006016a06dc21b009d02f61f985388157121422684cc8153087c291406b868a0f5c20d4051869a02ca027c1350225013607680e9002a07f407e403d880e102c180402d87560fdc19f841a803b09141238413082e09242a285470e2e00f400e802d009a1d341b980bd009e21c4089875b017e1f240e580090c750136027801d007a151c2a28249082e104c1228373017a0132016c01d007a151c2a285491122092420c84170826091405e80b70e6a04c401680c719021d340f883a700d619542c980f306e6013608980aa805b15142a38419049202f405b8735026200742a488910a76105c12380fb0e9a07c41d386e7089201ac32a86530b2613cc0268827005a229c06d80f6809b15142a38249048e105c07d874d00d619542c98419017a02dc39a801d0dce152444883a703e204c42a582bb087a01343da8461005610c405480f6809b15142a38419049202f405b8735003a091c20b80fb0e9a1b9c0268549112214ec1d381f1089201ac32a865309e6053408c8050829b091c0cf8188823300f42a385450a9222440a68bd502c501ae2a285470832092405e80b70e6a00740188131009a020c2be806b023102f60bc804d0a8e151438b8bc1007a091c2a28547082e0074209837310e21524448817b09561f2412480fd0e9a02f40bc804d0e2e1064002801f0c120aec0a8417b8a8a151c1248247082e03f43a6803d02f2013438b88b111e603c45e1890482f30074003800d0179014662c80510eb503d624f850c80a3007401e85470a8a1c5c20b841306e621c402780bb0bbd013e2a38545007a105c00e841306e605ec4384041879a083c06b401d803a00f42a385450a9222441248419082e104c12382450016003c0088113016e072c07e875b0e6a1f243a680b911e62284255802d10e2099c413401d8a8e151438b80050a8a151c1248247009a006c20b801301f61d3400e804102ca10bc38a854b0a92090402781cd03c610ec250846108be0f440b5829506ea03d40bc805111f203c4452417991f603c445440f591ce23ac028c5b902b9013e2a285470492091c026801b082e004c07d874d008205942a487e90b22105c20683948083151c2a2854911221c5c0188419082e013c028844b089a209c3da82bd00823192028c8ef0a8a151c0288871007a0d7c4ac4051807a08e2027c04f0062151c2a2854911220144413844b007a1c5c20b841301ea07aa027c00b0022013a055c87101761d6a028c04d003e0aac02780110b41013e2a385450a922244018824703221ed422681ea809b151c2a28549112200c4123804d009e0144055816511be112c22688270f6a0aac0c841658a96152421e81178552045a055c03d00a22384027816480a3013c02680ab00a20ac415480bd807a151c2a28249082e104c1238245039603f40b283730f921d3405e88f280a302ac027804d007a151c2a28549112200c420b8413048e09140e581eb0f9211343da819103160aac028817906e61d3405ec0bd10e102ae02785470a8a15244488031104e112c055818703d700f44ac89150a8e1514123824507d5061e01885470a8a209c19b854911220e94026827b08960a842f686170cb2013c01e854b0a76091c122843d08be10bc0e581650cca1f22055c5470a8a209c1248419005202d439a809f015501c647088df09ce238a035c0650a8e151420c841318b20c0c3ad806b1091013e09f804d007a151c2a2854911221c5c01882490832105c20980710e6a02d4004804f104e112c361818701eb0db4113404f807a151c2a28549112200c415582b1009e061c3da844d12b101c62a3854501ea0024038859c830f)))) (q (q (ReplayFast.packedGroup 6 0x121e6c1f51871035e1e680d68b7709342fb4277801609da278c1fb184904b62a084f0821f04b4087410d825a0432296c53d0a5913be2a084ee828304ec0a041438276050a053c131014d146e29f851a80031724000458f8b92163a2bbc5c90aed1636306858c8ae718342b945a18cc6182a2cbc6630b8d161e31a85868b2b191c31645758c8e15d22bec65f0c5115c632f85708adb1974321455f8cba189a20ec6230839101630c84048a73184c20245378c1e1012000c55f000114d61268bda823b04ac08e415d827a05720adc13d02b502f62a280bc8153151c054405182720142085c00f0215089e00882268a6704ec626453183f6312a292c24d117902de09c80b6816304e405840b5827202d213ac24d04e902ce09c80b285b7094416d4129826604a224ac54b0929124e2a5849284e709341394279849a09e2138c24d04e10a461278290851b093c146428f849e0a3a07ec13701f903e609b80f885b3094416c42dd84a20b72291c5470a4913fe2a484fe8a43151429c44fd8a9213f228fc5450a6d13662a2853488cf151429943eb8a8a14c21d3c5470a450cae2a38520864b151c28f423b8476173432a85ba84c708ec2028c310b9d092620e857d0c3508e6090809c83e3007c14941e786fe0faa0dec41d176618ca0d5c32b08160c92089c2e5179d02660318bf880fb11c411c40718a4e2552023cbef0ada01c44a585450492106420b840d048225241c98527022601f4128819f0652236c16d8047074e04a442a876b0f06021c395407d822601c44a589490a4e1064206832109b2067c46d40718ada01c2023c04700e6152c2a484190826008400284670356117c217821e80e3011c0898553081a106404c832904920914120807104a20b6c0cd807f00fa04040028021025101c620684190652105c1c98249082609041e3859500e225a419981db0252041a089c1bd0133067c04c8251082e10341c9804700e6152c2a48247048a0904089860103c6118421581ad093a31a20d5c419082e181c1314099833e104c20683c708320c8420b8393013216844aa8c510dd2182204cc413081a0f1c20b839303e206ac1d34047808e02644918bef0efa079a26cc94b0a8a104c2068943078e13641de88588b07152c2a3813b121a2f3449589290a2a1226246870a808f15b402343eb877a2ffa1cdc3131801011e04c804717de24cc20c840d033e0ca44728313082e10341c9854b0a9225a44ae85a106662144427844d02c21e4a199c5df0a9215141f5407189b20c2c46e4047882e10341c980730492091c199859504a2011c1d3802103b603ac2448168808f0ccc0238417081a0e4c2808419033e06d4194816103b6165c189839a808f0ccc2ca8251082e10341c98073083212740cf832900e20e9c01081db01d605a400281ad008e1f42038c58300e20c4c2cb4595882e10341c9850108260f1c0f883a70042076c0758105036a13cc61a41f18826103428083c703e10cce20b840d072602641238927125a165429385830666139c0c58bcd12551696128842a8b0715242a3854510fa21fc28287f68af710840da41ab848206ac08340f58a8e151407a4099813215b603985490a8a105c20685ea872b14544ac41e7929225144a585830a4e00c204cc157013210a41288413081a091c1208bef078e041c0f381b481332fbc20b840d0726055c1238241034615ec08981e3074e02642f141138242006c08080e709e6001204cc413081a2fbc0ab8241034618241e3857b082e0e4c0d6833701320b6c2b68395022515b620c8417057a16945e04099848a026404d8005020201e42b64609882609140838105012a11da303c01518c9098e13182ba8c07151c2a283c5093e142a300c247048a1084218842d039606ca2f7cbbd04f917b609d81788bd712845da84dc88cf01cc2a585490832105c2338461085e304415d45e392d2257421382a28913122400245e18ec2021c38e417b803205ea2efc5490a8a177c43180768bbf130c26487d68ba7092420c80b5000e02ca2e8c017180917063b180870e3d16fe3b280870e45099e2a582670b7e1144226880a8b7f152c2a4885b089e20322dec195060516e631a8648828b04ec0a243eb87d621522d2c419082e098c15c42678a96152413342a38a96152415145a3878a142a2d0c94b06fe25a22cac595125916760058be888971e9c22587888b2f151c2a2885510a614143f9459586fe248a26cc3110626250a23bc005088f01e402744279266073c484421f80fa0c0a0bcc14502cf107462e85a480e701cc21281670369044e10f895a80e710942a385450a1a01cc08984410826103412083c703460c6c0bc43958a4e01dc12f8927039e2402089c0730882090408981a2870b15242a28031110e11343d4415f882610341e341518a96151c01888850a0a1ff2039c4250a8e15142868072823f11ac5e94073837a111c21d8073070a252a039c1bd088e01cc26c81df08760544213857b023e24cc4ae890907020e5208fc1bd088e01cc26c81df039a10ec08f8927027a057c2db860d0c0611dc0f8859387720d5a08fc07309b2047a1c2c151084e15ec4a285830709137e2538798823f10ec26f8151084e15ec08f44df8a8a152426f81cd0b2311c42484583891a251a1cac25f0a92151426f8395039a120c2c0cc0d175d) (q (ReplayFast.packedGroup 6 0x1514210835109b60dd4301846b0efa16cc317847d08fe123428a84898912249c216892a891304f4244462f8f2218ba2d9c351008e0ee42d98c1c8c6b0d4417082db008e16ce18d82410efa068a244c79109010d4626e860309120b8416e84890a0e149c23580730a96151c20b8413077216cc4b285150c6a10bc218893f06d2246c1ad813b10d61204023808d06a118d6235854b0a8e256c246847b0e161cfa2d9c5490a8e105c2098433086a246c2f681b70b65141e018847900391226235854b0a921224293801d0a2a0e54217842d086224f448c813b0fb62f445e281410a0e09621cac031091a11ac2a48547072a10cc21a8939122a04ec3ed8bd1178a051412e85c9836e0d6425d44898912259421a891b0276168a244c46b0a2a11fc31785db091210bc31a893e8913152c2a3895b0912168a1cac031003a12341ca45a388d61f6c3d2862b12b611fc216851512c91376301846b084213742d18969104e247c09d87db17a217240d948278a96152420b8413086e10d4218894106d2259c4ae835b091a139c43444dd97de15240398545084213740e6860308d61df42488932901b0a5463089408c07180c4b185450a8e108428583c512c5180e301890308e215ec0e681db092224a2301c4210a92151420b840d018e2034301839712c2168c4b184710a4e007443f86ff17a62f8c1a984a712be10cc1e745a38842151c2a285a28c07108440680730a92151426e8603039a258c238877d125204f45e9858b17c603541ab8825822a0ee4083481597de258a406c0730a9215141ba838309b625823ecc38306451b6600b80048daf0bec16d46d58a96151c36c86d708f21b523a2c3590fb1167e08c8046884f123441f411988920a5408c8bef084e093c039859f060a1874145828f05be008c40a459f97de0a544078413081a0f1c20c840d020e026c1934427882610341e3874512c625542378073039a167c2138023051e0c144068933027a187c2f88c53065e23923a2c95512c60b843fc874501d1109e4b48073082e10341cb8427102f0094148459f80e615242a2859e901301cc404480f8892187413348018232011c127880117de0464235880f102e24ca410c2e108061fe240bc45100b920060398963100210aa40ac4d50855204624f8396901f0a540238025101b01cc147880b883210340cf832680b3005c004817f00b12026127842a9003126c24f895f09ce258230ec073048e18723fcc95505ca250230ec28f0032187208cc1190ff200c42818501082610341e3815082331fe4280854b0a8e104c20683c7110a046440044058942136a052c0a50809200e1de88848fff14040af47fd86ea0d5a3fcc7f9052a1234023847500e6106420687f7064e007c14883750ffa1f3a265c52709951ff609e819f12511fde03987f68ff71cfc23f47f9891a253a3fbc08d051d1fd60dc81428fe7059c29988ee8fe31f2449e835b06be23a23c3c54b0a9220443c3844d101d03d6209840d01ea0f1a3f7c24f011a00123f6c0190fcd18ee31d82808b27164c60e47eb8bb612023f4c5e704f90236120801f0119178e2f184808fc70d6c31e476388e215721a8cbe70bb60d6c1a8876304b50d461ad83508fbf006414847dd894e1f6662f825a8fa7053c0d94045808a02da3e8c3bd06ad1f3e1de83228f5f16e45e944d589aa1eba3e6c13d0c3d1f2e1ad89588f930d6c633406d80be01b2308c05f0c211f1e47b852711e91ef64ae852712b51206240841c8f6b00940c447af882e10341cb45a78b4e2ec40ae4457982615f422b47a9802209d23d3c3b107520a2a3d2c48d0f471cfc23e47a191ae236420d4797852a118a3cac0b701391e465f383568f170dfc1404789920223fc1254639870618e23c2c3af01f91e0e1c183528f0307345d7477f85ca184a3bdc35b154916d62dc85b4872703941d783928ef30a6c13e477386fe09fa3b8c3590edf0ee41aa476b869202ca3b2c3530ec70a54330c37505210ade15b86608e47155439185f10bed02f6288850d045e02f23b0c1f909f91d6e12c8c6d02811d660b8815c8eaf10bc15482748bef0a542fb474d840613f23a4ca9d0a662d023a2c00f04e91cfe31587da8e672f44331472f978a0962395c295051d1c8e5fa82588e430d1c24a471f8682125238ec3590c790b5616a85ff06a9115624684548e2f0d7c1a9470f84f20d641aa46e9804a1952373c00b055630fa361c2a5051d199621e82a9051d198e0b681408b87170c32f46618016149232ac43d0ca9197e18582808cbb007c0118a288cb7073c5d7465585520a42329c5c304fd1946170835904f119261d684fc8c8f0934217842a8c870a541ac8c3e815b02b402b4641853609fa31fc4e7096118f62f1841c8c772ff41a9463981e2034c2c58c068c6b0d6c12e4633978a095a318c22d025101b604f806c8c5b0c345df462986fe0e0c56045f78bee0a3a313c35b06be2a42312cb0d06ba2a5a311c2e506ba0972310c1730281186e1ba8305052518665f385ac8c2f0a54182828e8c270d742ef4611813e15542ba806c8c1f076c62a460d8bae165423f40dd849a126c06e460b886e09e2304c2e504b9181e0118601849e17e22fbc30505a117ae25181b28bc72f9c1a945df86a62fac12e45c7849e171a2e7c2eb05a1173617282588b9306dc0a245c78046) (ReplayFast.packedGroup 6 0x10641a88413070a0bfc0de842d0572123423c803f0c2606f415c848d085a11e420c835108260e1417f803f094a108403985490a8e151426d80f506ea142c4ae85030efa122215ccbf1006210b4038841906a2104c1c282ff02f2011c0de80ad17ba152c2a482b90f7a0c3c183c35117ba149c281891b0ed204ec18342b9806210b420c835108260bfc2a5840d078e0ae449c895d05ca140c41d42b988260d4420683c7084201cc2a2854909b600c420c82ff17ba152c15c8503061f25043fc883f0f1a0c3c22882588573152c15c885680e306f41a8807117e2255428a8951085a0c8c4a642b9850613b2038c1bd06a2254c15c842d129a12340188bf100e10ae61a880ad12260e1449b8bdd0a96152415c4385870a00c421983cb072a2fc44b3439586a22f742938503072a25921e5c0ad037a05e421784330fca0d445ee851517de247c09d83a38c3e15ac6204385886610bc0bc81bd015a0d445ee84210a8e15142468479122a25344ac813b0a2a257428583b9060f2edc1674269884600120bcc179060a011c039808d051e09a43f742578a8e15242a5888b12b212ac3a787c482f30d442a585470832104c17f8179007e0c1c241884082f305e420c841304ae0c441828047037a108c20b840d048e091412082e505d61e8445f801f0b321fda183c1bd08320d4420982ff070a02b40bc825706220c140238bdd00e6152c123824504821e3436f808d051e0a5418383a318c2243a1d1c41906a2104c17f854b082e10340b7830f04b2113c3d0430f8dbe317a183c41906a2104c17f854b0dbe318449c417988320d4420982ff04ae011c0de80ad0a961524224842d08d20ac414a84cb070a10641a8841305fe0c44183830f17ba152c1238245048205e448782e50dbe31820bcc41906a2104c17f8bdd0a9614741d1878d0f320b940bc43a38a96106420b8413081a0e8c41982e509750e8e2a585490a760f2c0bc82e5107e13740f783a3112e18520bcc13b127a12b40bc44cb8622152c2a38419082e104c206801d09061eb442082e5122212ee3d088a702da113e0cf892084af0c1402381bd015a0d44039854b0a8e244c12b801d090602343d6828f052a113c49b84bb129a10b44a884cb10d60d8447644cb86a202b4489893702762f743a244bb86a22f74224843909760d6412d85d70b2a11ea25dc5470a92115e25d81b70bd9113e1a8842f055625340b988aa84af0d440568913060a011c0de854b0a92095c2178433129a254424687f704ca0aac455817309be1eaa1c2c4830afd095e1a880ad122624dc5ee854b0a92095c15cc951087211a414a8267827607ac3ed85af178a0514256825a84af0c141a88937015a244c0238bdd06a210b44a6813b00e615242a381eb0fb617b42d78bc5036e188425d88ab06b20064395825a837b095c023407d837a01f212bc815015a245c133896104ae0d444a78545082e104c20685010a4e00741de83c7070a255c217842d06d2257c253886684cf04ec1a8894f17ba108403985490a8a136c1ba8bf10f9e258a12bc0ad122e04ec1a8894f17ba108403985490a8e1514133842f12ae2f4c5f182b904ae258426d837506ae0ee41de850b12c5095e5f78256857315242a287b304be05cc15588ae84cf02b448b813b06a22f7403985490a8a106420b8267085a255c15c896117a616e45f789630a4e13343d9825f039a05bc15f8929003205a2190c02502d10bce3d784ca857310b41a88bdd084201cc2a4854509b60dd438e895712760bcc2a585490a8a21a4437879b0906113c4268bad0f0d099e0568917127604ec2a585490872257c234829506a22f743ed8bc504ce096a056c437086a160c49d895f015a099e1b088f0815b10dc21a841708260dcc05642578a4e258a07dc6ab08ad02b621b84350b0610c44ab80ad01f624ec2a4854510de1bd43cd8481089e176c12d40fb92be24ec21080730a92151420b8413089a139c4b084db06ea0da41ad86a70bc61e72056c583086a257c1a884370862255c49d8bdd084201cc2a585490a8a105c20980ad09ce258426d837506d20d6c379863c815b160c21b893b06a2253c5ee84190826308c21a895f0862255c12b82e7118e003407d854b0a92103438487db0abe114c14a829d0fee22bc1938019015903ee4ab894f0832105c2068321057203ec13345838b06180a317c951126e152c2a3841708260da41ad886a8c070d4421b893717ba10642098c23086a2544218894d091a11fe12b82ed032a230a12bc54b0a9211fc41f878d0dbe129c22882568b0710641a88413184610c421b858312720b9401f86030c27256c29387e08c07108403985450a92136c1ba841906a2104c611803f086e10c449c84350a96105c1b487cb10661b6c2f14583886e0d442a5854708261034246858305ca180c5f88941078e200a301c2e5086e10d449e83510a2a16ce5f887f88b07123420c83510826308c5ee854b0dbe1e9212bcc5f04ad13762a58549107e129c419447f8a9615242a388410f1e11344224459848e00643da4323891a00c4281846b0a9201cc2a2842109b60dd43be8323027a160a1cac42100e615142a484db06ea1df422c892a86a31374301847f0a0e0e5426e860308fe007428a8507084201cc2a2854906a2136c1ba842f085a24f430988f288ff18d426e854900e6))) (q (ReplayFast.packedGroup 6 0x18417582d3007e1b7441d85f3090103ee20c8413060203d423a854b0a8e03ec03882eb025a2f9438284790e0104b61ac82f111920d7c45b40fb8a96123441d40cf877a03d2066c3050ffa0a4a065c54b0a92091c6278007001a206c40c8191089a112a03bc04700ee05e414482870fed01de03b8025003e235420c8019016a103412080230252012c039854b0a92091c0f1892d01960a24143845f0c3a249c2cf880f04be0b7c26285be819701dc012892d048e090401181e3003e235407a854f06220cca03bc04b00e6152c2a4807708c2011c00f833880ef011c0ab80f50832105c20682470482008c00c801f184204a405a818f025a0a54142828702f2078c03b80cd119e227c4718171039e1d743bb80cb0e750336123824102ae05e40f180cd0546033c0b888b3039e228a067c75f0f26021c38d40cd848e09040ab81e3082e30842a48163019a240c451890708de05c426380fa819b073c06780cd116605c439c41638a96152418887d50eea11343eb4077848e09040ab817903c610340948549048a237c3c4895b0666073c03b85e109861702096c12d02f20a243fb412d8046105c2068397003e10340398419064e0a2a07ac047025a012c20c8413004a062c49b80f5080614d418040f5915606f44a8818702c62534025859f129e11ac096802500e61524123877d093a2f344a98913032205cc0b480f501f5061e09d8186837b253c0b1894d091a04b42a5854903de06f438441ef929e058c4a6848d0096167c235812d0fb6157c22981bd89ce1df44a9418b929e058c4a6848d0096167c235854b0a92151c20c84170826094c17f81bd12a2062c15f881d0daa1f7440f418b837a25440c589130832104c12982ff129e058c4a6848d08d604b40bf847e837b061c0c5c163129a012c2cf894f08d615242a3813b0316254420e85db04b60d6422b418b8276094c4a78163129a1234025859f08d6129420e87db0bb6157c12d8453094e18ba0b1c12d0aa6244c09d804b0a9601cc2a4846102d6253c235824881eb012c09685490a8e139c4a884b706b218f41c180f4825b011c096801f124a253c02580730a9615240c5845f051e2534182846b02c631020c5c94f08d6011c492804b00e6152c2a487cd0b2a01740b58461129a2f242468171032a22ac46182ab126e0bb423e417980e615242a2840482c715ac3e6412d97de011c1278413081a09141e3812d004611dc082414b8832104c03d8300825b1034120812908262fbc20683c7020d03d60ed88fc811715e404540f38ff2258a046c547007e20f428280f280e3091c1228241011a0bac45f82e50119012e038814b0095023649d82e7118d012e038808d08ba091c0c8804b0dca09a2046c08d086201c4023845900e60a3c2118247025a03d40c4412d848a1f9c0cd40f586a2202a056c13b095202b2046c08d086a01c41a88419081a03d402383270c3903d6123819f031502b60b38142811b01c40a58071048e062c0c880170872091429a819a80e30d442a5854917ba02b40de80f5091a02340388469122a253409d82e502f224e2038c1bd01ea0234038801d091a011c056835117ba04b41728163122a24e409d817988661fcc4ac416385ca10bc1588911114e04ec172835117ba07ac5f885af1282198c29389210efa24fa096c1bd01ea1234056835117ba244c4a6813b085a25440f585af0a6623b2046c0f5037a1234056835117ba152c2a4808d1226253409d842f08d224dc14a8c60811b01c400e80f5037a12340bc804706a2108403985490a8e151420c840d011a058c417878f108a1b8c1938283013607bc26d88390ece130c1d083e9045204b432786690b4614b20b1c3510832104c13082fe811b01c407a8179008e0d442a585490a8e1064209840d08d2058c43088450f62208c19382ff04de023404980570e4e1cc20b1c54b0a9211a403880f5037a123405683510a8e10642098163100e0bfc137826b086616ec409874f09561ee20b1c1bd01ea1234056891502762254038801d091e05e4023827b06a22f7429d83a502c612fc30f8bef0be225741678529077614e20b1c5470832104c206829f0542094c17f882f0f1e0c9c049802f0e4903d60388179008e09ec0de80ad06a21084039854b0a92151c2a284190826222c42e87ad03de095c26084db050611a440f8163074a25340968657097e099442082ff086603d2132c33105ca0a7a12bc41906a210342a3854b00e205e442e8327003a011c0de80ad0826095c21982ff060e210212bc54b0a8e091407a884104ca095c032819a84cb151c2a4854b111600741a884390ed211a4261828310f1095e2a3854b0f5a1524445801d085e099c13282ab050621ac43c82570986246c0b988b284cf10bc00f81630a6a231207ac3510a96151c20c841305fe0984135842f02c6095c435407182f2011c0de80ad06a210842a585490832104c1c282ff00e203d421c84690562099c01882b9061e20fc3c6882b050620dc261891b116605b4405892c861f0d44183c7690a4e16ca15cc0730a9615242a284170826136c141836910b620ac42582e5094e24f2133c29508320d4420982ff084201cc2a485470a8a105c23c803f04ce136c1418369105a20a4253850d072a259a133c47908320d4420982ff007e2f741838bef12ce2504133891e81eb) (q (ReplayFast.packedGroup 6 0x2fbc04680bf128203d4237854b023209645e280a7011a2fbc48f80fb012202fc4a0816b0eb5046622480fb012202945f7808d017e250407a846f0832105c08c817f057e173436a8c5e82332fbc04680fb0122029405f894101ea11bc2a5872f014d043e5f7808d009601cc2a5854908c2154c0b5875b123d03ee5f7810f0a921b8405f808d17de0a544a080cf814a03d42378c60817f029407a846f0a9602fc36f87a2817f2fbc0468047014a059405f40a7814e113436f87da814f1a8c3ed409197de023402580730a96152414a880108be2572038c41908260c0400782fe807f011c12785490a8e031c0388091014e00fc067887c807f029c04880a5007e01c40638047049e152c2a48479019e21da053c03f00e2031c052808d008e012c20b82471042308445a80fb0a9615242a3874708f21d2a048c38306f202341ba8119008e01dc0398293014a00fc28383e901ea0ba417582e300e215242a3853b083210342b485390cda159c296823704520c9c04180a7012211e404987308123152c2a4876d01221cb208cc89b113201cc2a485451865033e0258073082e1034408842a807f2fbc03880a5011a152c2a484190826033c17f8941007e20fc370810f052a1fac12c410f811a011c02580730a96152422f880502322572067c08d008e05944ae8071014a152c2a484190826033c1808426819f0654067410d891a1c2207dc0f111ed033e60d80fb011a011c02580730a9615245f7891f019e118422f816502d60a543ad8940819f023405280710a96152441f8bef017f12344ae4071819e303c03880bf094201cc2a2854909b60dd45f7808d12ce2504079835b0bbd01c608e8071017e106420982ff01ea0294237808d008e012c039854b0a92151c29d8bef113625a44b3894101e6139c27584e912ba118422f82b102d60a5445a82590baa176c2b8841d006e1b8c34b86df03520cec28c851707da08a413140bf809615242a38bcd093a12dc1ac8bef01ea0294237808d128203cc48f80bb830e0972056cc130afa1152038c047049e01dc2a38545015a01c407f850f000a02342a38413048a052c27980bb01e61d0c02788f701e2001c45a40bb88260914007804e80e3011c1278077017e01c420c841305fe02b406380f5014a11bc0468547082e091c5f780f3128203e447b87430176183412e4071815a031c0528047049e01dc07a85470832105c2098247021a0bfc3aa82e500e2001407c88e9000e1cdc07888a6821b011c1278077017f303c00240ad817e084c05680cf021a303c087815f0209043e02585490a8e105c209849b0b8902fe023824f009601cc05f80cf02c602b40868c49011a011c07a804b021e0594007837d12ba03a42cf8750821f023420b841301e6250447b836b06ba1d4a086c10d019d02b62a38545021e02b407f850e815b043c0678163048e091405684a70f9224f400881cb02a102b607a812d048e0914056416380ee106420983010a6a0bfa096c00d00222f540388752821f10340678413078e0414086c413048a111a05fc0c7082e091c07c83d3014a023407a841908260914096830102c6129c28d866706c6043408780bb017e0bac39e818b0335058e096841908260c0407a841702c606f406780110f6e01c41b987bb18de1d020dec1630317053c0674163825a306a0a8c04b0a92151c2e5808d0bd6259a096c3d3011a019408783630cce146c25284a7095202942a584170826091c12280fb019e003c006837303961eec23c87be81f7106420980fb05fd047620c8413014a00fc17f830101f7003c067c047049e01dc00240cb808e012c40440ad839617aa052c815011b1404209840d078e03d41de804701960594046893b0096152c039854908be0a54230816b01ea11d40528553122e058c09685490a8e1514293841d0fb6007444385db17a202b412d81430b92257a052c0470196012c2a580730a92117c1588461048e06240468bcd02a1023602380cb02ca012c2a580730a92117c158824708c203d4067818901f6106420980470196059417f8501081a02941e3808c814b033c20c8413008e032c0b282ff007e14ac294804b0a9601cc2a4845f01ea151c29d82410776140c4208845091e120c41781a301360a0c0418767107204ac08e83a10149033e20c8413008e032c0b282ff007e149c067403f8a0e00fa067c0cf01961064209804702ca0bfc3ff808d0efa1da20c3c13b18bd056609e815882a303d41de84130a0210341e380470196059449d841905fe105c4af836906b620c407dc19500e103360b8815a819703d423a8501008e01dc0398545082610341e380cb12ae0ef407d877d0f7a141c38380cc81f703ec065815101ea0ef423a8927027a011c03b80f5009601cc0668be505c20d6413c859a82a3255c023807701ea01cc627800f052224e447783750efd033630f85f117a62f8c06682ce819703d41de84130a0210341e380cb091a0542065c04b0b3e03ec2098501081a0f1c06580f508ea04b4023807701ea01cc5e9861f17ca2f8c2f8835706ea0a4c18282cf05c20d640258279079d04b62a2818681f7104c280840d078e03d423a8545019e03ec0968187827a1c1c49481798a4e058e3be8960825b03d446380610aae2f94038835905e2257c1af88f081f71064209830101ea11d42a580fb118a) (ReplayFast.packedGroup 6 0x11cc20e445197a22f142b6814304b61144258447d84ba0bcc1aa447988de317c311445b88b6138223bc13b03d616bc331446388d611c4542445d86fe18f222cc41d03d6176c5f2825d058e000222bc5ad0fe9115601182af07160a42227c5ad0285113627284b087ab0f541ee82dc8897179c5f3844785020e66182859286e30064158829086df0e44011829085930dc4207836e858b0b141648398887310e423a846d14e510e653c846f1509109e172825688370ef423a8be4821b0ee42ed810d05b90bf617e804688330b6c60e82e10772043a179c3b905c20b720bfc47105e50546280815082ef018c3164131826205da096c501025902b623580ac80a305fc028402d886e00b209bc2a5026d105e09d855a87e70cf41f943a588760e9208ec431023909de00c8276870b086c1c24213888a084a15cc43d05710d1611a8344840b111440b40a3840a028a05ac3ad0169104e1a780b687cb10dc3d440a987ca02a2206c2e105b5101614e825a81f3080407c43df843a0f7c1d343f38822105419f827504e610cc1b643ed862616021f4c35f17c90f8e25081df036107a61ec832a825f04bc0f48c4287b7107c17a8275067e0b6a1e9c3f30a3d0f3e239855c879712740e543bb8ada12ca1dbc44308550e9621684f508bd035e1078484805700ac06b42e988da0ba21d1c2fb001e1b5c16e822700e609d21d0c37f0e2d0e763138624873315641aa426986e609a21cac2970ca50e1603f824086cf0d941b3804686fb18141ab4379827a00021b1c47300c60d8a1b9c291067e0a4a1b5c2dd067a30721b4c2ab0fbd0d8e1888bca86a317645f1833a868b100426c4343834200fa1a0c1b303e606d216cc2fb05b10cd6204840b05260cd4146433b86ba0d5219cc46b0fb50cce2c385aa8647001c5e0430f8876191a183c1c1035d0c0e21e82a9085e118a180cc090bf90bfe2168c5685e30d7408741398a2a0292099c1390266007c18d809c85d314543fd42e3893a06c2049c34301250b7e0fd81f302d10b56090832f057f04041ed804e85730ac400c828e85470e74204839881ef0bec07b42a1880e10441934199833200fa113c31b05b500b61278283005a1ea41ee822681d303a424b80ce853f10fc231428b8ade00da143c38106a509be1f8832884db05540b481ef845601660f9801c80a710dc0aa4051802e002402881fd03ee07bc0aa405180a6014402c426b864a148c20383d90a42144a134c2bf0521054612f815107b20e9a133c34518560c0a132c19304c7067401f420b8ce61b1c378868f0dda1a9434181310352082c29e8176843f10fc0c0843103fe07e410f815484c310d41364093812602ca12fc6cf0e1a1414385425786b6043a12ac5050a121c120dec2330379092e12582da805b00b41fb82270752011a125c011086e182c16e87a907620fc41ea833f008d058e16d8c1d051e0a4c1f7816284930ef416a4247877a0d52122c48d08f909061f1804e84770f840274185801206140aa40cf804a033a114c00902fe08a211bc3dd008d08a610a815481d70e44075421f800605a2109c025052507be20f816883db0cf419341bd87fa14820c5c6bd0df61324389418781e200e20bcc21b020105de09d813d005607b411d817682cf0d3c24a41658a4e133a0b1c3ab00d5057e293870682a31c0438685090d9d052e34e85050d3d04de17c82a7008d038e11680e3026b0fec094412d880e0ffc20083a70de21bac28186ee823b060421f8464823304e409b80170012046208dc133026a040208cc17f00a5043e07d825c821b0b8412e40fb97d60d5207ac38117fd03ce0b6815b0e6616c2074c341188d033e222828e81970354140858f0bd102fe1fb8046816b134c3b040a3876e13fa040c6810cfe09543424077816a020200ec01d184901ae00e806a805b00740164073803a2302025c01d09e1011e00e841a807f092c00ec03f003a0944025807317e500c6170830505b50076120801d034600fc02382510636007c16d80bf000900760238025007e032c12880730832105c122819f0062001424e84a1003a303c0cd85530012052415f81690522076c26a401d8ba601dc2388547082e104c1238245001e00341b487f10396028c28a801d0f82149c3e381b91235028e03b854512ca238448c8527027607ac03e8729010a0002018c047004a00fc128800500ee05e4018404980be156a018c19f0ba6032c2a284170826091c1228c0f127600c400688f106d612741ae81cb02361f0a018cc0f0062151420c8417048a066c0248553001205245ea87f112ae0afc051844d0f3902fe60784190826087a052c4b306aa2f9c322407792c6152c2a48247048a090403b813d027624cc48e8bcd0efa154c4b3896912ba139c0864077808e258c235804b00e6152c2a4841d00ee176c4ae845f02ca0a544a0825b06ba23da03bc03f00ee0b8416d830512c6024623583a2811b11ac2ae407792c6011c235804b00e6152c2a4807712ba117c0b2880c80ef258c038c46b0f4900fe03b8047049e00fc0388004807f00fc0468bef1212011c07a809101d2181c0238bef011a02440798165014a25740258821116a03d4237891f014f04ec0b3862081232fbc04680bf128203ec04880a7126604f406740a781f602445f7808d017e2504053810f12b9029e07d8091014a))))) (q (q (q (ReplayFast.packedGroup 6 0xd0c0df834101fe06b42f58c37079a1094210849d014207e40fb8155030a07a400882c902ce0a4c0c4802b00d60f1c2088495057600bc112804104162d5c1858b4c80d700ac0c4811b032604f416d83c10b7a01ac1a3802f00822aa420c8b44808308940a885430a0a1adc33c86890d5a0824098402f8d8a1b4433e86710d1a1b2435886a1005e0102015c7150da619ec34986af0e261a2c37c820d005506262078415078e16f416d4075813602540cf823107ea046c09d813d00ea0d0c1a08121084a128425180a1157a2c0c58283830a4e1bfc0b3c2a3072e0eac147407580ea090c0cf82310242078c10a8c3682bf046c0c9803f037e05260e981ac814b08c401d83f50252129c043c11b03b600840da81ad084a147201dc03b014a064c043811b033e06841a181bf03f207d4381814902aa10840d941498d6a1b3409e87d30bd6127405083250e0e1c1412a84a916cd0296043822b014a05240d9808702360162052c19f0075021e05280870076067c0d081b1029304ec09e84a109460284581815f1609029604386bb0d9a08840a481fb014a1aa20a4c03b0236051e10a8342814b04ec09e803b033e242c0db81fd03821a1c5808a8f06be029410681310cee023c08340878076046c0d68043838606fc1a1403b810e064c043811b007606fc021803e825f12840da403b835a1b34115811b010e064c01f81f90e0615040e980db0d3606fc0fb86870d6a00ec1048223025e165c10340db845604a42038105032a036a05cc13b042212a40dd8c42810f010c08d857d010e074401f821b0209021e2be8087020d028625084a308cd021e35d8043023606d40d684250942128c1a28707003a04ec0fe81ff05be1a1c3818021002e13144cc8ac901e22a6203ac2150359010e1188106807704ec09e803b0cee06a4380804300ea08c40ce869b1472021c38f86ea80eb00ec33b81a50d52010c03a811b027604f4025803f032e06b40b08a390142276203ac1fb03ea06b2021c03b0cee06943548043047e05f40d14043807619dc0d286a9028e064c36681a90e02046c09e803f0b3609941188233035e1a6c24a871f0e0e128c20886eb074e021c12a8a58807719bc0b38701034e1aa40218149032a02c401d80048087046c0218161033a012c0d64043827604f402180b1031214c403a82010d6a1a4434380b9151d010e337803b008600122cfcb030a4e2c12027c04f0209071e24e81c70365166e115803e8b330a6c2f7459387ee0c9a11bcc3f04ea0ea411b458f87ea04122c1c2fb04e906f60de84e884c31104130407b80f609022c0c13b0c2104c60d28130825b0fd409642af887a0aba22ac43d08a90dc621e837086df11041b7457f84a22f1a2bec107094f08c40d142f785ee0f0c2534097812e041a17bc4a707820bda2bcc251000915d61278bc68183161c0604571856211921a5c34b092915ae1ae8aa0806300c412c45678ace0a0e2168282830310c40c04283887e0a0a2b3c43f05720dc4158818307ee11941d68396890b10fc0c184848ab318cc2fd453b8a2a294a0f8c31b03e104ce00f813284c714ec1314553860a106229ec37f083211f6182863a84c72ee45d8827d0a7a056a114c6050bba0d6c23e41198452046413140fb877a03ea2a7c5610cb503ee07d86088a970dfc1a9452988d614a20c0c43f03010ede24c83b68a93128421d85a4896f0e041de84b68a8f11c42358aba8a8b11c42358b9489db0d7427641e78616079a1e7c13b079d141e1c1850687f30fe41f54507839e141a29ec16b0f2d08d611a852086e711c41b9453b8916121a283c3bd02ca141c1ab453981e2034a296c47116c514ae2388b248a5311cc2388ba28a030d6c280451f86b62f92284c5db080913ee2d78508827306e409c43e186ba11f2157c2af09f6117a122c46b048903562c580d486e72f4c2dc816480ef0f8403b426986e609a42048326897b018c03089b886a3188c1de8350897303c40db80c287bf12f41ef84b884db0ab424a4181830209b228ec2df0039146e210841f0722138228bc2e508de145a28cc0f101850c7e18f8317008d145e2ed85f30bee0962287c13b0ab9142e1e282dc8a1305bc0a041bd837a0f14289407d88e201f2141c28306e1141e5f3864a894f307425382dc82670c6c09981628a07176c5f385018eca096a27fc3830c7913d617687a487130e2414844f3862628fa278c381083a179c5f384bb06ae0b2c2ae44518bce09fa1b0c36108a101be2ba806e889b15b422644d986ba1362276cbf700020b84302876f05b913ae1af8286811315e4044448183721202274c3c51839137e2d3814289bb0c4c25d44db82de16b40a044d986b62ada26ac5e90c0a111a077c0ef018503d618980f4899b11ac2388b3089970fcc194444f882e113a199c0f103720d7c0b980c306661fd2264cbb90cbd12fe14c827c81f303e402b44bb87020a02180c38106020a1a20cc35d083112de1858bfe84ff0e0413f426f8dae0bec1f9826f05b912ce1ba82128507009415c818302d202d414144b188e607aa17bc2f7008e0c5416d44ad88461fb2255c421045606d2253c31905ed125e23985c2891f0ef409c4489842a072a17ec22b00390bde17b82fc817f30741b580be890b005c0b444838bba096a240c46d0bd911a6118812885070a0c38f846888ff) (q (ReplayFast.packedGroup 6 0x14c60eb81ac86431114190402d819e081419e802c8a4b0c2c3f482208063179c2ed803104f9147e2b6814a8097012c0d6451d83660d0400e4511894631540f781b28a0b00542bc44ff882a0eb4102832889eb008c15486650caa11541fb831506ce011c17c8270864b0fc4193421d843a0c92101c42f06722f8418180030406192432a44f1856a1492276c1db00d5131e01284450642014c115811a898b01cc16e44c385f6092a25dc3630ee512c61b1827c866b0fc419a40d7891a035c09d447d97da1b5c1ac847c85670cf4159827480af0ac400c805689530ef40f4411b8236147211bc11b046d02fe08d80be83df046c0f742f782360bda0c0c11b03010c7e08d831e86cf046c1b343a382360e8a0ccc11b0331099608d82648687046c1a1402d823600b209bc11b026d058e08d81628497046c125401d82360072026c11b009901ce08d80728097046c02540478236011a01fc11b007d129e0318000892f0bd416d412f83be04ba241c1270f2911fe12e81f7978a052a07ec121066e039e07381f701f90ede1268433076d11e621e8c1881d7002c075445d8002135222cc43d0c8d110e1b184ba8857093460b441d8886305a178c3bd05e1106e235813c882711b409e43fb88e60b4a1f4c3bd03750f4e1c1834e879b10cc2d2404988e60c4402443cb8b5e057a1dfc2e5034d0eae06d84da874f018423785ce872b12842b143858ade06821b9cbe302a10d8e5dc813a869f0c1c1ab4345862604c219cc2a90a490cae1aa830780021812168c0010905012616885f1031500ae015804885fb00ac2cc41138056044a174c02b08b90b260158496858b00ac3f142bb8056116212fc02b09d909560158372848700ac20d422f805613fa116c02b09610896015851e844700ac3ec408d80560232110c02b08fd084601584f4841b00ac278420b805611e2104c02b0729081e01583e8840300ac17441ff80560b120fec02b0ab905de015817683f700ac1b141f380562f920f5c02b06710246015809083d300ac5e5411f8056047a056c02b01590796015863c80fb00ac03e417f805605fa0ddc02b0aad06a6015863880e300ac03841a780561c8a0d2c02b0aa10686015854c831700ac2aa41898056301a0afc02b03d505460158bd2829700ac3ed41478056187a09ec02b083904ee0158c12800300ac000413180562efa04cc02b013104b60158762825700ac30840f58882305a075c2511781036e015855a819300ac5fb40b9804603aa052c4a1036102861ee836c81270fdc1cb408f8126016a040c5370b420efa03ac34f016501ae24e81b4808312740d9402f887a10aa015c11b005e128c020802b06820d0a015c041005e00ac1dc84a30a26046c0358075035e08bc01f407580d600bc01583b90946144c08d8233003901ae035823f034501ae020802f0946046c0ce803f03a206d2020c02f094600ac1dc821d0a2100ee314866a805f00ac1dc811b020e02840178075045a0072017c02b077204140508217020e023c09d813d047e07fc1a081f303f607f40e08425084212841a2838505ba02940cf808702d204a40018025002e101c205840900820cac1b6827900d60aec040802f1536266c0788aca805f0fec09d812d005e00ec1898b1a814b2c141de8afa814300ac1dc8105020e023c08d813b027a06b4116821b007e07440e98b05077a2bec60e83ff013604a2047c02b077204f4050823f037e010c0838341014a057c0d68c37093a07dc0fa834500a6036c02c82c9011e1bdc35986750d0a1b2435386f90a7e0824112813080a7004402940a996a22cec17689ea814b00ac1dc80a90209028601583b90236041c0c98075045a00fa03ac02b0772041c08d81ad04620072020c13b149228945238977142e149c078868a8077062c26184c70d8100be37e86ff0a0a1b2a015c03b005600bc0208075012b068c11e823f045606d41e581ac80eb00ec015802f0082046c09d819d00ea00fc0e880b90682315404381ad084a128405081e903fa07fc16f8025019204ac04a8a49159603d458e4095812a1454052412b8276291456380f51631032601d819d023601d401f81d1005606b41a0842505be0094043802f008204ec58b8ac501ea290a052c13b0e2a1afc34487110192029205cc49d060d02962628ac8812b052c34a4075805605e2035c13b16220b245868b0b073a145437b4041823601040ce8043032600fa021c1bf03a206b2020c043023604f402081ad0366064c1158421093a06540f4815f007e0f340fb818502aa02c400882c900b21acc34c86a70d921bdc33a86850412088c29f81308083070c020405980b22d041af8a9c80b30d743bd40438236128c2f581b5037e0bf2017c02b0076067c08d806b0086016403a802f094206d40f9814680b3068408d84a300b206d203ac1a107a601d2021c11b008501d634f819f023604ec09e8215068607cc0fe86c10d16032455e801b03a607f4072406b823606b403581d302f20d0a035c1a10366028424e8421186e17ac0d6819f027604f41e681e3048607940fc81f703d201ac34f87150da61ae435787130d1604ac111853f041a02e42548131034e2c045b3867b04be06540c2841280d730dc2f5802f0083065415f402f827604f42cf402b8076046c09e83f5046202940cf80950136023c03a819302be) (ReplayFast.packedGroup 6 0x386220838880f701ec07043a5885a0e921a3c42f068d143621e871f022d13a621e857089af07340da43fd86ea167a0ddc46f03750c5e18b86c283f707ec51e40d1822a0342080c12102f20b52019c0f1006501e60908179020201e416a41bb83e619440dd422180c20882022c04502cd0f9e2358ba0808b048402243d9836e17aa1e4c01f0ca90536126814c873f0dfc1c08adc86a7017c4fc433180c6017c4fb42638626098a040c5db17ce097412d835306aa0f9c1e4839f06620202065c387039e032a1e2c3d90a190c9e170870e815f10bc1384057800e0ae41b8805707ee02bc193428b849e1fb20c5c28b034101ce00780730801025e223841a80f70f14274825100f6025c00240e1878a13a407083fc80df01bc0c543fd8946135c1fe851289af3154318810681c30f14128807b18aa00140708106898b04f4223cbe70bce0dfc223441f887a04ca207c35d0a790ece2f38be70a96190c3b940bf882a103c17c80bf0765080e13983b9040506be26b81ae87b7142c0f5421188d6084207bc3db083e03dc00782fb098a1b5a1edc41f01ee2fb436b83db0b7516a60a085a90b2a0912301c0190955005600a84aa8bef01840f445f388e60832292c29b0a49137e0db81cd09bd12ce1c08362895300840ed81690097067402544758372168a186c063061a07a2202c063069f07a4259834e857711d4254813d060a2f9c15d821285cf0d7420241a785ce069a2f8c3bd03f50efe23783be8bdf2ee425f451780c6145a2f6c06303f917a6031850e8ae3060c2b84551839a095222dc0230723140c09e436f8866305a159c01f05650c1e183824683bf018c2a840f58942077c1c8836f08b603d2131c263027512d61c881df096a03d22f1c1f70c11098e107826284070d640f9415982e2056208bc303022e080c3a643a9801600641d442cd86ea0c1c3e840c986ba032215dc3750fa107fe03080da821f0d6c064c2bb03fe0324166810e89930dfc26442c986fe0b22264c4c90275178614d84ba805b00b41f245df870610422eec24d0839170e1bf85c2882310440b2457b849a0bfa20ec57b08391146228841a83bb12840ee81b48bb30c84291c1cd00fa0954259c30509650e362cc8040815705ac19081cd01550a460db83e2846f002c22082ab00320a44291838d046d10ae217843b0855175e12685648bab0aa41b740a3814603d22c6c0230565155e176847e87d709442b2433d88de05420aec61b069d034e0ae85b70ae6163406940f9867a155a02ac0f900a90f561ea8b3a87630ff41f5433f867e0ec22e9c43306ca2fb21b6c215033503b6203840906d9039e07380ec8473006c11c45cf803e0a322e6c01905190ece32a82f900060eca2e5c0030ca9061e29381868513003c00282890dad15e600785788b931c7c39082da8b8b067401f450b97a20502208c64b0b1a14e2152c411082a0db41528c3f04e2000c19e86c2875b006428542f9887a0aa421785a0817f125c1d6804707de02fa17ac2f905e901165e180450139170e0f2864309751676126859c8b6b106c18987e88ab314e45fd871689fb15641aa4187839e196c2da84ce81a7061c07882950cc2034a143c0b503f213f4148427586b62b92050cc3f014209d213fc27f0c860a1a1eac3bd16890ec61ea83b1008d14fe29380d68147077c051451b86b60e0c29f450b801615e2211c4711421002621180090db102e614883750a7d028e05c80a30a3501ee2f5850b078a01ec08245c186fe135228ec501027912ae003857888431084255851c8af707742bd45bf83a200fa2dec02b083516ee1ea83b1063a011a2d9c16902d616ca1c2c3cb0a6509de5e881ea80730e1401c40ef86d20dd41af81b90e2e129c2fd816b0b0a03bc13b44a78fea186438b4389854e0e2206bc46b01ad08b6253822c8b67024430b80ac879f018c1e745b180be06222d3c35f03c913ee27d815e8443036c11045a588de057a2d1c1890b0e146222fc72108bd168624a845e8b070094222800b07530da4155852307520a3a291c3f30d8513fe0b9814287b30f6429143b5876a13fa241c1f5007d102e20584828077031c01d424988ea092227ac42f09e90e3e011838e8803003c2c14235880208d2104c38104110ace21e82b2874b09d41a383a5081612521f4c46d05d601841f4459f86e60d5a059c0b300a9166e1ae82e886c70c4c2388363050103d612780f48b3307040e2803e8b2f0a5405645018bb62f9c280455d8aba041a278c4a103dd0ece1d984f0855f0f0c16c418180420602101c43d055210bc22f82af09f20ecc10142b385520aca036c2eb00d904d61188134842f2bdc57e829715f101ee10b807a8afb018404642f585ea011a26fc16f09bd125e18a84968a3f147c31f413986be04e2270c01106710d1e61f83a5068e0d9a1e8c41b06260f4225ac421083e138425a81b0856710bc148828f056610bc1d440938522024c147456387fe157604d8468895311d4254455b803614d22abc3dd008d155614a80348aa311d418684a889630a5c258401d837e00722a6c06301b5022602f809f011206922a1c471027913f61da84fc84db10f4232826d08c10ea61fb8236856f10bc0058371056e100c15c83a907ba0fdc15980468a83093c017453f860e0d4a1c7c38f06320a3229bc24d0ba107be0d981ef0369))) (q (ReplayFast.packedGroup 6 0x39404c80130a5613c420483810c220b1408681e7012d04365928b21093a15440da40e58132004c288852b025e14440b2859101ca04f41b1854d02190596288832f077208940b28b211666079c59a4165893a06d40d981d70b310266009809909e214440b284cd0a220c4c0f7849d0346110c56441a386fe0b141eb8b3482cb020c0f7849d010e08f40d1823f039614c2091c02103b6046c0d640998026026409184f1148d048e2888a4908e20dfc162861514890266278819f0a22004c0918305063a01e404c847115962cdc58283810602073c1ae84b4813314440f7855d093a0ee411280988247067c288801305b6307417083b900f207bc24e825701332b1c5998b3501322c02086c37f1645039659282c9166d032e09e835b021a089204bcb2509922cda009c013012e2c242888b11096e079c55f812f161d025e00985111622025c55f83810196067c1b18a3a81972bdc04c84f1161d02660e784470c96059204bc0130a222c4403c8a3b062613c42cf407984a201e45e140138a22025c2958099070206ac06584a10026039425b8b051492135c1f640138132032c2508381029a004c25b865f133617942c581b5039a14e454d4013819612840d5827b061e004a065c1ab012e02643088123029a06c40e0830b096e300458283b90196045408341c1964a2bec2088a948357077404c8097033e048e13d80c7054618441c085f3035613cc0e08b250772149c083823510a90266278809881cb09ec009826315f502660918097081203945918b37165e0ef40808099148d039629580e482632c9459883a713c90396267837f0b3a04c429381e7152a2bec07285a7164104c62648b248247025c0ee840900420934002800f033e04c41bf8b23166e2cbc1f489e2812f09ec1608097024609bc009842f0a9109be1db819f0c25048e04b8381058209ec26a85610246004c217847d066e2c0c0cd8baf042a0e62091c097066e067c1cd40978582093413d80970246004c21783948247077404bc097024609ec137810106db08f40cd4097812e2b24043c19d010d025e1b68097158a111c209409786fe135404b80008c2b12740f7436d84f62b2c0ed826f06da06b2309c613060a0c4c16d8a49148a0b841008a428c2713342214263887610bc1318a3e816f02dc11c423d847a068a137c00f04dd022e02f808a89e70c2c2794611966e12dc591439b87022cdc1b18a46866f111c266813c8203156c080413182620cdc29e8a3e82630d14098830b147d07061cd81c08b23070452344cf86fe07042648591164909be1268bc304dd10265648acb03ce2b0a0e0c1c1147d0cde0bb805f13b9048e5648acb088e150a04bc0210af2025c13d8b2f13c22cc41bf84470246017c293864b0812290c26781cd066d025e0108579012e278c02f819f148d048e1c9830518020ee416e82f50246041a1c9c2db183a0f0c17a4387870e0f5a171c59905c506c60d8899a866f006c0908393066d167e2cf83d7161d167e1bf8b0e88230e1c20841c183ce2922045c09f011606920d8c99503ce26620b2c37f02c9039607281cd099e19342b08bae81cb006c090849d03620cdc07281c10f09164618983d689630c4c3c540138676004a1ccc1cd03590cee28884cc85e705445f1835d0676085e179847e80e704f45f383810732110a009c01300e62c4c58f821716120a5c25d84f11645085e58f824d042e26540058bc10b3a28fc56183130885085e0b8805c80e7004c0398b150a222cb42788b2b03de0dfc24e83d716520c1459382db01af0b84100407380e6144458e84f11636149c06b8b1680e7144403984f103de12741ce821716222c3c2588b0c80e7144403980eb09e201740b8899b133214fc4cb44b186fe167a039c421034608f4118819b020e01cc36b445189ae164210bc29703ed082614c861080272bec57c8afd04a2004c00282090016264414d84f109762c0a104c21715ee07dc1ae8a8e8027094457e820915ee004c51c831315fe110c2da8abd053616744c8401395fa004c00d8991157a2bfc14d84508413000c10484b1157a0c4c5e18a388c2300c409e460d86e6091a2c1c0c91551140e031815d82ba07a2274c35d0721134e0308089104a07a202bc12700ad0da61ae85028093018c024405580160aac00c83650ed60152059c00b055600640598368895b12b42c143af81922a6a059c093082a02ca15cc35d0485049e1b8848509a613a204ec23905260274093816681670ebc059408f86ba2aa202bc37105620ae42b384850306037c02b808e8c17036c2d686208c13277c0b8896c81ab03540c44411839e1042303c255135914ae239852a8bc701c44f6452d88d614b21fcc53f167d0ec61fc83b1052513a614184e88b7707341c44317803e0c5a048cb7f01222e022d9c05f025909a602f81fc8427009422282690425167e273817e826f08141098319026d0c5602f8a0a855b0c5415680ce86c30d84550457184aa2dea2a5c1630a1f0c1403e408d811a2d8a12dc4710a1d063e0c7815483ef07dc12d453d80c226da284c509027912d612a8a9a885b095457942bf820e064c15f43ef88de178a1dac4c7005a05ac2cb4389804a16ca1b0c1b906c1045e21e8116866b10241da411987de0cd2004c009023103de00780f681eb10f407a40a3896a028a144c24f0511) (q (ReplayFast.packedGroup 6 0xe0c02f888113fa14544ff41a396e6060c50185bd172905062f88ae080db012c288806d02822dcc0b2c5f116d5050629b804b0a2201b40d4847102be16bc2f88b890c42269a036c04b0a2201b45b68b7308e2052c5e88621134a00ec13489f4826b060c1348a0080db09442e8818300d901d60b983da80db01b423881fd02be017c2d789fb0c4225c2036c9a91406059c5c9404b83ba144408d806d012a012c012844500ea04d423981a2826b03d456c407581ea2b7a025c16500ea037c1c185710bb207340254095804a199415486e9026a0fdc0f6809509da0e5a036c0470236144403681650282098c2f8844516ee2dd412b8ad884c711145bf8b8104ae2b7a0b2cb790be22e1a0a0c529088a0e0c09e854d16ee2dd42dd857080db046c012851100da0504096c12d045a2e920a0c06300be14d4504406d8236144429480f502ca057c2d78577004a093c5ed8445016601b42ec816b028101b64eb898f15e601b45784165827a009422283830a9a07f402f85351416281450385bb04a9024e1568025088a10bc33282a90bba059404983350b41095e0ed83888433011c127843f05fe02f62518c55017a075413582190bd508fe2588a08846b11ac211421187020dfc577420f87021172102c1e714fd080e09e85e70961021609e85e70ae602120fdcb870306284a0f4ca0d03062df20b8c46b02e1075e23881cf88d62eaa0e5c471136902160b9829b006f00dc042827c83830c4c25f41bb88d601ca0d5c29b02e602b20d4cb9100c600042d28b948317036c2a6835283070bec36b82dd07e2075a093c46d014d037e03182ba80eb08b45bd405b824e0dc41418183090a0ac42b380df00b60a7c00a807482e311c44d9416780be182a09ac025088a10bc3748665054a164a08cc135020e04640b38397082a0c920adc54d1719056613b84fe82af11bc2f4413788e60f9a08fc27515ad045657689d304222baa01cc0f102e600e2080c3cb09fd03561bf838113a9034e56c81e715b903365c683bd173102661dc8222812b10cc1b282708117105427c82b50b41004e288801281130e0c06a882507a5011e127841c8027011c0ab8095011204c4009801f00fa14ac04581370132127402081c506820d0a05ac4a1186e06d40ec859881330e74121408b952a13a45844089808e055c009808b035614ac044813108420ea405a83bd019a026400180d300c625dc5128507148e12840da81cd02b204342eb8a4081a707a418881bb148503361de8023013314d404c815c8113004c023808b084204c41d48157035614ac05a8995152a02240118ac3023e2c8c25084508113004c0ab81ab084204c41d48995147e14d44ee802b011216dc33280cd163d02d6524899b164a153418885b70c6e121c066815b09162cb40b58302811704c400f8535029a01f42958101011602d41de81710a0e057403089c912da278c25081b5039a045430480d282e3273c0b1c06102b904c621281ee816b007c080807d029a265454a8ac3023e2c8c22084a1186e0c5c0da8341039a034c0b88b1f07920be409780b4823f073c2ef408b803e14d4080807d029a2a6c4f2899b164a01841bc80db0bea16dc565808b166e12840da81cd02621d6418286651659022e0e781a880fb07bc2128132808f004c023808b160a2a3c57b818b15f613c403e8b028117067c0ee80f5011611c408d811f152a2c2459181871585046e07a8025088a06740b1811b0ac606b40bc85be81172a6c5888b3715960d74266822e808f004c0238b05151e11c40458a39035617c457d41ab8842038611e83a30335022e582823515f60ef410386151601011e0098025033e14d40458471008e0ef407040f583b602ae0258320808f004c01281dd033e022c0238471049e174429a8a3f132a2c8c4ee852700be027c2d880890b7202aa023c0470025022e12785d1004a14d4524899b13ca022c239831109a501f62a9807c814703d4051418786ba08ba009c511002500ee00b84aa8027004c58e81ab00760ef4009847103822c1c0c381fa8383089430a8b18830f13c40098af9163604042838ac0807700ec0d580948077004c58981ab15f22c7403c84f115822c6c01d81868357004c58e847115260704583835d0356183458941ab80262a4c0e08b0703562c720e0c013163a070458983bd033e07ea0e0c24d00262c742e88013033e28f44c981c10786004c0cf81ca8363008c0b241ab88e20bca0c5caf7036203ec57f4137875e2c4208fc3bd08e6101451d8a1706ba03ec5214115879206ac1ba80610fa227845f1833c81c302641a740cf8af2003c17d86d705ba0a141014089860a0a840448115020e0fc41e340ab834a083c01280cf0cca0a5458f80ab0315011e0128445092e058c18c81370ac6041c1dc83c1008e0a9c070820506ea0d5c2a58be3023e2cba09bc445004a058c18c8497026e0b741e08047054e0e2c1024137826e0e2c17a408b804a11145248b25133615e40b189e5060a022a11ac01f063603641c983b9054e0ff414641cb83ae072c4ed41d7801e132c36b41cb802616cc51e41c185ba0b8417d812b13b506c6547835d15ed06ae16683c883470ef428141658cca13d42ea850c825f07141a14097847e025a086c1b306821222072c47102a100c614c80310a850266031853c812f074c17140138a22) (ReplayFast.packedGroup 6 0x4c0108017007600c428882c9008e077402d4031802e00c40258087145900ee00b803b00ae0084018851100d629bc15c8a1a80770084018801700ae144403584390076021c15c8a1480770094222851d007501ae5328a2d088a00940ed8169036a05ac24e8a750a02115c50e405783ba144402580170042015c545805b94420d7407d8a8280af00c400b85110872012c00b8021030e088c1de8a228097005c010803103ba29dc2888439030e287200bc22d03ba005c02580310a22015c0438aee80af12cc5d2404b8062005c28885290405005e02b804b004200c40ee8017171e17c42888b9a802f077400b824f088a14445dd80b300c6037c23981a71425012e02b8031009614440ee8b8f0be22e6a025c04b088a00940ee80ab03aa10841c682870129012e0ee80310a22012c0ee812d00c62e745d281271741015e098805b006201ac02b848503b6022428880a680d7016c010803100d601b42888087014d01b603680210a22005c0438063077e0242036c021049e2eec0188087022901ae1c1806b0a2201b2035c3cf049e2eec28883830a5207f40f2805f06ba273202dc13100d6016c01880850a2212a4053c14115d102160438219006202140ab80918be22bca042c0ab0432076c2918af080b701ac01880850a2206a402d85f11716049c5c44085804200c4129802504260dd428880850642064416f81ac810b14a401281cd03b610b409e85170c0e029c575406b806200841c1851100d61114036c091010901ae0368511004200c405d80bd011201aa05ec529017a018c09a8b90817b146c06683d2811307340ea81d10112018c02f803f032e27e205dc4c10156093c17f8025050e108404ac16104d9024623881a880db1444018852900420e0c1298085004a01b2042c13d058a18540ad406d818e130408c8212808f0774545403b946e13b454440318a22021401881dd017a021c03680ba8063077401080850a22034c02f8091008e0dfc0438af501aa00c401d8094808f0c4c02340d3810a1444048834506fe096c0438af48177067404983b907860d5c09485fb02f22f4401f814503a202be0db81ac8127041c2b18c1c81230c4c1c0804784f6011c5ff408583ba00842888085023602440438ae681231854288811b00420214010808704a62ba408f847101760b8428782da810b021408d81ef093a2e5c11485af0a662ad2042c11b0a8a088c023c3b9183a0dac19483ff020d00860428021008e02440498a5d08e60c2c0f38a630c1e110c514409183ba011c01080850a22024404380d315bd02461c0817706c62dea042c021008e0214048409383ba2982048c51114c611c40398087145102160ee8093012212140e881d5007e065c04240918042144402380af0042144404880468127011c0108511012602be5588aaf06260dfc1eb4093808e00842888093087e094409182ff073e13542d78533170a2e0c56d8313070d024e0488ab1155e261c55684710bc10246048808703de0e7c24e84d50b5e01cc2998ada81230c4c2388090810b021c0cd821502f2086c0d6858f0c6101b61bf8a34804314dc0ee8047010a10fc0368093015e00845458a77096e12a451a4021887e01b401040b3974a16cc50440218a5217b4294824d17420f440fe821100be00845ed8a08815f011c0428093016610fc036843905d20d641bf813d17ce0d5c2f3842f050212ec0fe82cb052a29e4057817f09ca117a059c047010a024c21f806d085e02cc00785290b8502ce036852906fe05dc09e81fd0bce017c11f4093887e01b413d81230306024c0598a35017b118c03940b383ae01cc0fe805f13a902560e580731319024e059827b03060252042c0470126144405e8085130229f42928a76810b012c09b813d03fa15340428b9c817b011c05e843901ba17844c181e712f903761028a70817b0dfc05e800f0a5210842e140bd82ee0d1402f8973140a14a40424093808e09ec2888183012602f44c08a7d03562a0a05ec27b017a037423881fd00be02140f440dd92ea16f44d840bd936a07ec5d48167151502ce23184c4812b1704223800100be08d409e40938b821314000807f88c6017c11a405b92f6269c2f889a880af016c02b404b935617c44da40478096011c52d81dd0a220674233807f010e28aa03fca6d14de149c12680c707060a8c03f8a67087e0bfc5358a69043a1454440407f870605fc273861514d5011e025807f008e14445318a6108e20094222854b14ba0ef411180f5145101fe2ee807f0126025203fc04b0a2201fc2ee80f50166177422280bd146e28bc51a8a310bb205841c440bd8bba118c05e8a7d014e260205ec4630bba03a4012844507620e0c0a581510c562f8c1ab83b9023602f43e88a7314e2041c24683890a4e038c43d40bd94f229fc54282c7048902ce22284ad016501fe23181fc80db037405e404b81ca01b4025851103ba06a40b2843f085e01fc254814080ff11c42f88b8f0a8608bc111818b06b20ee4007827900fe041209ac5f107062e342d38ab281cb13c403681230a22012c21f825105fe068c09a8b7116de039456b8be304ad048e0ce843f0245095e1c18717155504d621f825105fe14dc043821d03060674233813515ce2b944e8898b15c6149c04f851501621cd209ac471033a119c06382a3043a060c09a81fd0a4e)))) (q (q (ReplayFast.packedGroup 6 0x18ac23d404d80aa295c05f804b02762ee4219815117c6293413f8a27143214140258a4d00aa295c03d80b302762ee452889790ef20c24320837b06ee0a6c0a5862b0abe04f425288d111a607f4529810b091a02b4009845302ea091402684ef137219641778568816701541f58a5680ab012c059843300aa170c52640b3809601ec52c814b0ada130400b8095143229441af84e70a7612ba010c021149501d650c804b02a22f8c27580bc80ab12742198a530a82294402a80110016004c03a8978814f012c0a54055819e293c21980b300aa25e40e380a70025033e06781c70025033e0258a510866033c52c80dd12f208dc3738a5706b208bc05e40dd87b20562067ca5104860d643738c3f022a25e2053c0a700ea2942053c04b0b1a0ce40538a2706b208bc52b40bd8b3a289a05bc615002d02864bc8a4f049a02842178a19012a0d7c21d8a5301a6123c6138a5881432934527852514a102560258a1906be295c04a82e91499025621784a5023502461af83830f0615642fd81cd0b0a12e40d6407f894a01fa045c3d914b101fe25080b70219010e025813c804328641ae8020805b012c1b940218096008200bc043005a005c52a807f138a01841bc85a5150101fe02585111512022c03f8a7b085e00b4007809114d60aa43ab8339087a028417083590f4e0c1406e40918096022c007807f14f610bc08684a1027a0ecc543402d805a29d203fc04b0086005c52a84fb0025010e029804314a900b60168a33011601fc008805314aa060453d808b04960b840388a8080ff012c0168a330116011c0098a5508ee16744bf402d8096022c0168047047a01fc53580cf033500b6025802d14d602f4045402d80a6295404584c7005a0aa40b58295150202b453d408b8096297c09e85db17ce022c2888a8914be0ae450f408b94ea0f8450f407f809604f41c0820d089629d2036c04b03f900b6016804680971444025806b8086011a025c52d00d603cc025406b80a60cea02ec5330c320e82025c04b00ba0654023404b8096017602e806c8097011c03580098012067c025405d80a60172036c5110a59017623880470a2214b402e81190a2201fc036808b0a22005404a84f10126073c1dc854f07060df202ec06d02321444045805d0122097c2a3408b8a22022a02ec46b0016144402e8b950a0a083c04a411983de01b42128133094211ac2388511039e26cc5ca80eb1576103c5c0406d8a2214a2035c51102e1010e021826480bb049402e811f018a01b4035806309f62e7a035c06b001e047c0628a2314fe171c0988421075204a424e8119008101ae02e8125024e01ac53c412780c60c52092c06d03f90176036812700ba185408f80c500fa049427d8a0e824b09a41c28a8880bb0314036811f0c06049402e412994fe2a244c18333146d049e08f80c500da13ec55c406d823e04c409380c50a5204cc03684db07562f9c03f800f05f60b743b88272824f04c408f852902660314153806d07560bdc03f412582de05b44d7411f823e048e21e824f05fd047e278842f023710f41528117892a045a08cc4df036904560b98596817f1104127836e8063110408a84970552116421782f9017e00c208ac4990799042e0b981ab006e294a083c00b01ff167402d8ace81fb2d9c2b28b5c81b3107c18d822701b2099c1dc87fd0b9d03e602f841681ef279c02f8a4a81eb003c17d875681cb06e405d40c580a6004a059cbed0802125c27182af06cd013600680e5039206dc128843517da10042e98359057a0fcc1a682d902160ee407f81990212001406280270b0a078402685fb0ff9015624b84030dce0aac07580b300a903b61ba845501f900f600884e1055216343ab8365007a0d1c1cb80f908f1039624c843501ca063a074c299077a091c27e832b0bfa0b0c2f740e589ee0f7a043c431010e045a055c46b015500de14d85e70ae600da066c2e1049501de21b80f700ed021e008808580ae0aa405040538a22014a00ec4a3032602141198195049a10dc00880cd17e614842518193010a021c00e81ae80a7071c02940e38842039201fc23108d200fc00e8148809f101c1fa804e80a710840ca80e300a6037e0c982bf046200fc00e81ad03a618c41e1809280a7038c0c98053032a0afc098807901be01f41a18125003a158c2db8bb10b9206b416d85db090607e417084610276097412c8545052e1362071c1950a52038a072c195057e064c118801d030a00fa029c421032a064c15f8231007e00740d681f500a605540728bb1012204ea072c781029e06b2071c15f0ac2037e15f8231175e00741cc40778752003421b8bed092e0a2407b82fb080230ec0f8807681bb0ef412385ff059d035621e843700220acc15484e10eae028407681ed0f4d02f6008843700b502de2508c37017a06fc05b803e81a706dc61b40cd81da00f413c40c78476090413c40bd838606ca05dc51508da0eec0a540b783b206d2059c38f06cd02ae1ae8556814f0aa41d2409d816e0d2411c409588d611c4579409188d611c45c0408b88d626ca044c06300c22702043c49f0a5e02161e2851280db11ac5d3406b80c2271a02dc13b02a22f8c5dc827e80af10ec0454051803e0272025c051002d011e0cf801680770ef4000815d0c0a17d4001832705a500c605084d10b95008610b81f2802f) (q (ReplayFast.packedGroup 6 0x201cc05b007610cc19c8c3f16ba0a5401c4001800218140d2858901e21e0c06085a306aa2da408481b70772029408181cd01a1016e1af8474801f005c007800b002227cc4d18b050056059c5ae4057801e15d42ad8b4d009f2b54022c05713e6003c027803b0702011202bcb630afa0194001404f8866016a024c02b16b900fe2ba8017049e00140bd81c70046268c01d8ad5007e000c0318aa9031202441af858716d2034c28c403f96c601dc2de89f28063017c046402b8056000c01f822113e500ae0158b4d092e00c430a811680570934224802b01fa00f45b4402b80922da401f89f3085e010c0328ad50b3a00ac225801706ea048400d805701cd01261bf8045815a2aa201fc1951552003c01f8b4d0aea0adc2c6833901ea005c4d18ad506b2000c03180c102220caa01fcb05155204c4126842b05fe2da402e803a805f094c09f802d80fe00fc009801f049e0cb42fc8045005a00bc001402d805a0362017c57502a6093c196804906ba093c10589a1014600bc5ac4045803e093c2fc832d084a04cc001810f0076098424d804506ba01260248aa2808b0fbc4f78b6300c201141828248807f004c0c98195057e013c01f407f801a01fc0ca8af7019b02dc2d786150e9101fe03f8133019901fe21e8b3d08822d0c21281bd07f22d12006c131000603542888b4507aa17c400b8575003e003404c807f0025035600189e70a222d141f48b3e819b03dc03640b5845a005a04bc0cd0bc627ba03fcb3f0a222d1416083d5153a04e401d849d036a073402081b700c6018400b89e7009a267405a8b4302b20b2403f8255167a2ce4566865d01d901461ae8b44808b007c127805108160a3c149834d008901660a6898480a7025c5468059154e014c03f405984a6144405a8aa900b203ea04bc053084e00ec04b849d0226018c00b812f0365014e1de85111551012617280530092005a029c24f00a6007c2fc82211395033e10f8460803b2ee400e40cb8442000a060c0f10182062205fc0bf0075030e29a89ca8097012c2cd40bf8096032a05ec04b061902ce02585e08157012c10440a98096061a051c04b0a11028602585028133012c0ae4093809617da042c04b044901fe025822280f7012c103407383be005a01dc04b0a222d9c03d8b4b02621084039800300fe005c031803b00e6000c03f801700c614445b38059060d01fe025807b169614445b3807300060ef4098801f00fe058c4f8407f80f62d2c1278bc70a222d9c0398003001e2d045af8351154901ee2888b6700e6000c0f384f116c901ce03f8b0100f601ca03fc07f0a222d9a03fc07f16962d7c55284f116ca07ac2a18bc517ce0f845a08497022e14fc5ad407f80962d7c0a581bb17a22b440a281b707c613145b2407b832a01d603c80de80e7012c2788b6515a202640494065809601ca01ec04b0989000e025800315f600f45a7813d032a01d406d4003800601945a3400380f62cec5508003169e01fc0dc8b53017e267c0b9850b014d01fe0258003169e01ec59d807f16a602fc080899e80ff012c0018b4f00f62cec550835f017a147c4cf8b5506660212001c07b16762a84217843d0552000c32a837500fe15ec5a9835f094e1c5c0b585fb089a119203fcaa1049a06e417f8b52800701ec59d82b7027e028c5aa899f15420934001802306722b3c1ac80f10f0617ec2c280cf018612740dc8b5280f701ec01e8afb0ad601fc0558b53154206e405080a9133e14642c385ab028902a6054807e815701ec091807e80f701ec30a804b169e2d4c1b0814a8143012c21e80b3159d01ee0508afa807b06544f5803d16762d440558aa0807b06544f58065007a2d1a032c07b1541016e025805a807b019401e80d4819f00142888023036a2d5c56781cd0bbd02fe12680cf017e1fb45a340cf8096002c21980cf01fe2d1a067c04b13d610cc15584030dce0f741ac836503ca0dd42e6831f012902fe219804b020d02f6025835f03720adc0778b4f0882147c5aa40bb86ba0b4205bc04b02bd02a62b5804b0032093c129847f0fce02a2059c35d08b5028e0518acf0882267c57d84a10c8e02fc5a78b5306662a82056c02d0e2d02860ca8b4f00ea01b203dc61516a60d7c025807a812b005c045c05f00d902160518ace80ff012c5a3856b00f70ba42788b54809b0134191407580ea038c4cf4075809627ac02f801700ea2cec126801117862d445678147027a16542b98aa101e2091417080670aaa0f9203ac04b053a15ac0fb4007800e0134002405580961242026c42903dd00860258390803b012c09d4017802e292c0108a4f14a6082c50c4017802e129405b4017802e286402a8075149a0074220823701de10dc009401d8096008400b8a1906be01345288a4f14ae147c12181b914b20074009405580960d7c0268a510042293c02a8a570a3e090c045405586be01340108a4f014225e452880a3144e0ccc0098c37036e168c0ca84bc809b01fc04a40218042294c0268a190022004c03d8a59090202da026c04b010a2934026801700aa295c03d8a59015a016c5138a5301660a4405d40b380f629641ac80d704f102b603d8a59009a005c21b8a530026120450c4085809a005c03d8a591432294c1af8085086e03940094085809601ec52c804d002e294c28a805514ae021452880a7091a) (ReplayFast.packedGroup 5 0x42403740198076001c0018b49032a2be42888001077a04e454f401586be2a7a003c06b000d003e0be843f019d001e00381ef093a02fa003c00f002603340078007084201f40704007800e2a7c0078013016e16bc30a85330075001e003801500ca00f4278807915a500561b6800f832a005400780191672019403a8acc803306540078019153e1064014809b057d00660ca80ab00ca038c03a8988802b144400081c70076092c170800f0402010c5a48aa317ce0e842788b60801f071c09f802d002215d400b824b0e420654043808b012d001e36b82fb05ba0fc4003833f08421002003c42117d900060078001160a0044003803f1699001e0008b05001e001c0018011049a08b4022801717862b52000c00f000e000c1168017029a003c003800300022d34116801700ae27cc0228ad5134607fc2d68049016613fc1488b68800300044f980070195000600780570001003e5548b45000e03240014007800e27cc0078b4500422d8a007c00f000e27cc00a82e10032268c00e8b050b02005c0228ad5013a0b5c197401d8032268c00a82e1001e001c4f982510022001409580170036013a00cc00713e603ac04a4015800e27cc007804515aa16744d1802b05b62d74182801905f9003e5a68015168a023c0074015802a0eb44d14015800e27cc00a8031002d00562bf831b003e00443328b63160a2d740b9840d0b51001e00a8b4d000e00745a24015803a00545a2401d803a015c00b8001169a011456a8aa90b3a009c4d1401d803a2d142618b04803b001c5a68015803a00544d1401d800e02ac5a64015803a013400b801509ba2b52010c2ed04a6008412e8051155100862ed80428033018402f800300f2005a007c2c1126224bc0408042800f003c5ae8007004610f40478020801f023c14580a31345001e003800f005e004a007c0191346007c00b80271551001e3008b05000e268c21e858300062aa40078133002d00a60ca80de804f009c1168002804f009c5a6803316ba00ac5a2804b005100ce007817301662da41f181b7089e050c01b85ac804f003c011802716ba029c0218bc501f20b9c4f985351689009e0d8843d08aa2d14028802700be0bdc4f94027804602ec14a80b8801f020c56a800f13e6009c0008b45015200a62788b68804f003c4f9808300522d34013857901562d12007cad501e2017c04f81a10ade00cc01a817316ba003c5a6829900562d12007cad5013e017c0d0856f006605cc5ae8251087a016c17f803a800304fc00780170b8e14d456a8aa90032268c0008003092e03d41448b63188e2d740c684f1091a05cc5b483830f3d0006031803906b2))) (q (q (ReplayFast.packedGroup 3 0x4e1ad80e8801b001c001800100760014039800700060ef4042807b00b22a72005c007000617cc002c015000e000c002801f0169001600c8013000e000c00a8005001a1444000800b05ca0ae4551400b800e000c17880531545001600e8015049e00140058535000e000c2888001077a04c44b780a1002e27bc4e580070006144400083bd027200ec24e8041038a06d41a081b705aa08ac0ac81e30bae27b200ec015000e000c2888001077a04c40308098803300540038003027e00b400885750169005630a8007000600644f4801505d62d2200ac03b002a001c001801913d2018400e810507720d542ff83fa803b) (ReplayFast.packedGroup 2 0x7040c58025088a0da44e6400b87ca0ed414a85b513f1001653889bf14e6123403882ed00d2019c52e8719002210dc063400380c2018c04489c312d6149403889bd05ca0ed44dd40018c2a144401d8005000e000c00083bd00160034009807b017a005c00a8093151a006c0618a9c802b001c001830b0009)) (q (ReplayFast.packedGroup 1 0x11c000800303261714218800f043e0d2c08e40038002067c00081950012124c0c980070162000c002805f140e28144b9807108360b842f3800b0662) (ReplayFast.packedGroup 0 0x140018000800b03140004003814e01545e881cd015e0512000c06d0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23082 : (runProg 6 (evenMask 217) (s23082,get4 s23082 0) p23082).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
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
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 44] [16] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 44] [16] 0 0 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4145 := (m.poolC true [13, 28] [16] 0 0 (by decide))
  have Z4157 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4225 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 44] [16] 0 0 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4269 := (m.poolC true [19, 28] [16] 0 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4281 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4285 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4293 := (m.poolC true [19, 44] [16] 0 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4305 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4425 := (m.poolC true [25, 28] [16] 0 0 (by decide))
  have Z4441 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 44] [16] 0 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 35] [16] 0 0 (by decide))
  have Z4521 := (m.poolC true [28, 38] [16] 0 0 (by decide))
  have Z4525 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4529 := (m.poolC true [28, 42] [16] 0 0 (by decide))
  have Z4533 := (m.poolC true [28, 44] [16] 0 0 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4581 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4629 := (m.poolC true [38, 44] [16] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4665 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4697 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4705 := (m.poolC true [44, 62] [16] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6117 := (m.poolC false [6, 18] [15] 0 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 60] [15] 0 0 (by decide))
  have Z6447 := (m.poolC false [18, 60] [63] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h41 h50 h51 h55 h57 h69 h74 h77 h85 h89 h105 h117 h118 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u41 := posOk (f:=f) (i:=41) ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mpr h41)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u89 (R u77 (R u65 Z449 65) 77) 89)
  have u13 := (R u77 Z618 77)
  have u21 := (R u85 Z1042 85)
  have u25 := (R u89 Z1254 89)
  have u93 := (R u89 (R u85 (R u77 Z1509 77) 85) 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u86 := (R (R (R u85 (R (R Z1093 u69 69) u81 81) 85) u93 93) u117 117)
  have u87 := (R (R (R u85 (R (R Z1094 u69 69) u81 81) 85) u93 93) u117 117)
  have u22 := (R u86 Z1095 86)
  have u23 := (R u87 Z1148 87)
  have u88 := (R u96 (R u87 (R u86 Z1229 86) 87) 96)
  have u33 := (R u49 (R u41 (R u1 Z1679 1) 41) 49)
  have good : Claims4 f s23082 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33),(R Z5748 u93 93),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33)⟩,⟨(R u96 Z1456 96),Z7007,(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u112 Z2437 112),Z3703⟩,⟨⟨(R Z295 u69 69),Z5862,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z7164 u118 118),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,(R u55 Z2789 55),Z4085⟩,⟨⟨(R (R u77 (R (R Z665 u69 69) u73 73) 77) u93 93),Z6272,(R (R u77 (R (R Z665 u69 69) u73 73) 77) u93 93),(R (R u77 (R (R Z665 u69 69) u73 73) 77) u93 93)⟩,⟨(R Z1974 u118 118),Z7498,(R Z1974 u118 118),(R Z1974 u118 118)⟩,Z3105,Z4693⟩,⟨⟨Z1019,Z6746,Z1019,Z1019⟩,⟨(R u41 Z2204 41),(R Z7762 u118 118),(R u41 Z2204 41),(R u41 Z2204 41)⟩,Z3397,(R Z5369 u93 93)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5785,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u32 Z1573 32),(R Z7051 u74 74),(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R u113 Z2508 113),Z3771⟩,⟨⟨Z356,(R Z5964 u74 74),Z356,Z356⟩,⟨Z1843,(R Z7219 u74 74),Z1843,Z1843⟩,(R u113 (R u89 Z2934 89) 113),(R Z4269 u93 93)⟩,⟨⟨(R u77 Z761 77),Z6412,(R u77 Z761 77),(R u77 Z761 77)⟩,⟨(R Z2024 u119 119),Z7543,(R Z2024 u119 119),(R Z2024 u119 119)⟩,Z3207,Z4848⟩,⟨⟨(R u87 (R u85 Z1188 85) 87),(R Z6813 u118 118),(R u87 (R u85 Z1188 85) 87),(R u87 (R u85 Z1188 85) 87)⟩,⟨(R u48 Z2248 48),(R Z7810 u118 118),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3462,Z5406⟩⟩,⟨⟨⟨Z177,Z5812,Z177,Z177⟩,⟨(R u96 Z1647 96),Z7089,(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R u113 Z2615 113),Z3832⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z6064,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨Z1871,Z7311,Z1871,Z1871⟩,Z2999,Z4509⟩,⟨⟨(R (R (R Z906 u2 2) u22 22) u50 50),Z6568,(R (R (R Z906 u2 2) u22 22) u50 50),(R (R (R Z906 u2 2) u22 22) u50 50)⟩,⟨(R u112 Z2064 112),Z7594,(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R u48 (R u32 Z3283 32) 48),Z5022⟩,⟨⟨(R u89 Z1337 89),Z6895,(R u89 Z1337 89),(R u89 Z1337 89)⟩,(R u77 Z2330 77),Z3515,Z5636⟩⟩,⟨⟨⟨(R u1 Z201 1),Z5835,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1750,Z7135,Z1750,Z1750⟩,Z2676,Z3874⟩,⟨⟨Z555,Z6160,Z555,Z555⟩,⟨Z1924,Z7362,Z1924,Z1924⟩,Z3049,Z4609⟩,⟨⟨(R u87 Z967 87),(R Z6684 u118 118),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z2156,(R Z7625 u118 118),Z2156,Z2156⟩,Z3328,Z5252⟩,⟨⟨Z1405,(R Z6954 u118 118),Z1405,Z1405⟩,(R u112 Z2387 112),Z3644,Z5697⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z5760,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u32 Z1520 32),Z7014,(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R u112 Z2473 112),Z3710⟩,⟨⟨(R Z322 u3 3),Z5868,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨Z1809,Z7171,Z1809,Z1809⟩,(R u55 (R (R Z2813 u23 23) u51 51) 55),Z4113⟩,⟨⟨Z671,Z6292,Z671,Z671⟩,⟨(R u55 Z1983 55),Z7523,(R u55 Z1983 55),(R u55 Z1983 55)⟩,Z3121,Z4709⟩,⟨⟨(R Z1036 u88 88),Z6766,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z2223,Z7770,Z2223,Z2223⟩,Z3424,Z5377⟩⟩,⟨⟨⟨Z141,Z5789,Z141,Z141⟩,⟨(R u32 Z1582 32),Z7058,(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R u113 Z2518 113),Z3794⟩,⟨⟨Z378,Z5996,Z378,Z378⟩,⟨Z1847,(R Z7226 u74 74),Z1847,Z1847⟩,Z2959,Z4293⟩,⟨⟨Z775,(R Z6432 u118 118),Z775,Z775⟩,⟨(R Z2028 u119 119),Z7554,(R Z2028 u119 119),(R Z2028 u119 119)⟩,(R u55 Z3225 55),Z4888⟩,⟨⟨(R u32 Z1221 32),Z6855,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2269 112),Z7842,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3491,Z5411⟩⟩,⟨⟨⟨Z182,Z5816,Z182,Z182⟩,⟨(R u96 Z1657 96),Z7094,(R u96 Z1657 96),(R u96 Z1657 96)⟩,Z2628,Z3855⟩,⟨⟨Z518,Z6092,Z518,Z518⟩,⟨Z1881,Z7318,Z1881,Z1881⟩,Z3018,(R Z4525 u93 93)⟩,⟨⟨(R u86 Z921 86),Z6596,(R u86 Z921 86),(R u86 Z921 86)⟩,⟨(R u112 Z2071 112),(R Z7600 u118 118),(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R u112 (R u96 Z3309 96) 112),Z5053⟩,⟨⟨Z1348,(R Z6903 u74 74),Z1348,Z1348⟩,(R u48 Z2350 48),Z3613,Z5652⟩⟩,⟨⟨⟨Z256,Z5847,Z256,Z256⟩,⟨Z1754,(R Z7140 u118 118),Z1754,Z1754⟩,Z2680,Z3880⟩,⟨⟨(R Z561 u73 73),(R Z6196 u74 74),(R Z561 u73 73),(R Z561 u73 73)⟩,⟨Z1932,Z7369,Z1932,Z1932⟩,Z3055,Z4628⟩,⟨⟨(R Z986 u81 81),Z6712,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R Z2183 u105 105),Z7632,(R Z2183 u105 105),(R Z2183 u105 105)⟩,Z3337,Z5284⟩,⟨⟨(R u32 Z1425 32),Z6962,(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R u48 Z2407 48),Z3651,Z5707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z5771,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u32 Z1532 32),(R Z7030 u118 118),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u112 Z2478 112),Z3760⟩,⟨⟨Z335,Z5872,Z335,Z335⟩,⟨Z1815,(R Z7205 u74 74),Z1815,Z1815⟩,Z2866,Z4169⟩,⟨⟨Z697,Z6364,Z697,Z697⟩,⟨(R u55 Z1993 55),Z7530,(R u55 Z1993 55),(R u55 Z1993 55)⟩,(R (R Z3156 u93 93) u117 117),Z4721⟩,⟨⟨(R Z1041 u88 88),Z6793,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z2235,Z7775,Z2235,Z2235⟩,Z3433,Z5389⟩⟩,⟨⟨⟨Z161,Z5797,Z161,Z161⟩,⟨(R u96 (R u87 Z1606 87) 96),(R Z7063 u118 118),(R u96 (R u87 Z1606 87) 96),(R u96 (R u87 Z1606 87) 96)⟩,(R u113 Z2552 113),Z3820⟩,⟨⟨(R Z400 u88 88),Z6020,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1854,(R Z7256 u74 74),Z1854,Z1854⟩,(R (R Z2970 u50 50) u57 57),(R Z4425 u93 93)⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z6447,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u48 Z2041 48),(R Z7560 u118 118),(R u48 Z2041 48),(R u48 Z2041 48)⟩,(R Z3258 u119 119),Z4901⟩,⟨⟨(R u89 (R (R Z1304 u73 73) u81 81) 89),(R Z6876 u118 118),(R u89 (R (R Z1304 u73 73) u81 81) 89),(R u89 (R (R Z1304 u73 73) u81 81) 89)⟩,(R u112 Z2279 112),Z3498,Z5415⟩⟩,⟨⟨⟨Z187,Z5825,Z187,Z187⟩,⟨(R u113 (R u65 Z1704 65) 113),Z7101,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2648,Z3859⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z6117,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R Z1894 u33 33),Z7329,(R Z1894 u33 33),(R Z1894 u33 33)⟩,Z3028,(R Z4541 u93 93)⟩,⟨⟨(R u86 Z927 86),Z6620,(R u86 Z927 86),(R u86 Z927 86)⟩,⟨(R u41 (R (R Z2105 u9 9) u33 33) 41),(R Z7607 u118 118),(R u41 (R (R Z2105 u9 9) u33 33) 41),(R u41 (R (R Z2105 u9 9) u33 33) 41)⟩,Z3319,Z5148⟩,⟨⟨(R u89 Z1388 89),Z6923,(R u89 Z1388 89),(R u89 Z1388 89)⟩,(R u48 Z2363 48),Z3620,Z5679⟩⟩,⟨⟨⟨Z284,Z5852,Z284,Z284⟩,⟨Z1759,Z7146,Z1759,Z1759⟩,(R u55 (R u49 Z2692 49) 55),(R Z4005 u93 93)⟩,⟨⟨Z567,(R (R Z6216 u74 74) u118 118),Z567,Z567⟩,⟨Z1948,Z7376,Z1948,Z1948⟩,Z3077,Z4645⟩,⟨⟨Z999,Z6722,Z999,Z999⟩,⟨(R (R Z2187 u74 74) u105 105),Z7739,(R (R Z2187 u74 74) u105 105),(R (R Z2187 u74 74) u105 105)⟩,Z3352,Z5312⟩,⟨⟨(R u32 Z1432 32),Z6968,(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u112 Z2429 112),Z3665,(R Z5724 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z5779,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u96 Z1558 96),(R Z7040 u74 74),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u112 Z2484 112),Z3764⟩,⟨⟨(R u87 Z345 87),Z5946,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1822,(R Z7213 u74 74),Z1822,Z1822⟩,(R u113 Z2921 113),Z4225⟩,⟨⟨Z742,Z6392,Z742,Z742⟩,⟨Z2014,Z7536,Z2014,Z2014⟩,Z3176,Z4764⟩,⟨⟨(R u86 Z1138 86),Z6804,(R u86 Z1138 86),(R u86 Z1138 86)⟩,⟨(R Z2239 u105 105),Z7795,(R Z2239 u105 105),(R Z2239 u105 105)⟩,Z3452,Z5399⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z5805,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u32 Z1633 32),Z7082,(R u32 Z1633 32),(R u32 Z1633 32)⟩,(R Z2574 u118 118),Z3827⟩,⟨⟨Z471,Z6040,Z471,Z471⟩,⟨Z1865,(R Z7282 u74 74),Z1865,Z1865⟩,Z2994,Z4465⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z6548,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u48 Z2048 48),Z7588,(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R Z3262 u119 119),Z4921⟩,⟨⟨Z1327,Z6888,Z1327,Z1327⟩,Z2295,Z3506,Z5615⟩⟩,⟨⟨⟨Z191,Z5831,Z191,Z191⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z7106,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,Z2664,Z3863⟩,⟨⟨Z545,Z6132,Z545,Z545⟩,⟨(R Z1919 u69 69),Z7354,(R Z1919 u69 69),(R Z1919 u69 69)⟩,Z3045,Z4581⟩,⟨⟨(R (R Z958 u23 23) u51 51),Z6664,(R (R Z958 u23 23) u51 51),(R (R Z958 u23 23) u51 51)⟩,⟨Z2136,(R Z7618 u118 118),Z2136,Z2136⟩,Z3323,Z5189⟩,⟨⟨(R u89 Z1399 89),Z6946,(R u89 Z1399 89),(R u89 Z1399 89)⟩,(R u112 Z2377 112),Z3637,Z5686⟩⟩,⟨⟨⟨(R u86 Z290 86),Z5858,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1763,Z7151,Z1763,Z1763⟩,Z2748,Z4041⟩,⟨⟨(R Z614 u74 74),Z6244,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨Z1955,Z7492,Z1955,Z1955⟩,Z3086,Z4669⟩,⟨⟨Z1014,Z6735,Z1014,Z1014⟩,⟨(R u41 Z2193 41),Z7746,(R u41 Z2193 41),(R u41 Z2193 41)⟩,Z3384,Z5359⟩,⟨⟨(R u96 Z1446 96),Z7001,(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u112 Z2433 112),Z3675,(R Z5741 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z5749 u93 93),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u96 Z1457 96),Z7008,(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u48 Z2457 48),Z3704⟩,⟨⟨Z300,Z5863,Z300,Z300⟩,⟨Z1796,(R Z7165 u118 118),Z1796,Z1796⟩,(R u55 Z2795 55),Z4089⟩,⟨⟨(R u77 (R (R Z666 u69 69) u73 73) 77),(R Z6276 u118 118),(R u77 (R (R Z666 u69 69) u73 73) 77),(R u77 (R (R Z666 u69 69) u73 73) 77)⟩,⟨(R Z1976 u118 118),Z7499,(R Z1976 u118 118),(R Z1976 u118 118)⟩,Z3108,Z4697⟩,⟨⟨Z1025,Z6747,Z1025,Z1025⟩,⟨(R u41 Z2205 41),Z7766,(R u41 Z2205 41),(R u41 Z2205 41)⟩,Z3399,(R Z5370 u93 93)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5786,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u32 Z1575 32),(R Z7052 u74 74),(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R u113 Z2509 113),Z3773⟩,⟨⟨Z359,Z5968,Z359,Z359⟩,⟨Z1844,(R (R Z7222 u74 74) u118 118),Z1844,Z1844⟩,(R u113 (R u89 Z2937 89) 113),Z4277⟩,⟨⟨(R u77 Z763 77),Z6416,(R u77 Z763 77),(R u77 Z763 77)⟩,⟨Z2025,Z7544,Z2025,Z2025⟩,(R Z3208 u118 118),Z4865⟩,⟨⟨(R (R (R u87 Z1199 87) u88 88) u119 119),Z6817,(R (R (R u87 Z1199 87) u88 88) u119 119),(R (R (R u87 Z1199 87) u88 88) u119 119)⟩,⟨(R u48 Z2254 48),(R Z7811 u118 118),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3467,Z5407⟩⟩,⟨⟨⟨Z179,Z5813,Z179,Z179⟩,⟨(R u96 Z1648 96),(R Z7090 u118 118),(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u113 Z2616 113),Z3842⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z6072,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨Z1875,Z7312,Z1875,Z1875⟩,Z3005,Z4512⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z6572,(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨(R u112 Z2065 112),Z7595,(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R u48 (R u32 Z3284 32) 48),Z5027⟩,⟨⟨(R u89 Z1338 89),(R Z6896 u118 118),(R u89 Z1338 89),(R u89 Z1338 89)⟩,(R u77 Z2336 77),Z3564,Z5637⟩⟩,⟨⟨⟨(R u1 Z207 1),Z5836,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1751,Z7136,Z1751,Z1751⟩,Z2677,Z3875⟩,⟨⟨Z557,Z6164,Z557,Z557⟩,⟨Z1927,(R Z7365 u118 118),Z1927,Z1927⟩,Z3050,Z4613⟩,⟨⟨(R u87 Z968 87),(R Z6688 u118 118),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z2162,(R Z7626 u118 118),Z2162,Z2162⟩,Z3331,Z5255⟩,⟨⟨Z1411,Z6957,Z1411,Z1411⟩,(R u112 Z2389 112),Z3645,Z5702⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z5764,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u32 Z1522 32),Z7015,(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u112 Z2474 112),Z3735⟩,⟨⟨(R (R Z323 u3 3) u23 23),Z5869,(R (R Z323 u3 3) u23 23),(R (R Z323 u3 3) u23 23)⟩,⟨Z1812,Z7172,Z1812,Z1812⟩,Z2840,Z4117⟩,⟨⟨Z689,Z6351,Z689,Z689⟩,⟨(R u55 Z1989 55),(R Z7526 u118 118),(R u55 Z1989 55),(R u55 Z1989 55)⟩,(R Z3152 u117 117),Z4713⟩,⟨⟨(R Z1037 u88 88),Z6770,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z2224,(R Z7771 u118 118),Z2224,Z2224⟩,Z3427,Z5381⟩⟩,⟨⟨⟨Z158,Z5792,Z158,Z158⟩,⟨(R u96 (R u87 Z1603 87) 96),Z7059,(R u96 (R u87 Z1603 87) 96),(R u96 (R u87 Z1603 87) 96)⟩,(R (R u113 (R Z2521 u81 81) 113) u117 117),Z3810⟩,⟨⟨Z379,Z6000,Z379,Z379⟩,⟨Z1848,(R Z7248 u74 74),Z1848,Z1848⟩,Z2962,Z4301⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z6440,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R Z2029 u119 119),Z7555,(R Z2029 u119 119),(R Z2029 u119 119)⟩,(R u55 Z3226 55),Z4893⟩,⟨⟨(R u89 Z1284 89),Z6861,(R u89 Z1284 89),(R u89 Z1284 89)⟩,⟨(R u112 Z2273 112),(R Z7848 u118 118),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3493,Z5412⟩⟩,⟨⟨⟨Z183,Z5819,Z183,Z183⟩,⟨(R u96 (R Z1658 u88 88) 96),Z7097,(R u96 (R Z1658 u88 88) 96),(R u96 (R Z1658 u88 88) 96)⟩,Z2645,Z3856⟩,⟨⟨Z519,Z6100,Z519,Z519⟩,⟨Z1886,Z7319,Z1886,Z1886⟩,(R (R Z3020 u51 51) u57 57),(R Z4529 u93 93)⟩,⟨⟨(R u86 Z922 86),Z6600,(R u86 Z922 86),(R u86 Z922 86)⟩,⟨(R u112 Z2073 112),Z7602,(R u112 Z2073 112),(R u112 Z2073 112)⟩,(R u112 (R u96 Z3310 96) 112),Z5054⟩,⟨⟨(R Z1359 u74 74),(R Z6904 u74 74),(R Z1359 u74 74),(R Z1359 u74 74)⟩,(R u48 Z2360 48),Z3615,Z5668⟩⟩,⟨⟨⟨Z262,Z5848,Z262,Z262⟩,⟨Z1755,Z7142,Z1755,Z1755⟩,(R u55 (R u49 Z2682 49) 55),Z3881⟩,⟨⟨(R Z562 u73 73),(R Z6200 u74 74),(R Z562 u73 73),(R Z562 u73 73)⟩,⟨Z1934,Z7371,Z1934,Z1934⟩,Z3056,Z4629⟩,⟨⟨Z989,Z6713,Z989,Z989⟩,⟨(R (R Z2184 u74 74) u105 105),Z7733,(R (R Z2184 u74 74) u105 105),(R (R Z2184 u74 74) u105 105)⟩,Z3339,Z5302⟩,⟨⟨(R u32 Z1426 32),Z6963,(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u48 Z2410 48),Z3656,(R Z5713 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z5772,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u32 Z1535 32),Z7036,(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u112 Z2479 112),Z3761⟩,⟨⟨(R u87 Z336 87),Z5874,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1817,(R Z7206 u74 74),Z1817,Z1817⟩,(R (R (R Z2888 u88 88) u118 118) u119 119),Z4185⟩,⟨⟨(R Z723 u74 74),Z6372,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u55 Z1996 55),Z7531,(R u55 Z1996 55),(R u55 Z1996 55)⟩,(R (R Z3157 u93 93) u117 117),Z4725⟩,⟨⟨(R u86 (R u85 Z1126 85) 86),Z6797,(R u86 (R u85 Z1126 85) 86),(R u86 (R u85 Z1126 85) 86)⟩,⟨(R Z2236 u105 105),Z7786,(R Z2236 u105 105),(R Z2236 u105 105)⟩,Z3434,Z5391⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z5798,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨(R u96 (R u87 Z1607 87) 96),Z7065,(R u96 (R u87 Z1607 87) 96),(R u96 (R u87 Z1607 87) 96)⟩,(R u113 Z2556 113),Z3821⟩,⟨⟨(R Z403 u88 88),Z6024,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1856,(R Z7257 u74 74),Z1856,Z1856⟩,(R (R Z2971 u50 50) u57 57),Z4441⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z6448,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u48 Z2044 48),Z7564,(R u48 Z2044 48),(R u48 Z2044 48)⟩,(R Z3259 u119 119),Z4902⟩,⟨⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u93 93),(R Z6877 u118 118),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u93 93),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u93 93)⟩,(R u112 Z2280 112),Z3500,Z5416⟩⟩,⟨⟨⟨Z188,Z5826,Z188,Z188⟩,⟨Z1712,(R Z7102 u118 118),Z1712,Z1712⟩,(R (R Z2649 u50 50) u51 51),Z3860⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z6119,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R Z1896 u33 33),Z7330,(R Z1896 u33 33),(R Z1896 u33 33)⟩,Z3035,(R Z4549 u93 93)⟩,⟨⟨(R u86 Z928 86),Z6624,(R u86 Z928 86),(R u86 Z928 86)⟩,⟨(R (R u41 (R (R Z2107 u9 9) u33 33) 41) u57 57),Z7609,(R (R u41 (R (R Z2107 u9 9) u33 33) 41) u57 57),(R (R u41 (R (R Z2107 u9 9) u33 33) 41) u57 57)⟩,Z3320,Z5158⟩,⟨⟨(R u89 Z1389 89),Z6924,(R u89 Z1389 89),(R u89 Z1389 89)⟩,(R u48 Z2364 48),Z3632,Z5681⟩⟩,⟨⟨⟨(R u86 Z285 86),Z5855,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1760,(R Z7147 u118 118),Z1760,Z1760⟩,(R u55 (R u49 Z2693 49) 55),Z4017⟩,⟨⟨Z588,(R Z6224 u74 74),Z588,Z588⟩,⟨Z1950,(R Z7391 u118 118),Z1950,Z1950⟩,Z3078,Z4657⟩,⟨⟨Z1005,Z6723,Z1005,Z1005⟩,⟨(R Z2188 u74 74),Z7740,(R Z2188 u74 74),(R Z2188 u74 74)⟩,Z3357,Z5353⟩,⟨⟨(R u96 Z1440 96),Z6970,(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u112 Z2430 112),Z3668,(R Z5726 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z5780,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u96 (R u86 Z1559 86) 96),(R Z7044 u74 74),(R u96 (R u86 Z1559 86) 96),(R u96 (R u86 Z1559 86) 96)⟩,(R u112 Z2487 112),Z3765⟩,⟨⟨(R u87 Z346 87),Z5950,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1828,(R Z7214 u74 74),Z1828,Z1828⟩,(R u113 Z2924 113),Z4233⟩,⟨⟨(R Z745 u13 13),Z6396,(R Z745 u13 13),(R Z745 u13 13)⟩,⟨Z2016,Z7537,Z2016,Z2016⟩,Z3181,Z4793⟩,⟨⟨(R (R (R u86 Z1147 86) u88 88) u118 118),Z6805,(R (R (R u86 Z1147 86) u88 88) u118 118),(R (R (R u86 Z1147 86) u88 88) u118 118)⟩,⟨Z2240,Z7796,Z2240,Z2240⟩,Z3454,Z5400⟩⟩,⟨⟨⟨Z173,Z5807,Z173,Z173⟩,⟨(R u32 Z1642 32),Z7085,(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u113 Z2603 113),Z3828⟩,⟨⟨Z472,Z6046,Z472,Z472⟩,⟨Z1866,(R (R Z7286 u74 74) u118 118),Z1866,Z1866⟩,Z2995,Z4493⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z6552 u118 118),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u48 Z2050 48),Z7589,(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3264,Z4940⟩,⟨⟨(R Z1329 u25 25),Z6891,(R Z1329 u25 25),(R Z1329 u25 25)⟩,Z2303,Z3510,Z5618⟩⟩,⟨⟨⟨Z192,Z5832,Z192,Z192⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z7128,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,Z2668,Z3864⟩,⟨⟨Z546,Z6136,Z546,Z546⟩,⟨(R (R Z1920 u69 69) u117 117),Z7359,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,Z3046,Z4593⟩,⟨⟨(R (R (R Z959 u3 3) u23 23) u51 51),Z6668,(R (R (R Z959 u3 3) u23 23) u51 51),(R (R (R Z959 u3 3) u23 23) u51 51)⟩,⟨(R u41 Z2144 41),Z7620,(R u41 Z2144 41),(R u41 Z2144 41)⟩,Z3325,Z5192⟩,⟨⟨(R u89 Z1400 89),Z6950,(R u89 Z1400 89),(R u89 Z1400 89)⟩,(R u112 Z2378 112),Z3639,Z5692⟩⟩,⟨⟨⟨Z291,Z5859,Z291,Z291⟩,⟨Z1765,Z7160,Z1765,Z1765⟩,(R (R Z2756 u22 22) u50 50),Z4045⟩,⟨⟨Z616,Z6260,Z616,Z616⟩,⟨Z1957,Z7493,Z1957,Z1957⟩,Z3092,Z4681⟩,⟨⟨Z1015,Z6739,Z1015,Z1015⟩,⟨(R u41 Z2200 41),Z7747,(R u41 Z2200 41),(R u41 Z2200 41)⟩,Z3393,Z5360⟩,⟨⟨(R u96 Z1450 96),Z7003,(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u112 Z2434 112),Z3697,(R Z5742 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),Z5758,(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81)⟩,⟨(R u96 Z1458 96),Z7010,(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u48 Z2471 48),Z3706⟩,⟨⟨Z304,Z5864,Z304,Z304⟩,⟨Z1798,(R Z7166 u118 118),Z1798,Z1798⟩,(R u55 (R (R Z2809 u23 23) u51 51) 55),Z4093⟩,⟨⟨(R (R u77 (R (R Z669 u69 69) u73 73) 77) u93 93),Z6284,(R (R u77 (R (R Z669 u69 69) u73 73) 77) u93 93),(R (R u77 (R (R Z669 u69 69) u73 73) 77) u93 93)⟩,⟨Z1977,Z7500,Z1977,Z1977⟩,Z3109,Z4701⟩,⟨⟨Z1029,(R Z6751 u74 74),Z1029,Z1029⟩,⟨Z2208,Z7767,Z2208,Z2208⟩,Z3412,Z5374⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5787,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u32 Z1576 32),Z7054,(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R u113 Z2512 113),Z3774⟩,⟨⟨Z374,Z5980,Z374,Z374⟩,⟨Z1845,(R Z7224 u74 74),Z1845,Z1845⟩,Z2946,Z4281⟩,⟨⟨(R u77 Z764 77),Z6420,(R u77 Z764 77),(R u77 Z764 77)⟩,⟨(R Z2026 u119 119),Z7545,(R Z2026 u119 119),(R Z2026 u119 119)⟩,(R Z3210 u118 118),Z4874⟩,⟨⟨(R u32 Z1218 32),Z6839,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2259 48),Z7817,(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3488,Z5408⟩⟩,⟨⟨⟨Z180,Z5814,Z180,Z180⟩,⟨(R u96 Z1651 96),Z7092,(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R u113 Z2617 113),Z3848⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z6080,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨Z1879,(R Z7315 u118 118),Z1879,Z1879⟩,Z3006,(R Z4513 u93 93)⟩,⟨⟨(R (R (R Z908 u2 2) u22 22) u50 50),Z6580,(R (R (R Z908 u2 2) u22 22) u50 50),(R (R (R Z908 u2 2) u22 22) u50 50)⟩,⟨(R u112 Z2067 112),Z7596,(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R u112 (R u96 Z3300 96) 112),Z5028⟩,⟨⟨(R u89 Z1340 89),Z6898,(R u89 Z1340 89),(R u89 Z1340 89)⟩,(R u77 Z2341 77),Z3589,Z5648⟩⟩,⟨⟨⟨Z247,Z5837,Z247,Z247⟩,⟨Z1752,Z7137,Z1752,Z1752⟩,Z2678,Z3877⟩,⟨⟨(R Z559 u73 73),Z6168,(R Z559 u73 73),(R Z559 u73 73)⟩,⟨Z1930,Z7367,Z1930,Z1930⟩,Z3052,Z4617⟩,⟨⟨(R u87 Z979 87),Z6704,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z2176,Z7630,Z2176,Z2176⟩,Z3333,Z5274⟩,⟨⟨Z1413,Z6958,Z1413,Z1413⟩,(R u112 Z2390 112),Z3647,Z5704⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z5765,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u32 Z1523 32),Z7025,(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u112 Z2475 112),Z3756⟩,⟨⟨(R u87 Z332 87),Z5870,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1813,(R Z7175 u74 74),Z1813,Z1813⟩,(R u55 Z2841 55),(R Z4145 u93 93)⟩,⟨⟨(R Z694 u13 13),Z6352,(R Z694 u13 13),(R Z694 u13 13)⟩,⟨Z1990,Z7528,Z1990,Z1990⟩,(R (R Z3153 u93 93) u117 117),Z4717⟩,⟨⟨(R Z1038 u88 88),Z6777,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2232,Z7773,Z2232,Z2232⟩,Z3428,Z5386⟩⟩,⟨⟨⟨Z159,Z5793,Z159,Z159⟩,⟨(R u96 Z1604 96),Z7060,(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u113 Z2550 113),Z3813⟩,⟨⟨Z380,Z6008,Z380,Z380⟩,⟨Z1850,(R Z7251 u74 74),Z1850,Z1850⟩,Z2965,Z4305⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z6444,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u48 Z2038 48),Z7556,(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3234,Z4898⟩,⟨⟨(R (R u89 (R (R Z1301 u73 73) u81 81) 89) u93 93),Z6862,(R (R u89 (R (R Z1301 u73 73) u81 81) 89) u93 93),(R (R u89 (R (R Z1301 u73 73) u81 81) 89) u93 93)⟩,(R u112 Z2274 112),Z3495,Z5413⟩⟩,⟨⟨⟨Z185,Z5820,Z185,Z185⟩,⟨(R u113 (R u65 Z1695 65) 113),Z7098,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2646,Z3857⟩,⟨⟨Z522,(R Z6104 u74 74),Z522,Z522⟩,⟨Z1891,Z7322,Z1891,Z1891⟩,(R (R Z3021 u51 51) u57 57),(R Z4533 u93 93)⟩,⟨⟨Z923,Z6608,Z923,Z923⟩,⟨(R u112 Z2074 112),Z7604,(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3317,Z5056⟩,⟨⟨Z1360,(R Z6909 u74 74),Z1360,Z1360⟩,(R u48 Z2361 48),Z3616,Z5669⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u22 22),Z5849,(R (R Z270 u2 2) u22 22),(R (R Z270 u2 2) u22 22)⟩,⟨Z1756,Z7143,Z1756,Z1756⟩,(R u49 Z2686 49),Z3885⟩,⟨⟨(R Z564 u73 73),(R Z6204 u74 74),(R Z564 u73 73),(R Z564 u73 73)⟩,⟨Z1943,(R Z7372 u118 118),Z1943,Z1943⟩,Z3074,Z4633⟩,⟨⟨Z992,Z6717,Z992,Z992⟩,⟨(R (R Z2185 u74 74) u105 105),Z7735,(R (R Z2185 u74 74) u105 105),(R (R Z2185 u74 74) u105 105)⟩,Z3341,Z5307⟩,⟨⟨(R u32 Z1430 32),Z6965,(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u48 Z2411 48),Z3658,(R Z5720 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z5775,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u96 (R u86 Z1556 86) 96),(R Z7037 u74 74),(R u96 (R u86 Z1556 86) 96),(R u96 (R u86 Z1556 86) 96)⟩,(R u112 Z2481 112),Z3762⟩,⟨⟨(R u87 Z343 87),Z5930,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1818,(R Z7207 u74 74),Z1818,Z1818⟩,(R (R (R Z2890 u88 88) u118 118) u119 119),(R Z4209 u93 93)⟩,⟨⟨Z724,Z6380,Z724,Z724⟩,⟨Z2004,Z7533,Z2004,Z2004⟩,Z3163,Z4729⟩,⟨⟨(R u86 (R u85 Z1127 85) 86),Z6798,(R u86 (R u85 Z1127 85) 86),(R u86 (R u85 Z1127 85) 86)⟩,⟨(R Z2237 u105 105),(R Z7790 u118 118),(R Z2237 u105 105),(R Z2237 u105 105)⟩,Z3436,Z5393⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z5801,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨(R u96 Z1608 96),Z7066,(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R u113 Z2557 113),Z3823⟩,⟨⟨(R Z404 u88 88),Z6028,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1858,(R Z7263 u74 74),Z1858,Z1858⟩,Z2987,Z4449⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z6536,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u48 Z2045 48),Z7565,(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3260,Z4903⟩,⟨⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u93 93),Z6883,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u93 93),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u93 93)⟩,(R u112 Z2285 112),Z3503,Z5417⟩⟩,⟨⟨⟨Z189,Z5827,Z189,Z189⟩,⟨Z1723,Z7104,Z1723,Z1723⟩,(R (R Z2651 u50 50) u51 51),Z3861⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z6120,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R Z1897 u33 33),Z7331,(R Z1897 u33 33),(R Z1897 u33 33)⟩,Z3041,Z4553⟩,⟨⟨(R Z933 u81 81),Z6628,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R (R u41 (R (R Z2108 u9 9) u33 33) 41) u57 57),Z7610,(R (R u41 (R (R Z2108 u9 9) u33 33) 41) u57 57),(R (R u41 (R (R Z2108 u9 9) u33 33) 41) u57 57)⟩,Z3321,Z5163⟩,⟨⟨(R u89 Z1397 89),Z6930,(R u89 Z1397 89),(R u89 Z1397 89)⟩,(R u112 Z2375 112),Z3633,Z5683⟩⟩,⟨⟨⟨(R u86 Z287 86),Z5856,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1761,Z7149,Z1761,Z1761⟩,(R u49 Z2698 49),Z4021⟩,⟨⟨Z590,(R Z6228 u74 74),Z590,Z590⟩,⟨Z1951,Z7397,Z1951,Z1951⟩,Z3080,Z4661⟩,⟨⟨Z1009,Z6729,Z1009,Z1009⟩,⟨Z2189,Z7742,Z2189,Z2189⟩,Z3375,Z5355⟩,⟨⟨(R u96 Z1444 96),Z6992,(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u112 Z2431 112),Z3670,(R Z5738 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z5783,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u96 (R u86 Z1560 86) 96),(R Z7045 u74 74),(R u96 (R u86 Z1560 86) 96),(R u96 (R u86 Z1560 86) 96)⟩,(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),Z3767⟩,⟨⟨(R Z348 u69 69),Z5956,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨Z1834,(R Z7217 u74 74),Z1834,Z1834⟩,(R u113 (R u89 Z2928 89) 113),Z4245⟩,⟨⟨(R Z748 u13 13),Z6398,(R Z748 u13 13),(R Z748 u13 13)⟩,⟨Z2018,Z7538,Z2018,Z2018⟩,Z3184,Z4843⟩,⟨⟨(R u87 (R u85 Z1185 85) 87),Z6808,(R u87 (R u85 Z1185 85) 87),(R u87 (R u85 Z1185 85) 87)⟩,⟨(R Z2241 u105 105),Z7806,(R Z2241 u105 105),(R Z2241 u105 105)⟩,Z3456,Z5402⟩⟩,⟨⟨⟨Z174,Z5809,Z174,Z174⟩,⟨(R u96 Z1643 96),Z7086,(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u113 Z2604 113),Z3829⟩,⟨⟨Z475,Z6048,Z475,Z475⟩,⟨Z1869,Z7307,Z1869,Z1869⟩,Z2996,Z4501⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z6560,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u112 Z2058 112),Z7591,(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R u48 (R u32 Z3274 32) 48),Z4982⟩,⟨⟨Z1333,Z6892,Z1333,Z1333⟩,(R u41 Z2312 41),Z3512,Z5624⟩⟩,⟨⟨⟨Z193,Z5833,Z193,Z193⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z7129,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,Z2670,Z3866⟩,⟨⟨Z547,Z6140,Z547,Z547⟩,⟨(R (R Z1922 u69 69) u117 117),Z7360,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,Z3047,Z4601⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z6672,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨(R u41 Z2145 41),Z7622,(R u41 Z2145 41),(R u41 Z2145 41)⟩,Z3326,Z5196⟩,⟨⟨(R u89 Z1401 89),Z6951,(R u89 Z1401 89),(R u89 Z1401 89)⟩,(R u112 Z2385 112),Z3641,Z5694⟩⟩,⟨⟨⟨(R u86 Z292 86),Z5860,(R u86 Z292 86),(R u86 Z292 86)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z7161,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,(R (R Z2757 u22 22) u50 50),(R Z4077 u93 93)⟩,⟨⟨(R Z617 u74 74),Z6264,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨Z1959,Z7495,Z1959,Z1959⟩,Z3101,Z4685⟩,⟨⟨Z1017,Z6740,Z1017,Z1017⟩,⟨(R u41 Z2202 41),Z7757,(R u41 Z2202 41),(R u41 Z2202 41)⟩,Z3394,Z5362⟩,⟨⟨(R u96 Z1451 96),(R Z7004 u118 118),(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u112 Z2435 112),Z3699,(R Z5743 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z62 65),Z5759,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R (R Z1487 u13 13) u21 21) u25 25),(R Z7011 u118 118),(R (R (R Z1487 u13 13) u21 21) u25 25),(R (R (R Z1487 u13 13) u21 21) u25 25)⟩,(R u112 Z2472 112),Z3708⟩,⟨⟨Z309,Z5867,Z309,Z309⟩,⟨Z1800,Z7170,Z1800,Z1800⟩,(R u55 (R (R Z2810 u23 23) u51 51) 55),Z4101⟩,⟨⟨(R (R u77 (R (R Z670 u69 69) u73 73) 77) u93 93),Z6288,(R (R u77 (R (R Z670 u69 69) u73 73) 77) u93 93),(R (R u77 (R (R Z670 u69 69) u73 73) 77) u93 93)⟩,⟨(R u55 Z1980 55),Z7522,(R u55 Z1980 55),(R u55 Z1980 55)⟩,Z3115,Z4705⟩,⟨⟨Z1031,(R Z6754 u74 74),Z1031,Z1031⟩,⟨Z2209,Z7768,Z2209,Z2209⟩,Z3417,Z5375⟩⟩,⟨⟨⟨Z139,Z5788,Z139,Z139⟩,⟨(R u32 Z1578 32),Z7055,(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u113 Z2513 113),Z3793⟩,⟨⟨Z377,Z5992,Z377,Z377⟩,⟨Z1846,(R Z7225 u74 74),Z1846,Z1846⟩,Z2958,Z4285⟩,⟨⟨(R u77 Z765 77),Z6428,(R u77 Z765 77),(R u77 Z765 77)⟩,⟨(R Z2027 u119 119),(R Z7552 u118 118),(R Z2027 u119 119),(R Z2027 u119 119)⟩,(R u55 Z3222 55),Z4875⟩,⟨⟨(R u32 Z1219 32),Z6848,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2261 48),(R Z7836 u118 118),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3489,Z5409⟩⟩,⟨⟨⟨Z181,Z5815,Z181,Z181⟩,⟨(R u96 Z1654 96),Z7093,(R u96 Z1654 96),(R u96 Z1654 96)⟩,(R Z2626 u119 119),Z3854⟩,⟨⟨Z512,(R Z6084 u118 118),Z512,Z512⟩,⟨Z1880,Z7317,Z1880,Z1880⟩,Z3009,(R Z4521 u93 93)⟩,⟨⟨(R u86 Z920 86),(R Z6584 u118 118),(R u86 Z920 86),(R u86 Z920 86)⟩,⟨(R u112 Z2070 112),Z7597,(R u112 Z2070 112),(R u112 Z2070 112)⟩,(R u112 (R u96 Z3306 96) 112),Z5051⟩,⟨⟨(R u89 Z1342 89),Z6900,(R u89 Z1342 89),(R u89 Z1342 89)⟩,(R Z2342 u105 105),Z3591,Z5649⟩⟩,⟨⟨⟨Z251,Z5846,Z251,Z251⟩,⟨Z1753,Z7139,Z1753,Z1753⟩,Z2679,Z3878⟩,⟨⟨(R Z560 u73 73),(R Z6184 u74 74),(R Z560 u73 73),(R Z560 u73 73)⟩,⟨Z1931,Z7368,Z1931,Z1931⟩,Z3054,Z4620⟩,⟨⟨(R u87 Z980 87),Z6708,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z2179,Z7631,Z2179,Z2179⟩,Z3335,Z5283⟩,⟨⟨(R u32 Z1420 32),Z6961,(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R u48 Z2402 48),Z3649,Z5706⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z5770,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u32 Z1531 32),Z7026,(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u112 Z2477 112),Z3759⟩,⟨⟨(R u87 Z334 87),Z5871,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1814,(R Z7202 u74 74),Z1814,Z1814⟩,(R u55 Z2843 55),Z4157⟩,⟨⟨(R Z695 u13 13),Z6362,(R Z695 u13 13),(R Z695 u13 13)⟩,⟨(R u55 Z1991 55),Z7529,(R u55 Z1991 55),(R u55 Z1991 55)⟩,(R (R Z3155 u93 93) u117 117),Z4720⟩,⟨⟨(R Z1040 u88 88),Z6778,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z2233,Z7774,Z2233,Z2233⟩,Z3430,Z5388⟩⟩,⟨⟨⟨Z160,Z5794,Z160,Z160⟩,⟨(R u96 Z1605 96),Z7062,(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u113 Z2551 113),Z3816⟩,⟨⟨Z392,(R Z6012 u118 118),Z392,Z392⟩,⟨Z1852,(R Z7255 u74 74),Z1852,Z1852⟩,(R (R Z2967 u50 50) u57 57),Z4309⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z6445,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u48 Z2039 48),(R Z7559 u118 118),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3250,Z4900⟩,⟨⟨(R (R u89 (R Z1302 u81 81) 89) u93 93),Z6873,(R (R u89 (R Z1302 u81 81) 89) u93 93),(R (R u89 (R Z1302 u81 81) 89) u93 93)⟩,(R u112 Z2275 112),Z3496,Z5414⟩⟩,⟨⟨⟨Z186,Z5824,Z186,Z186⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7099,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2647,Z3858⟩,⟨⟨Z531,Z6108,Z531,Z531⟩,⟨(R Z1892 u33 33),Z7324,(R Z1892 u33 33),(R Z1892 u33 33)⟩,(R (R Z3025 u51 51) u57 57),(R Z4537 u93 93)⟩,⟨⟨(R u86 Z926 86),(R Z6612 u118 118),(R u86 Z926 86),(R u86 Z926 86)⟩,⟨(R u112 Z2076 112),Z7606,(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3318,Z5137⟩,⟨⟨Z1380,Z6918,Z1380,Z1380⟩,(R u48 Z2362 48),Z3619,Z5671⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u22 22),Z5851,(R (R Z272 u2 2) u22 22),(R (R Z272 u2 2) u22 22)⟩,⟨Z1757,Z7144,Z1757,Z1757⟩,(R u49 Z2687 49),Z3954⟩,⟨⟨Z565,(R Z6212 u74 74),Z565,Z565⟩,⟨Z1944,Z7375,Z1944,Z1944⟩,Z3075,Z4641⟩,⟨⟨Z993,Z6718,Z993,Z993⟩,⟨(R (R Z2186 u74 74) u105 105),Z7738,(R (R Z2186 u74 74) u105 105),(R (R Z2186 u74 74) u105 105)⟩,Z3351,Z5309⟩,⟨⟨(R u32 Z1431 32),(R Z6966 u118 118),(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R u112 Z2428 112),Z3660,(R Z5723 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z5777,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u96 Z1557 96),(R Z7039 u74 74),(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u112 Z2482 112),Z3763⟩,⟨⟨Z344,Z5942,Z344,Z344⟩,⟨Z1821,(R Z7212 u74 74),Z1821,Z1821⟩,(R (R Z2892 u88 88) u118 118),Z4217⟩,⟨⟨Z741,(R Z6384 u118 118),Z741,Z741⟩,⟨Z2010,(R Z7534 u118 118),Z2010,Z2010⟩,Z3175,Z4732⟩,⟨⟨(R u86 (R u85 Z1129 85) 86),(R Z6801 u118 118),(R u86 (R u85 Z1129 85) 86),(R u86 (R u85 Z1129 85) 86)⟩,⟨(R Z2238 u105 105),Z7794,(R Z2238 u105 105),(R Z2238 u105 105)⟩,Z3437,Z5394⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z5803,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u32 Z1629 32),Z7067,(R u32 Z1629 32),(R u32 Z1629 32)⟩,(R u113 Z2558 113),Z3824⟩,⟨⟨(R Z405 u88 88),(R Z6036 u74 74),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1860,(R Z7280 u74 74),Z1860,Z1860⟩,Z2993,Z4461⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z6540,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u48 Z2047 48),Z7566,(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R Z3261 u119 119),Z4919⟩,⟨⟨Z1307,Z6887,Z1307,Z1307⟩,(R u112 Z2287 112),Z3505,Z5597⟩⟩,⟨⟨⟨Z190,Z5828,Z190,Z190⟩,⟨(R (R Z1734 u2 2) u33 33),Z7105,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,(R (R Z2652 u50 50) u51 51),Z3862⟩,⟨⟨Z543,Z6130,Z543,Z543⟩,⟨Z1899,Z7353,Z1899,Z1899⟩,Z3043,Z4573⟩,⟨⟨Z936,(R Z6656 u118 118),Z936,Z936⟩,⟨(R (R u41 (R (R Z2109 u9 9) u33 33) 41) u57 57),Z7611,(R (R u41 (R (R Z2109 u9 9) u33 33) 41) u57 57),(R (R u41 (R (R Z2109 u9 9) u33 33) 41) u57 57)⟩,Z3322,Z5164⟩,⟨⟨(R u89 Z1398 89),Z6931,(R u89 Z1398 89),(R u89 Z1398 89)⟩,(R u112 Z2376 112),Z3635,Z5684⟩⟩,⟨⟨⟨(R u86 Z289 86),Z5857,(R u86 Z289 86),(R u86 Z289 86)⟩,⟨Z1762,Z7150,Z1762,Z1762⟩,Z2736,Z4029⟩,⟨⟨Z591,(R Z6232 u74 74),Z591,Z591⟩,⟨Z1954,Z7491,Z1954,Z1954⟩,Z3082,Z4665⟩,⟨⟨Z1010,Z6734,Z1010,Z1010⟩,⟨(R u41 Z2191 41),(R Z7743 u118 118),(R u41 Z2191 41),(R u41 Z2191 41)⟩,Z3380,Z5357⟩,⟨⟨(R u96 Z1445 96),Z6993,(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u112 Z2432 112),Z3672,(R Z5740 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z5784,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u96 Z1561 96),(R Z7050 u74 74),(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R u113 Z2506 113),Z3769⟩,⟨⟨Z354,Z5960,Z354,Z354⟩,⟨Z1839,(R Z7218 u74 74),Z1839,Z1839⟩,(R u113 Z2930 113),Z4249⟩,⟨⟨Z749,Z6400,Z749,Z749⟩,⟨Z2021,Z7540,Z2021,Z2021⟩,(R Z3206 u118 118),Z4846⟩,⟨⟨(R u87 (R u85 Z1186 85) 87),Z6810,(R u87 (R u85 Z1186 85) 87),(R u87 (R u85 Z1186 85) 87)⟩,⟨(R u48 Z2247 48),Z7807,(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3460,Z5404⟩⟩,⟨⟨⟨Z175,Z5811,Z175,Z175⟩,⟨(R u96 Z1644 96),Z7087,(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u113 Z2605 113),Z3830⟩,⟨⟨Z478,Z6062,Z478,Z478⟩,⟨Z1870,Z7310,Z1870,Z1870⟩,Z2998,Z4505⟩,⟨⟨Z883,Z6564,Z883,Z883⟩,⟨(R u112 Z2061 112),(R Z7592 u118 118),(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R u48 (R u32 Z3280 32) 48),Z5001⟩,⟨⟨(R u89 Z1335 89),Z6893,(R u89 Z1335 89),(R u89 Z1335 89)⟩,(R Z2319 u13 13),Z3514,Z5634⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5834,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1749,Z7134,Z1749,Z1749⟩,Z2675,Z3868⟩,⟨⟨Z548,Z6148,Z548,Z548⟩,⟨(R (R Z1923 u69 69) u117 117),Z7361,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,Z3048,Z4605⟩,⟨⟨(R (R (R Z962 u3 3) u23 23) u51 51),(R Z6680 u118 118),(R (R (R Z962 u3 3) u23 23) u51 51),(R (R (R Z962 u3 3) u23 23) u51 51)⟩,⟨(R u41 Z2146 41),(R Z7624 u118 118),(R u41 Z2146 41),(R u41 Z2146 41)⟩,Z3327,Z5202⟩,⟨⟨(R u89 Z1402 89),Z6953,(R u89 Z1402 89),(R u89 Z1402 89)⟩,(R u112 Z2386 112),Z3642,Z5695⟩⟩,⟨⟨⟨(R u86 Z293 86),Z5861,(R u86 Z293 86),(R u86 Z293 86)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z7162,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,(R (R Z2759 u22 22) u50 50),Z4081⟩,⟨⟨(R u77 Z648 77),Z6270,(R u77 Z648 77),(R u77 Z648 77)⟩,⟨(R Z1971 u118 118),(R Z7496 u118 118),(R Z1971 u118 118),(R Z1971 u118 118)⟩,Z3104,Z4689⟩,⟨⟨Z1018,Z6745,Z1018,Z1018⟩,⟨(R u41 Z2203 41),Z7758,(R u41 Z2203 41),(R u41 Z2203 41)⟩,Z3395,(R Z5363 u93 93)⟩,⟨⟨(R u96 Z1452 96),Z7006,(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u112 Z2436 112),Z3701,(R Z5747 u93 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23082 ok23082)
