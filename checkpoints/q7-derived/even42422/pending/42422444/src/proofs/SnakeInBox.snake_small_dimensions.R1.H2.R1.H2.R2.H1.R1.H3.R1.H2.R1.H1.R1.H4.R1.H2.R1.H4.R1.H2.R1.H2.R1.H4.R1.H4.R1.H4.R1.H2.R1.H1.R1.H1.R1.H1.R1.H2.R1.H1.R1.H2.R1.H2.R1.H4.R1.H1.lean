import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s40049 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 3440961) (lf 1098986069003108372) (lf 286731)) (node (lf 10920724719606218145828) (lf 1144026463994478627) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 119310502125765) (lf 9372026949020989390894) (lf 119310502125765) (lf 119310502125765)) (node (lf 128108608430249) (lf 1157533967026012198) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 112710479093893) (lf 3342703) (lf 1107967979624955926) (lf 112710479093893)) (node (lf 11879702701) (lf 8043618164838932889616) (lf 11879702701) (lf 11879702701)) (node (lf 100948774286038799349235726) (lf 9371909869724328706120) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 136905641205941) (lf 7305550241306580729868) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 118209782145159) (lf 981868287690563608) (lf 891802893421166628) (lf 118209782145159)) (node (lf 16711622837) (lf 8855355975473992138780) (lf 16711622837) (lf 16711622837)) (node (lf 14564384919) (lf 882794047046451212) (lf 14564384919) (lf 14564384919)) (node (lf 68727732084829) (lf 891789699281633292) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 86441664369572614550798358) (lf 981879282806915107) (lf 909835984567877702) (lf 86441664369572614550798358)) (node (lf 1548473) (lf 9150404808059149271080) (lf 1548473) (lf 1548473)) (node (lf 8523604047) (lf 141303753916436) (lf 8523604047) (lf 8523604047)) (node (lf 3277077) (lf 9002758783581515202574) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11208351879) (lf 3342663) (lf 1108013059601661972) (lf 11208351879)) (node (lf 15637815465) (lf 1135023662652096579) (lf 15637815465) (lf 15637815465)) (node (lf 1663051) (lf 9372080995515052818484) (lf 1663051) (lf 1663051)) (node (lf 7315742795) (lf 909834887673495620) (lf 7315742795) (lf 7315742795))) (node (node (lf 43433863667727) (lf 3277175) (lf 7453232287984164061210) (lf 43433863667727)) (node (lf 1482805) (lf 8855193843688383250456) (lf 1482805) (lf 1482805)) (node (lf 7583965263) (lf 9298239989218691383372) (lf 7583965263) (lf 7583965263)) (node (lf 1684415537923153974) (lf 76974001389580) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 1269787) (lf 954848888546943004) (lf 1107975676474867748) (lf 1269787)) (node (lf 4094124085) (lf 8043537107742221467678) (lf 4094124085) (lf 4094124085)) (node (lf 5973385241) (lf 141296773791758) (lf 5973385241) (lf 5973385241)) (node (lf 8523800671) (lf 9076897039547911536652) (lf 8523800671) (lf 8523800671))) (node (node (lf 1319065) (lf 954858784151855150) (lf 9076897073632771997770) (lf 1319065)) (node (lf 11953868503918762827842) (lf 9298086847040151207976) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 1056857) (lf 1098966829831716886) (lf 1056857) (lf 1056857)) (node (lf 3244315) (lf 8560199055398266290190) (lf 3244315) (lf 3244315)))) (node (node (node (lf 11342651537) (lf 3473749) (lf 6125057705276382412822) (lf 11342651537)) (node (lf 90673421238059478307602444) (lf 1144034160575987779) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 51132458688581) (lf 9372062982216054931510) (lf 51132458688581) (lf 51132458688581)) (node (lf 7584178255) (lf 141300532609094) (lf 7584178255) (lf 7584178255))) (node (node (lf 82209907429036952849072140) (lf 3309947) (lf 9002902905366661087258) (lf 82209907429036952849072140)) (node (lf 34638307581975) (lf 6641539521041959993372) (lf 34638307581975) (lf 34638307581975)) (node (lf 16174948497) (lf 9298276019115222040654) (lf 16174948497) (lf 16174948497)) (node (lf 1144050110474928310) (lf 7453178237092054122508) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 102265185861787) (lf 837756396606275614) (lf 909818392381833254) (lf 102265185861787)) (node (lf 16980091061) (lf 9297996769550045495326) (lf 16980091061) (lf 16980091061)) (node (lf 67626206978123) (lf 909805195020738574) (lf 67626206978123) (lf 67626206978123)) (node (lf 2105585) (lf 7231799294908138962958) (lf 2105585) (lf 2105585))) (node (node (lf 99517413499013) (lf 981883680853491747) (lf 99517413499013) (lf 99517413499013)) (node (lf 1026937276696404100) (lf 9298077842039919706156) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1712289) (lf 1157552657918656538) (lf 1712289) (lf 1712289)) (node (lf 3162407) (lf 738672804676943892) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1155085) (lf 3260771) (lf 8560172038198548529174) (lf 1155085)) (node (lf 97318524477583) (lf 6862891436130552741904) (lf 97318524477583) (lf 97318524477583)) (node (lf 121509793800333) (lf 9298140900131284402234) (lf 121509793800333) (lf 121509793800333)) (node (lf 140753663492272) (lf 141302814425192) (lf 140753663492272) (lf 140753663492272))) (node (node (lf 1243039680132513813) (lf 819734301515366416) (lf 1098962979661971482) (lf 1243039680132513813)) (node (lf 1515577) (lf 9371720694350722990108) (lf 1515577) (lf 1515577)) (node (lf 14564368581) (lf 9372081028500401651824) (lf 14564368581) (lf 14564368581)) (node (lf 69827377979499) (lf 7305658327697637818380) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 846764701413228684) (lf 774711499381112872) (lf 909834884116725828) (lf 846764701413228684)) (node (lf 12819325087) (lf 9150566932148176764958) (lf 12819325087) (lf 12819325087)) (node (lf 8389369885) (lf 141296774627342) (lf 8389369885) (lf 8389369885)) (node (lf 3547567) (lf 9076491716680959082510) (lf 3547567) (lf 3547567))) (node (node (lf 127005875314855) (lf 1080966172667043898) (lf 127005875314855) (lf 127005875314855)) (node (lf 963883583378350214) (lf 9150485876150976970798) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 15638257831) (lf 1157533966891794468) (lf 15638257831) (lf 15638257831)) (node (lf 3522861) (lf 891802890870751252) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 1097860) (lf 3547567) (lf 1044943972181000212) (lf 1097860)) (node (lf 10920940896786848227364) (lf 981897974504865827) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 14027399367) (lf 9371765743541136310324) (lf 14027399367) (lf 14027399367)) (node (lf 136905372803273) (lf 91270270517286) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 918820095555379332) (lf 3482023) (lf 1107967979893473302) (lf 918820095555379332)) (node (lf 11879686313) (lf 7822347307946563190800) (lf 11879686313) (lf 11879686313)) (node (lf 122609439695047) (lf 9372026963314640552008) (lf 122609439695047) (lf 122609439695047)) (node (lf 1135043461982748884) (lf 9002650696090946486284) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 963870386017198214) (lf 1143997876691820568) (lf 8560199067492894195748) (lf 963870386017198214)) (node (lf 1531963) (lf 9298113862040845713436) (lf 1531963) (lf 1531963)) (node (lf 14967038103) (lf 1157536164304470028) (lf 14967038103) (lf 14967038103)) (node (lf 68727329366077) (lf 8560199054298754662412) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 7010483411371519295630) (lf 1116987273641484332) (lf 1098987168515063878) (lf 7010483411371519295630)) (node (lf 1515697) (lf 8855274917277769089064) (lf 1515697) (lf 1515697)) (node (lf 17114587355) (lf 738672810918182934) (lf 17114587355) (lf 17114587355)) (node (lf 3211543) (lf 7453367389375915655182) (lf 3211543) (lf 3211543)))) (node (node (node (lf 13356032135) (lf 3490121) (lf 1108019656671526932) (lf 13356032135)) (node (lf 12483674284) (lf 1080981565829988387) (lf 12483674284) (lf 12483674284)) (node (lf 99740291233317385855918146) (lf 9371846809433940754486) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 68726792478797) (lf 141300398391364) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 96217938927759) (lf 3408249) (lf 9076545766473557393434) (lf 96217938927759)) (node (lf 11363716799950966136868) (lf 9297969744653746339864) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 7583965257) (lf 9372081008709192351820) (lf 7583965257) (lf 7583965257)) (node (lf 140204444672215) (lf 7231799293808627335180) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 50029725442059) (lf 1080949679992627228) (lf 882796793678037030) (lf 50029725442059)) (node (lf 4094074925) (lf 9371720695450234617886) (lf 4094074925) (lf 4094074925)) (node (lf 14564384981) (lf 1157509776159227918) (lf 14564384981) (lf 14564384981)) (node (lf 140754603131070) (lf 738668406630416398) (lf 140754603131070) (lf 140754603131070))) (node (node (lf 1351717) (lf 981880382318731310) (lf 127551536988264) (lf 1351717)) (node (lf 117111747322053) (lf 8855401018067335692328) (lf 117111747322053) (lf 117111747322053)) (node (lf 1827033) (lf 141297311498262) (lf 1827033) (lf 1827033)) (node (lf 3490077) (lf 909805198242299918) (lf 3490077) (lf 3490077)))) (node (node (node (lf 756688309946728580) (lf 3490139) (lf 8560027923010472411158) (lf 756688309946728580)) (node (lf 11611185293) (lf 1135039055815114819) (lf 11611185293) (lf 11611185293)) (node (lf 59928820162629) (lf 9150485882748046737466) (lf 59928820162629) (lf 59928820162629)) (node (lf 8523472943) (lf 108862456676422) (lf 8523472943) (lf 8523472943))) (node (node (lf 11879456911) (lf 3539325) (lf 909811794372542490) (lf 11879456911)) (node (lf 93696104730989123407757334) (lf 7822131141761518780444) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1753300) (lf 9372026969911710318676) (lf 1753300) (lf 1753300)) (node (lf 113643749955258445145505848) (lf 9076491715581447454732) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 119859250970779) (lf 927828389891956766) (lf 1107976775717978150) (lf 119859250970779)) (node (lf 4228341815) (lf 8043699237328807100446) (lf 4228341815) (lf 4228341815)) (node (lf 14832853147) (lf 1157552657113350158) (lf 14832853147) (lf 14832853147)) (node (lf 3219847) (lf 675618016679084046) (lf 3219847) (lf 3219847))) (node (node (lf 1026919682631073957) (lf 1144013269854748707) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 12027664488512367419458) (lf 9372026947921477763116) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 194620672196642) (lf 1157559254988521498) (lf 194620672196642) (lf 194620672196642)) (node (lf 3309863) (lf 1044917583901540372) (lf 3309863) (lf 3309863)))) (node (node (node (lf 42334217707533) (lf 3211625) (lf 7453376400973216923670) (lf 42334217707533)) (node (lf 855780697969049742) (lf 9371648630159615164432) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 990906280989769868) (lf 9372080998813587701818) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 68727597867093) (lf 10805526636) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 47832447000599) (lf 981863889644052496) (lf 7453232293481722200100) (lf 47832447000599)) (node (lf 3825639465) (lf 6863008536317934354460) (lf 3825639465) (lf 3825639465)) (node (lf 16443416773) (lf 141303619682337) (lf 16443416773) (lf 16443416773)) (node (lf 68727732002875) (lf 9002758782482003574796) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 990895282853224588) (lf 981877083783626787) (lf 1044942872938086468) (lf 990895282853224588)) (node (lf 17114325175) (lf 9298239963929923944478) (lf 17114325175) (lf 17114325175)) (node (lf 14832853149) (lf 91270269943828) (lf 14832853149) (lf 14832853149)) (node (lf 3326221) (lf 7305649321597894688782) (lf 3326221) (lf 3326221))) (node (node (lf 127005875298439) (lf 1080973869248479299) (lf 127005875298439) (lf 127005875298439)) (node (lf 1646665) (lf 7822347324439237607470) (lf 1646665) (lf 1646665)) (node (lf 1108013067185733798) (lf 141298250907684) (lf 1108013067185733798) (lf 1108013067185733798)) (node (lf 3457327) (lf 882796790993436692) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 11074117765) (lf 3260741) (lf 108859839004692) (lf 11074117765)) (node (lf 128104447402149) (lf 1117005965339246659) (lf 128104447402149) (lf 128104447402149)) (node (lf 128107132035269) (lf 7822338320538517733428) (lf 128107132035269) (lf 128107132035269)) (node (lf 9150666052579048063176) (lf 1107976778603741222) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 7527046286980976582788) (lf 3228021) (lf 7453223280784909303834) (lf 7527046286980976582788)) (node (lf 16174686377) (lf 9371873810140984098832) (lf 16174686377) (lf 16174686377)) (node (lf 999913480378728646) (lf 9298086866831360507980) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 1135041811574325428) (lf 747674506507747340) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 48929945346069) (lf 774704902311346204) (lf 909817292870205476) (lf 48929945346069)) (node (lf 1414197357364871227) (lf 9150566931048665137180) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 135804116066455) (lf 141296640294924) (lf 135804116066455) (lf 135804116066455)) (node (lf 140754468896988) (lf 909804098730672140) (lf 140754468896988) (lf 140754468896988))) (node (node (lf 8191210140627843072142) (lf 1144008871808360492) (lf 1098987168917782598) (lf 8191210140627843072142)) (node (lf 2105521) (lf 8855337967672552390696) (lf 2105521) (lf 2105521)) (node (lf 14967038111) (lf 882794047717539862) (lf 14967038111) (lf 14967038111)) (node (lf 3326231) (lf 9076680867865308987406) (lf 3326231) (lf 3326231)))) (node (node (node (lf 13490135175) (lf 3244363) (lf 6125012669280108625942) (lf 13490135175)) (node (lf 1523886) (lf 1144031961552699427) (lf 1523886) (lf 1523886)) (node (lf 99740291233317385788735498) (lf 8855364996966898057270) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 68727060930605) (lf 141300398506052) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 113811198828687) (lf 3506553) (lf 8560172040397571784730) (lf 113811198828687)) (node (lf 16443187381) (lf 9371864807339775852568) (lf 16443187381) (lf 16443187381)) (node (lf 14027448521) (lf 9371909873022863589454) (lf 14027448521) (lf 14027448521)) (node (lf 140204310323415) (lf 675616917167456268) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 50031738740763) (lf 1134992876326379548) (lf 7453376409769309945894) (lf 50031738740763)) (node (lf 8389107757) (lf 7822230222052832739358) (lf 8389107757) (lf 8389107757)) (node (lf 14564368585) (lf 747675606019481614) (lf 14564368585) (lf 14564368585)) (node (lf 2105473) (lf 909805195020632078) (lf 2105473) (lf 2105473))) (node (node (lf 1315079681179164706) (lf 1135002771930857507) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 125907571875973) (lf 9298239969427482083368) (lf 125907571875973) (lf 125907571875973)) (node (lf 1810649) (lf 1157516374034399258) (lf 1810649) (lf 1810649)) (node (lf 3490079) (lf 1044913187063660558) (lf 3490079) (lf 3490079)))) (node (node (node (lf 900812294652559494) (lf 3440993) (lf 738672810448420886) (lf 900812294652559494)) (node (lf 846773498580074636) (lf 1135043453861691459) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 100344827939109294114947084) (lf 8043708259921224646714) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1648386739964330030) (lf 141300801044554) (lf 1648386739964330030) (lf 1648386739964330030))) (node (node (lf 14026940557) (lf 3539327) (lf 1044919783193903130) (lf 14026940557)) (node (lf 101717107859607) (lf 9150296715071022415900) (lf 101717107859607) (lf 101717107859607)) (node (lf 64327403610181) (lf 9298239994716249522262) (lf 64327403610181) (lf 64327403610181)) (node (lf 136905775456441) (lf 7305649320498383061004) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 51129237069845) (lf 1080950779503992862) (lf 1107976775986495526) (lf 51129237069845)) (node (lf 4228309039) (lf 8855364983772758523934) (lf 4228309039) (lf 4228309039)) (node (lf 999920078253801626) (lf 141296774512654) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3293443) (lf 6051225688587089690638) (lf 3293443) (lf 3293443))) (node (node (lf 1368103) (lf 1116992771199516707) (lf 1368103) (lf 1368103)) (node (lf 118211393167559) (lf 7896026214343152943150) (lf 118211393167559) (lf 118211393167559)) (node (lf 15638241477) (lf 141297579933722) (lf 15638241477) (lf 15638241477)) (node (lf 3424553) (lf 747682203089190932) (lf 3424553) (lf 3424553)))) (node (node (node (lf 9887797121271134789642) (lf 3244397) (lf 909809595349286934) (lf 9887797121271134789642)) (node (lf 3288719377) (lf 8855148803294062952464) (lf 3288719377) (lf 3288719377)) (node (lf 5436465227) (lf 8043708267617806041160) (lf 5436465227) (lf 5436465227)) (node (lf 1675407239156768852) (lf 141303619731572) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 1252047979033067543) (lf 1134986279256612880) (lf 9076545771971115532324) (lf 1252047979033067543)) (node (lf 8120639529) (lf 8043618171436002656284) (lf 8120639529) (lf 8120639529)) (node (lf 52232641372183) (lf 725162012774154252) (lf 52232641372183) (lf 52232641372183)) (node (lf 69827243499579) (lf 7453367388276404027404) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 52228882915351) (lf 1144006672785104936) (lf 1107993268392394820) (lf 52228882915351)) (node (lf 516153) (lf 7600842277067709333544) (lf 516153) (lf 516153)) (node (lf 16980353229) (lf 141300532297748) (lf 16980353229) (lf 16980353229)) (node (lf 3408145) (lf 9002749776382260445198) (lf 3408145) (lf 3408145))) (node (node (lf 1035927981128999046) (lf 1135017065582231619) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 57730333745223) (lf 9150512897748741242926) (lf 57730333745223) (lf 57730333745223)) (node (lf 62129453998121) (lf 1157560355171254308) (lf 62129453998121) (lf 62129453998121)) (node (lf 3408183) (lf 91266713174036) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1237127) (lf 3211591) (lf 1107996566926999572) (lf 1237127)) (node (lf 128105521160359) (lf 1144027563506122819) (lf 128105521160359) (lf 128105521160359)) (node (lf 15638012101) (lf 9298113875234985246772) (lf 15638012101) (lf 15638012101)) (node (lf 9150666052579047833768) (lf 891820483057057825) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 43433863553039) (lf 3162487) (lf 9076536759274302636058) (lf 43433863553039)) (node (lf 12483739828) (lf 6862891440528599253016) (lf 12483739828) (lf 12483739828)) (node (lf 999913480378695822) (lf 9298122895628379537484) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 69827109511223) (lf 1044912086343385100) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 12416393367) (lf 918820090991108124) (lf 1098968476817391652) (lf 12416393367)) (node (lf 1564859) (lf 9372026939125384740892) (lf 1564859) (lf 1564859)) (node (lf 8120901719) (lf 1157560353560641548) (lf 8120901719) (lf 8120901719)) (node (lf 2089087) (lf 1044912087552032780) (lf 2089087) (lf 2089087))) (node (node (lf 270361) (lf 918829986595848227) (lf 1044946172412493898) (lf 270361)) (node (lf 581699) (lf 9371864816135868874792) (lf 581699) (lf 581699)) (node (lf 778329) (lf 1044923634303172630) (lf 778329) (lf 778329)) (node (lf 3490073) (lf 891790798793261070) (lf 3490073) (lf 3490073)))) (node (node (node (lf 13490069637) (lf 3440973) (lf 693636813235109910) (lf 13490069637)) (node (lf 59927477723173) (lf 1117012562409111587) (lf 59927477723173) (lf 59927477723173)) (node (lf 14631403723) (lf 8855401025763917086774) (lf 14631403723) (lf 14631403723)) (node (lf 13429788193594314407980) (lf 1157536168196784198) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 927837191354318991) (lf 3195259) (lf 882790197547794458) (lf 927837191354318991)) (node (lf 134702859460773) (lf 9372026936926361485336) (lf 134702859460773) (lf 134702859460773)) (node (lf 16174948557) (lf 9371927887421373104206) (lf 16174948557) (lf 16174948557)) (node (lf 1144050661371723990) (lf 6051225687487578062860) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 10404369013426501148682) (lf 783713199668355102) (lf 8560199068592405823526) (lf 10404369013426501148682)) (node (lf 12685107357) (lf 9371765731446508404766) (lf 12685107357) (lf 12685107357)) (node (lf 14564270233) (lf 882794047180668942) (lf 14564270233) (lf 14564270233)) (node (lf 1056881) (lf 1107963581577723918) (lf 1056881) (lf 1056881))) (node (node (lf 125905692598437) (lf 900818886352863267) (lf 125905692598437) (lf 125905692598437)) (node (lf 125908377182341) (lf 9371765739143089799212) (lf 125908377182341) (lf 125908377182341)) (node (lf 1777873) (lf 909811792090505242) (lf 1777873) (lf 1777873)) (node (lf 3227941) (lf 9076897040647423164430) (lf 3227941) (lf 3227941)))) (node (node (node (lf 5033271307) (lf 3539297) (lf 9076545764274534137878) (lf 5033271307)) (node (lf 4228243471) (lf 7600743184681767469072) (lf 4228243471) (lf 4228243471)) (node (lf 121509793849541) (lf 8043735281518988918842) (lf 121509793849541) (lf 121509793849541)) (node (lf 7584194609) (lf 141302814310504) (lf 7584194609) (lf 7584194609))) (node (node (lf 46731190542357) (lf 774698303698001936) (lf 1098962979259252762) (lf 46731190542357)) (node (lf 16577388711) (lf 9371702679952213475356) (lf 16577388711) (lf 16577388711)) (node (lf 64327135043605) (lf 9372026973210245202010) (lf 64327135043605) (lf 64327135043605)) (node (lf 9445854497302812360920) (lf 9002749775282748817420) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 85837127663781805736280084) (lf 1134993975837745182) (lf 9002902928456405270596) (lf 85837127663781805736280084)) (node (lf 8523341871) (lf 8043735266125826129950) (lf 8523341871) (lf 8523341871)) (node (lf 8389369941) (lf 1157560353694859278) (lf 8389369941) (lf 8389369941)) (node (lf 3416479) (lf 7453178238191565750286) (lf 3416479) (lf 3416479))) (node (node (lf 1324087979945549858) (lf 1144014369366499382) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 118211393151111) (lf 9297996778346138517550) (lf 118211393151111) (lf 118211393151111)) (node (lf 15369543845) (lf 1157516374705487908) (lf 15369543845) (lf 15369543845)) (node (lf 3375405) (lf 1098962979258581012) (lf 3375405) (lf 3375405)))) (node (node (node (lf 95118293082253) (lf 3244399) (lf 9003056025554968707094) (lf 95118293082253)) (node (lf 7583703085) (lf 9371729694952907980816) (lf 7583703085) (lf 7583703085)) (node (lf 6375989323) (lf 9371873840927309676616) (lf 6375989323) (lf 6375989323)) (node (lf 13724936103172250435636) (lf 5682236762817187397644) (lf 13724936103172250435636) (lf 13724936103172250435636))) (node (node (lf 118207768879239) (lf 774702703288090648) (lf 9076680879959936892964) (lf 118207768879239)) (node (lf 12416639129) (lf 9371783744745506291740) (lf 12416639129) (lf 12416639129)) (node (lf 12617996333166656798742) (lf 1157515273583230988) (lf 12617996333166656798742) (lf 12617996333166656798742)) (node (lf 13946297033705294348346) (lf 9076680866765797359628) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 34636696838159) (lf 918828887084392492) (lf 8560199086184591867974) (lf 34636696838159)) (node (lf 1564857) (lf 9297942731852075089960) (lf 1564857) (lf 1564857)) (node (lf 6376087583) (lf 10805411860) (lf 6376087583) (lf 6376087583)) (node (lf 3522833) (lf 7305658328797149446158) (lf 3522833) (lf 3522833))) (node (node (lf 31338833174565) (lf 1080976068271767619) (lf 31338833174565) (lf 31338833174565)) (node (lf 12101532530700077023300) (lf 9150548926545760272430) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 1621357445551554600) (lf 141298251022372) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3391803) (lf 891820483057057812) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 548875) (lf 3473729) (lf 1107993268392067092) (lf 548875)) (node (lf 89464347826477860678582308) (lf 1144026463994478659) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 128106595147973) (lf 9298276001523035996206) (lf 128106595147973) (lf 128106595147973)) (node (lf 136904835899593) (lf 1157536166049300518) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 112711552835717) (lf 3408241) (lf 82471560249366) (lf 112711552835717)) (node (lf 11879702697) (lf 7600959357463881646096) (lf 11879702697) (lf 11879702697)) (node (lf 114912858300615) (lf 8855419050058031251528) (lf 114912858300615) (lf 114912858300615)) (node (lf 136905641074869) (lf 7453124193896525578252) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 819742003801809030) (lf 1080947480969371672) (lf 9002902910864219226148) (lf 819742003801809030)) (node (lf 12416524441) (lf 9371864809538799108124) (lf 12416524441) (lf 12416524441)) (node (lf 119311441649815) (lf 1157532865769537548) (lf 119311441649815) (lf 119311441649815)) (node (lf 68727732084797) (lf 9002902897670079692812) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 86441664369572614550765582) (lf 981879282807103532) (lf 1044943972449714246) (lf 86441664369572614550765582)) (node (lf 1548465) (lf 9371765736944066543656) (lf 1548465) (lf 1548465)) (node (lf 8523603999) (lf 10805526548) (lf 8523603999) (lf 8523603999)) (node (lf 3293461) (lf 9076545759876487626766) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13355835527) (lf 3375433) (lf 127551536955412) (lf 13355835527)) (node (lf 15637881001) (lf 1144030862041055267) (lf 15637881001) (lf 15637881001)) (node (lf 58829174317131) (lf 8043618185729653817398) (lf 58829174317131) (lf 58829174317131)) (node (lf 1007723) (lf 1157536168062566468) (lf 1007723) (lf 1007723))) (node (node (lf 9961593097067841052682) (lf 3309943) (lf 8560036932408750424090) (lf 9961593097067841052682)) (node (lf 64325255864357) (lf 7600842268271616311320) (lf 64325255864357) (lf 64325255864357)) (node (lf 5436465169) (lf 9372026965513663807564) (lf 5436465169) (lf 5436465169)) (node (lf 1684412239320891446) (lf 5682272791614206427148) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 32437673631771) (lf 963856087936163868) (lf 7305793449980110340134) (lf 32437673631771)) (node (lf 4094124077) (lf 8855193846986918133790) (lf 4094124077) (lf 4094124077)) (node (lf 8120901705) (lf 725162012908371982) (lf 8120901705) (lf 8120901705)) (node (lf 8523800639) (lf 1098955283080577036) (lf 8523800639) (lf 8523800639))) (node (node (lf 1319057) (lf 963865983540641827) (lf 1098989367941038154) (lf 1319057)) (node (lf 1459208065542299714) (lf 9371873823335123632168) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 729121) (lf 1157559254720086038) (lf 729121) (lf 729121)) (node (lf 3277083) (lf 909805197302775822) (lf 3277083) (lf 3277083)))) (node (node (node (lf 13490135185) (lf 3359063) (lf 7231862349700968775702) (lf 13490135185)) (node (lf 11879686309) (lf 1117024657037197347) (lf 11879686309) (lf 11879686309)) (node (lf 59928551710789) (lf 9372080996614564446262) (lf 59928551710789) (lf 59928551710789)) (node (lf 8523751503) (lf 1157559257941311558) (lf 8523751503) (lf 8523751503))) (node (node (lf 10035389090458612408334) (lf 3391869) (lf 9076689881661633511450) (lf 10035389090458612408334)) (node (lf 65424633159703) (lf 6715326497336932417564) (lf 65424633159703) (lf 65424633159703)) (node (lf 14698602709) (lf 9372062995410194464846) (lf 14698602709) (lf 14698602709)) (node (lf 2039929) (lf 8559982881516640485388) (lf 2039929) (lf 2039929))) (node (node (lf 119857371906203) (lf 918821190502735902) (lf 1044926380263669798) (lf 119857371906203)) (node (lf 12684992669) (lf 9371783745845017919518) (lf 12684992669) (lf 12684992669)) (node (lf 67626072629275) (lf 909815644944941070) (lf 67626072629275) (lf 67626072629275)) (node (lf 3162371) (lf 7305586271203111387150) (lf 3162371) (lf 3162371))) (node (node (lf 125906229502117) (lf 1080962874132160564) (lf 125906229502117) (lf 125906229502117)) (node (lf 1026937276964839556) (lf 9371864818334892130348) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 9445732885817342951584) (lf 88521021685786) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3211559) (lf 882787994900283412) (lf 3211559) (lf 3211559)))) (node (node (node (lf 15944059559947) (lf 3309923) (lf 882787997585014806) (lf 15944059559947)) (node (lf 12819226791) (lf 7600761199080276983824) (lf 12819226791) (lf 12819226791)) (node (lf 990906280989769924) (lf 9371927876426256826426) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 140753663295664) (lf 141303619682412) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 1237015) (lf 918813493921341456) (lf 1107970178916728858) (lf 1237015)) (node (lf 3825655849) (lf 7600842270470639566876) (lf 3825655849) (lf 3825655849)) (node (lf 16443449557) (lf 9372081032898448162936) (lf 16443449557) (lf 16443449557)) (node (lf 69827377979483) (lf 7453232280287582666764) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 990879889489084556) (lf 783718698635870248) (lf 9002920942854914785348) (lf 990879889489084556)) (node (lf 17114325179) (lf 9298140884738121613342) (lf 17114325179) (lf 17114325179)) (node (lf 14832853205) (lf 88520752545812) (lf 14832853205) (lf 14832853205)) (node (lf 3383707) (lf 693632416128122894) (lf 3383707) (lf 3383707))) (node (node (lf 127004935774343) (lf 1135009369000796218) (lf 127004935774343) (lf 127004935774343)) (node (lf 1035941177416278150) (lf 8855355985369596788782) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 16577781959) (lf 1157536165915082788) (lf 16577781959) (lf 16577781959)) (node (lf 3359023) (lf 909817289648668692) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1155205) (lf 3178821) (lf 108858899480596) (lf 1155205)) (node (lf 97318121824421) (lf 981897974504865859) (lf 97318121824421) (lf 97318121824421)) (node (lf 128107668906183) (lf 8043618184630142189620) (lf 128107668906183) (lf 128107668906183)) (node (lf 136905372803241) (lf 141298385125414) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 918828891648401540) (lf 3506545) (lf 6125057707475405668378) (lf 918828891648401540)) (node (lf 11879686289) (lf 7896134284241535614992) (lf 11879686289) (lf 11879686289)) (node (lf 113813078204559) (lf 9372062992111659581512) (lf 113813078204559) (lf 113813078204559)) (node (lf 1135043461982748852) (lf 9076437672385918910476) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 963870386419851398) (lf 1143997876692082712) (lf 909817291930681380) (lf 963870386419851398)) (node (lf 67624059232283) (lf 9298122869240100470812) (lf 67624059232283) (lf 67624059232283)) (node (lf 16577650887) (lf 1044923633632083980) (lf 16577650887) (lf 16577650887)) (node (lf 114852675792889672658288700) (lf 909804097791148044) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 8191075032088930599054) (lf 1135001672419213347) (lf 1107994367904022598) (lf 8191075032088930599054)) (node (lf 1515681) (lf 9150422822457658785832) (lf 1515681) (lf 1515681)) (node (lf 14967070879) (lf 1157515274254319638) (lf 14967070879) (lf 14967070879)) (node (lf 3227927) (lf 8560172033800502018062) (lf 3227927) (lf 3227927)))) (node (node (node (lf 11342585991) (lf 3539273) (lf 134148606820372) (lf 11342585991)) (node (lf 12483674284) (lf 1080981565829988419) (lf 12483674284) (lf 12483674284)) (node (lf 99739700883462732043010058) (lf 9298077847537477845046) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 68726792478765) (lf 1157559257807093828) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 113811198713999) (lf 3424633) (lf 747682208726433818) (lf 113811198713999)) (node (lf 11363716799950966136852) (lf 9371765728147973521432) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 5436416017) (lf 8855401038958056620110) (lf 5436416017) (lf 5436416017)) (node (lf 140204444672183) (lf 7305586270103599759372) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 50031738724379) (lf 1116978477548199964) (lf 9002893904764476096550) (lf 50031738724379)) (node (lf 4094074909) (lf 7600842271570151194654) (lf 4094074909) (lf 4094074909)) (node (lf 14564384969) (lf 738668406630522894) (lf 14564384969) (lf 14564384969)) (node (lf 1153061708849987774) (lf 747675606019375118) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 29140078370853) (lf 1080959575597105187) (lf 134148606820460) (lf 29140078370853)) (node (lf 125907840344261) (lf 9150548923247225389096) (lf 125907840344261) (lf 125907840344261)) (node (lf 1827025) (lf 738678859909857306) (lf 1827025) (lf 1827025)) (node (lf 3359007) (lf 1044913186124136462) (lf 3359007) (lf 3359007)))) (node (node (node (lf 900803498022584452) (lf 3318163) (lf 738672809508896790) (lf 900803498022584452)) (node (lf 12684992653) (lf 1144046255204073507) (lf 12684992653) (lf 12684992653)) (node (lf 59929625468997) (lf 8043699252721969889338) (lf 59929625468997) (lf 59929625468997)) (node (lf 1648386740367212622) (lf 141300532723782) (lf 1648386740367212622) (lf 1648386740367212622))) (node (node (lf 14026940559) (lf 3359103) (lf 9002920919765170602010) (lf 14026940559)) (node (lf 12416639143) (lf 7895918118056491204636) (lf 12416639143) (lf 12416639143)) (node (lf 1786068) (lf 9372062998708729348180) (lf 1786068) (lf 1786068)) (node (lf 113643749955257345633878072) (lf 693631316616495116) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1286173) (lf 954849988058832926) (lf 91267653271590) (lf 1286173)) (node (lf 4228341807) (lf 9298077834343338311710) (lf 4228341807) (lf 4228341807)) (node (lf 14967070923) (lf 78072573599758) (lf 14967070923) (lf 14967070923)) (node (lf 3227907) (lf 9002686725987477143566) (lf 3227907) (lf 3227907))) (node (node (lf 1026915284316102788) (lf 1144013269854871604) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 1468216364308684866) (lf 9372080991117006307372) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 1892581) (lf 1107974029354909722) (lf 1892581) (lf 1892581)) (node (lf 3326247) (lf 1098960780235292692) (lf 3326247) (lf 3326247)))) (node (node (node (lf 42334217805837) (lf 3342697) (lf 9076689879462610255894) (lf 42334217805837)) (node (lf 1450033) (lf 6198817656675055681552) (lf 1450033) (lf 1450033)) (node (lf 990904631520952460) (lf 8855355999663247949896) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 68727597867061) (lf 17247977580) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 47832447049751) (lf 1080943082922598416) (lf 8560036937906308562980) (lf 47832447049751)) (node (lf 3825639449) (lf 7896026204447548293148) (lf 3825639449) (lf 3825639449)) (node (lf 1098999269854716100) (lf 17247977505) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 68727731871803) (lf 9076545758776975998988) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 1302559) (lf 1080956277062393896) (lf 9076843027138708570180) (lf 1302559)) (node (lf 12819226783) (lf 9372026940224896368670) (lf 12819226783) (lf 12819226783)) (node (lf 14832804045) (lf 141298384551956) (lf 14832804045) (lf 14832804045)) (node (lf 3211535) (lf 7453223274187839537166) (lf 3211535) (lf 3211535))) (node (node (lf 819750800968704134) (lf 1117002666804314147) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 44535120453701) (lf 7896134300734210031662) (lf 44535120453701) (lf 44535120453701)) (node (lf 1908841) (lf 1098968479837356068) (lf 1908841) (lf 1908841)) (node (lf 3506479) (lf 891803990382395412) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 13221601413) (lf 3293509) (lf 1044946171204288532) (lf 13221601413)) (node (lf 11879653543) (lf 1135020364117164067) (lf 11879653543) (lf 11879653543)) (node (lf 14027399365) (lf 8855355988668131672116) (lf 14027399365) (lf 14027399365)) (node (lf 9150666052579048063144) (lf 1157560355305472038) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 1171471) (lf 3277173) (lf 8560027925209495666714) (lf 1171471)) (node (lf 16174686353) (lf 9372026932528314974224) (lf 16174686353) (lf 16174686353)) (node (lf 8191291231262545068174) (lf 9371873843126332932172) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9298276040562678857908) (lf 882782497342128140) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 84628054252200188107210772) (lf 783712100156727324) (lf 1044925280752042020) (lf 84628054252200188107210772)) (node (lf 1548475) (lf 9298140883638609985564) (lf 1548475) (lf 1548475)) (node (lf 9076798002144061472918) (lf 1098966829160628236) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 140754468896956) (lf 1044912086612508684) (lf 140754468896956) (lf 140754468896956))) (node (node (lf 1318945) (lf 810743594935025710) (lf 1044946171472969802) (lf 1318945)) (node (lf 2105505) (lf 9371846801737359360040) (lf 2105505) (lf 2105505)) (node (lf 17114587343) (lf 891801246972297238) (lf 17114587343) (lf 17114587343)) (node (lf 3408153) (lf 882783600478027790) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13490266247) (lf 3293515) (lf 7231817313704694988822) (lf 13490266247)) (node (lf 1417261) (lf 1144031961552699459) (lf 1417261) (lf 1417261)) (node (lf 120410416455883) (lf 9150512902146787754038) (lf 120410416455883) (lf 120410416455883)) (node (lf 62129722466349) (lf 909835981346619425) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 783713206245908614) (lf 3539321) (lf 882790196608270362) (lf 783713206245908614)) (node (lf 12685058213) (lf 9150539907251877609496) (lf 12685058213) (lf 12685058213)) (node (lf 16174948559) (lf 8855419053356566134862) (lf 16174948559) (lf 16174948559)) (node (lf 140204310323383) (lf 9002686724887965515788) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 10404224882845128286218) (lf 1144000075715076124) (lf 891803992932794406) (lf 10404224882845128286218)) (node (lf 8389107741) (lf 8043591150937750011934) (lf 8389107741) (lf 8389107741)) (node (lf 16711885013) (lf 747686058359308302) (lf 16711885013) (lf 16711885013)) (node (lf 1056895) (lf 1044913185855012878) (lf 1056895) (lf 1056895))) (node (node (lf 1315079681447600162) (lf 1135002771931029550) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 125908377247941) (lf 9372026945722454507560) (lf 125908377247941) (lf 125908377247941)) (node (lf 1810641) (lf 882794047985975322) (lf 1810641) (lf 1810641)) (node (lf 3522847) (lf 1098956382189486094) (lf 3522847) (lf 3522847)))) (node (node (node (lf 900812294652559492) (lf 3473761) (lf 7453232285785140805654) (lf 900812294652559492)) (node (lf 1433647) (lf 1144050653250650147) (lf 1433647) (lf 1433647)) (node (lf 100344827939109294114897932) (lf 8855364999165921312826) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1974385) (lf 1157559258209747018) (lf 1974385) (lf 1974385))) (node (node (lf 14027202705) (lf 702640711203520528) (lf 9003056027753991962650) (lf 14027202705)) (node (lf 12819292327) (lf 9297870667660967264284) (lf 12819292327) (lf 12819292327)) (node (lf 48933972254741) (lf 9372026971011221946454) (lf 48933972254741) (lf 48933972254741)) (node (lf 136905775325369) (lf 7453223273088327909388) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 33537051025421) (lf 1080950779504255006) (lf 7453376426261984362564) (lf 33537051025421)) (node (lf 4228309023) (lf 9150512888952648220702) (lf 4228309023) (lf 4228309023)) (node (lf 1810525) (lf 1098966829294845966) (lf 1810525) (lf 1810525)) (node (lf 3318163) (lf 6125012664882062114830) (lf 3318163) (lf 3318163))) (node (node (lf 30239724216359) (lf 1135007169977434147) (lf 30239724216359) (lf 30239724216359)) (node (lf 127007486189767) (lf 9150404811357684154414) (lf 127007486189767) (lf 127007486189767)) (node (lf 15638241445) (lf 747687700647411745) (lf 15638241445) (lf 15638241445)) (node (lf 3457321) (lf 891797393312530452) (lf 3457321) (lf 3457321)))) (node (node (node (lf 86321394720901) (lf 3309933) (lf 9076707893861119770646) (lf 86321394720901)) (node (lf 7583703087) (lf 8043555114444149587984) (lf 7583703087) (lf 7583703087)) (node (lf 5436465223) (lf 8855365006862502707272) (lf 5436465223) (lf 5436465223)) (node (lf 1675407239156768820) (lf 135250735743094) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 1252047979033116695) (lf 1143993478645309456) (lf 747687706284572708) (lf 1252047979033116695)) (node (lf 8120639513) (lf 8855274910680699322396) (lf 8120639513) (lf 8120639513)) (node (lf 65427317907479) (lf 1157507577001721868) (lf 65427317907479) (lf 65427317907479)) (node (lf 67627146502203) (lf 8560172032700990390284) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 34636696870927) (lf 783720897659125804) (lf 107760327688260) (lf 34636696870927)) (node (lf 516145) (lf 8043564134837543878696) (lf 516145) (lf 516145)) (node (lf 14832738461) (lf 141300800765972) (lf 14832738461) (lf 14832738461)) (node (lf 3440913) (lf 9076536752677232869390) (lf 3440913) (lf 3440913))) (node (node (lf 1035927981531652230) (lf 1144024264971190339) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 57730333745221) (lf 9298086850338686091310) (lf 57730333745221) (lf 57730333745221)) (node (lf 66527500509225) (lf 90168141053985) (lf 66527500509225) (lf 66527500509225)) (node (lf 3424567) (lf 1098969576328445972) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1368199) (lf 3227975) (lf 111058862293012) (lf 1368199)) (node (lf 15637749927) (lf 1080980466318344259) (lf 15637749927) (lf 15637749927)) (node (lf 15638077641) (lf 9371900851529957670964) (lf 15638077641) (lf 15638077641)) (node (lf 9150666052578913616040) (lf 891820489163980868) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 25840603750411) (lf 3211639) (lf 738675009471676442) (lf 25840603750411)) (node (lf 1491124) (lf 8043483061248158040088) (lf 1491124) (lf 1491124)) (node (lf 999912930287337614) (lf 9371909871923351961676) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 66528440148023) (lf 76973061865484) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 14563877015) (lf 918820090991370268) (lf 1107975676206350372) (lf 14563877015)) (node (lf 12819325083) (lf 9298275991627431346204) (lf 12819325083) (lf 12819325083)) (node (lf 5973401625) (lf 88520082276364) (lf 5973401625) (lf 5973401625)) (node (lf 8523833463) (lf 1098955282677858316) (lf 8523833463) (lf 8523833463))) (node (node (lf 270353) (lf 918829986596020270) (lf 1098989367538319434) (lf 270353)) (node (lf 614467) (lf 7896134297435675148328) (lf 614467) (lf 614467)) (node (lf 761945) (lf 1157552657650221078) (lf 761945) (lf 761945)) (node (lf 3522841) (lf 9002902898769591320590) (lf 3522841) (lf 3522841)))) (node (node (node (lf 11342651525) (lf 3539277) (lf 9002704744784033169430) (lf 11342651525)) (node (lf 59926403915789) (lf 1135026961187029027) (lf 59926403915789) (lf 59926403915789)) (node (lf 14631420107) (lf 9371909859828724056118) (lf 14631420107) (lf 14631420107)) (node (lf 13429734148749316948012) (lf 1157552660871446598) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 927837191354310790) (lf 3219847) (lf 7453376403172240179226) (lf 927837191354310790)) (node (lf 1098981675520925860) (lf 9372080980121890029592) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 14027432081) (lf 9150666037728258162766) (lf 14027432081) (lf 14027432081)) (node (lf 1144050661371723958) (lf 6125012663782550487052) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 120407194837147) (lf 783713201077731358) (lf 909818391442309158) (lf 120407194837147)) (node (lf 16980091067) (lf 8043618172535514284062) (lf 16980091067) (lf 16980091067)) (node (lf 16711884953) (lf 1157532865903755278) (lf 16711884953) (lf 16711884953)) (node (lf 2105599) (lf 78073513017358) (lf 2105599) (lf 2105599))) (node (node (lf 99517145063557) (lf 918833285130780707) (lf 99517145063557) (lf 99517145063557)) (node (lf 1026937276964864197) (lf 8043618180232095678508) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 2105561) (lf 909815645750247450) (lf 2105561) (lf 2105561)) (node (lf 3260709) (lf 1098956382592204814) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1812062219) (lf 3162467) (lf 747680009703178262) (lf 1812062219)) (node (lf 11142112670088899641358) (lf 7822104113566684741648) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 112713566560397) (lf 8043744288718243676218) (lf 112713566560397) (lf 112713566560397)) (node (lf 111225898279994892218925104) (lf 1157559260223012968) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 46732801155093) (lf 783705503086960656) (lf 1107970178648211482) (lf 46732801155093)) (node (lf 16577388695) (lf 6862963500321660567580) (lf 16577388695) (lf 16577388695)) (node (lf 12544308438262711230532) (lf 9372081016405773746266) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 9445854497302812229816) (lf 9076536751577721241612) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 85837127663781805736280076) (lf 1134993975838007326) (lf 9076689904751377694788) (lf 85837127663781805736280076)) (node (lf 8523341855) (lf 8043744273325080887326) (lf 8523341855) (lf 8523341855)) (node (lf 6241820701) (lf 78073513123854) (lf 6241820701) (lf 6241820701)) (node (lf 3449251) (lf 8559982882616152113166) (lf 3449251) (lf 3449251))) (node (node (lf 1324087980348203042) (lf 927843783054745658) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 127007486173319) (lf 9371783754641110941742) (lf 127007486173319) (lf 127007486173319)) (node (lf 1099005867796758692) (lf 882795697723179044) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3391789) (lf 1107970178647539732) (lf 3391789) (lf 3391789)))) (node (node (node (lf 112710479126669) (lf 3260783) (lf 9076843001849941131286) (lf 112710479126669)) (node (lf 3288670225) (lf 7822230214356251344912) (lf 3288670225) (lf 3288670225)) (node (lf 5302214671) (lf 9298113886230101524552) (lf 5302214671) (lf 5302214671)) (node (lf 139104933028053) (lf 6051171644292049518604) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 118209782161559) (lf 783709902542848024) (lf 882795695105933348) (lf 118209782161559)) (node (lf 16711622839) (lf 9371846795140289593372) (lf 16711622839) (lf 16711622839)) (node (lf 12618104422856315822102) (lf 747674506507853836) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 13946306040904549089338) (lf 882782500966400012) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 52228882882575) (lf 927836086473162787) (lf 909835983628353606) (lf 52228882882575)) (node (lf 1564849) (lf 9371729708147047514152) (lf 1564849) (lf 1564849)) (node (lf 6376054863) (lf 17247862804) (lf 6376054863) (lf 6376054863)) (node (lf 3178773) (lf 7453232281387094294542) (lf 3178773) (lf 3178773))) (node (node (lf 57727112241189) (lf 1117004865827602467) (lf 57727112241189) (lf 57727112241189)) (node (lf 12101532535098593321030) (lf 9371909855430677545006) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 1621361843598065704) (lf 882796797234806822) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3350935) (lf 909834881834975252) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 141841429446666) (lf 3506497) (lf 107760327360532) (lf 141841429446666)) (node (lf 10920940892388331929636) (lf 963883575726948387) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 13490512069) (lf 9372062977818008420398) (lf 13490512069) (lf 13490512069)) (node (lf 136904835899561) (lf 1044926383820439590) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 112711552966797) (lf 3441009) (lf 9076897045045469675542) (lf 112711552966797)) (node (lf 11879702673) (lf 9298077826646756917264) (lf 11879702673) (lf 11879702673)) (node (lf 114912858300559) (lf 9150666034429723279432) (lf 114912858300559) (lf 114912858300559)) (node (lf 139104664330421) (lf 8559928838321111941132) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 963857191877664902) (lf 1134990677302861848) (lf 9076689887159191650340) (lf 963857191877664902)) (node (lf 16711622825) (lf 9298086840443081441308) (lf 16711622825) (lf 16711622825)) (node (lf 14967038151) (lf 891801246301208588) (lf 14967038151) (lf 14967038151)) (node (lf 68727732019293) (lf 9076689873965052117004) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 87421577519247) (lf 1080958476085461027) (lf 9003056051943247773766) (lf 87421577519247)) (node (lf 1548449) (lf 7379535391378320605224) (lf 1548449) (lf 1548449)) (node (lf 14967070935) (lf 725164212468531222) (lf 14967070935) (lf 14967070935)) (node (lf 3326229) (lf 747675611656667150) (lf 3326229) (lf 3326229)))) (node (node (node (lf 11208417415) (lf 3424585) (lf 134148204101652) (lf 11208417415)) (node (lf 8560118009301034123428) (lf 1144030862041055299) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 43435877294091) (lf 8855337975369133785142) (lf 43435877294091) (lf 43435877294091)) (node (lf 876619) (lf 1157552660737228868) (lf 876619) (lf 876619))) (node (node (lf 9961593105863934074890) (lf 3342711) (lf 747682207786909722) (lf 9961593105863934074890)) (node (lf 64324987297813) (lf 7822230218754297856024) (lf 64324987297813) (lf 64324987297813)) (node (lf 5436448841) (lf 9298276018015710412876) (lf 5436448841) (lf 5436448841)) (node (lf 1684415537855774774) (lf 6051207673089068548108) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 50029859676187) (lf 981870486713819164) (lf 7453367402570055188518) (lf 50029859676187)) (node (lf 4094124061) (lf 6862963501421172195358) (lf 4094124061) (lf 4094124061)) (node (lf 5973286937) (lf 1157507577135939598) (lf 5973286937) (lf 5973286937)) (node (lf 115457138711704186634616894) (lf 675618010907705358) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 303139) (lf 963865983540813870) (lf 1107996567195795530) (lf 303139)) (node (lf 1459212463588810818) (lf 8855392010868080934952) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 106390194915959185433296928) (lf 1157560354231730198) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3293467) (lf 9002920913168100835342) (lf 3293467) (lf 3293467)))) (node (node (node (lf 13490266257) (lf 3424599) (lf 7305649325995941199894) (lf 13490266257)) (node (lf 11879686285) (lf 1117024657037197379) (lf 11879686285) (lf 11879686285)) (node (lf 42336231399437) (lf 8043681238323460374586) (lf 42336231399437) (lf 42336231399437)) (node (lf 8523751471) (lf 1107994370789785670) (lf 8523751471) (lf 8523751471))) (node (node (lf 10035389090458612408332) (lf 3416479) (lf 891797396802551834) (lf 10035389090458612408332)) (node (lf 11437260579666835849238) (lf 6862900449926877265948) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 14631485652) (lf 9372081009808703979598) (lf 14631485652) (lf 14631485652)) (node (lf 66528440393833) (lf 693631315676971020) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 981886983952629915) (lf 918821190502998046) (lf 1044926381203193894) (lf 981886983952629915)) (node (lf 16980091053) (lf 7600959365160463040542) (lf 16980091053) (lf 16980091053)) (node (lf 12765696389844770185290) (lf 909805198712061966) (lf 12765696389844770185290) (lf 12765696389844770185290)) (node (lf 3187075) (lf 7453160223793056235534) (lf 3187075) (lf 3187075))) (node (node (lf 125905692565637) (lf 1135006070465789987) (lf 125905692565637) (lf 125905692565637)) (node (lf 1630279) (lf 9150666019036560490540) (lf 1630279) (lf 1630279)) (node (lf 876611) (lf 141297579819034) (lf 876611) (lf 876611)) (node (lf 3227943) (lf 891795194289242132) (lf 3227943) (lf 3227943)))) (node (node (node (lf 24740957921293) (lf 3342691) (lf 9076680872263355498518) (lf 24740957921293)) (node (lf 11745419407) (lf 7822122127965194256400) (lf 11745419407) (lf 11745419407)) (node (lf 8117504253868195217548) (lf 9150666026733141884986) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1153054011328954544) (lf 135250735710316) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 30238650343447) (lf 927820693310300176) (lf 7231871364596804927524) (lf 30238650343447)) (node (lf 3825655833) (lf 9150395794262824747036) (lf 3825655833) (lf 3825655833)) (node (lf 14832804037) (lf 141300800765985) (lf 14832804037) (lf 14832804037)) (node (lf 69827377979451) (lf 8560036924712169029644) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 990895282853224602) (lf 900812289283219496) (lf 9076707919149887209540) (lf 990895282853224602)) (node (lf 12819292335) (lf 9371927861033094037534) (lf 12819292335) (lf 12819292335)) (node (lf 14832853197) (lf 141297579147284) (lf 14832853197) (lf 14832853197)) (node (lf 3178765) (lf 6125057700878335901710) (lf 3178765) (lf 3178765))) (node (node (lf 100617059360903) (lf 927851479636181059) (lf 100617059360903) (lf 100617059360903)) (node (lf 1035945575462789254) (lf 9298077843139431333934) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 16577781927) (lf 1157552658589745188) (lf 16577781927) (lf 16577781927)) (node (lf 3408175) (lf 1107975676205760532) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1351813) (lf 3195205) (lf 1098987168514752532) (lf 1351813)) (node (lf 101716168335525) (lf 1080977167783411747) (lf 101716168335525) (lf 101716168335525)) (node (lf 14564270279) (lf 8855337974269622157364) (lf 14564270279) (lf 14564270279)) (node (lf 132506789159081) (lf 1098969579348983846) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 918828892453732493) (lf 3539313) (lf 7231862351899992031258) (lf 918828892453732493)) (node (lf 16174686381) (lf 8855364976076177129488) (lf 16174686381) (lf 16174686381)) (node (lf 122609439694991) (lf 9372081006510169096264) (lf 122609439694991) (lf 122609439694991)) (node (lf 1135043461982617780) (lf 639588121087950860) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 1253401) (lf 711654505380560924) (lf 9002920925262728740900) (lf 1253401)) (node (lf 67624193450011) (lf 9371909845535072895004) (lf 67624193450011) (lf 67624193450011)) (node (lf 14430036119) (lf 1157552656979132428) (lf 14430036119) (lf 14430036119)) (node (lf 114852675792889672121417788) (lf 9002920912068589207564) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 8191210140627843104918) (lf 1135001672419401772) (lf 108859839316038) (lf 8191210140627843104918)) (node (lf 2105529) (lf 7600959370658021179432) (lf 2105529) (lf 2105529)) (node (lf 14967038159) (lf 747686058896179222) (lf 14967038159) (lf 14967038159)) (node (lf 3277079) (lf 882783599538503694) (lf 3277079) (lf 3277079)))) (node (node (node (lf 13490069639) (lf 3162443) (lf 135248118464532) (lf 13490069639)) (node (lf 1425580) (lf 1117010363385823267) (lf 1425580) (lf 1425580)) (node (lf 99740291179273090748661770) (lf 9371864823832450269238) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 59930564993069) (lf 1157560357318737988) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 96217938911367) (lf 3449251) (lf 7305793443383040573466) (lf 96217938911367)) (node (lf 93091568025198314593222676) (lf 8043618169236979400728) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 7583965201) (lf 9150548944137946316878) (lf 7583965201) (lf 7583965201)) (node (lf 136905775440087) (lf 7453160222693544607756) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 32437673615371) (lf 1116978477548462108) (lf 9076680881059448520742) (lf 32437673615371)) (node (lf 8389107765) (lf 8855220868584682405918) (lf 8389107765) (lf 8389107765)) (node (lf 16711885015) (lf 738678859104550926) (lf 16711885015) (lf 16711885015)) (node (lf 140754602934462) (lf 882783596853755918) (lf 140754602934462) (lf 140754602934462))) (node (node (lf 10773132750418941878306) (lf 1080959575597277230) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 112713432342661) (lf 8855419032465845207080) (lf 112713432342661) (lf 112713432342661)) (node (lf 2105567) (lf 738675009941438490) (lf 2105567) (lf 2105567)) (node (lf 3408159) (lf 9003056021156922195982) (lf 3408159) (lf 3408159)))) (node (node (node (lf 900812294115606660) (lf 3375457) (lf 9002749780780306956310) (lf 900812294115606660)) (node (lf 97318390243469) (lf 1144046255204073539) (lf 97318390243469) (lf 97318390243469)) (node (lf 59928551661581) (lf 9371864826031473524794) (lf 59928551661581) (lf 59928551661581)) (node (lf 1648386740367212590) (lf 1157552661139882058) (lf 1648386740367212590) (lf 1648386740367212590))) (node (node (lf 114910844559503) (lf 3383707) (lf 9076707896060143026202) (lf 114910844559503)) (node (lf 12416639127) (lf 8043492070646436053020) (lf 12416639127) (lf 12416639127)) (node (lf 1786070) (lf 9372081013107238862932) (lf 1786070) (lf 1786070)) (node (lf 136905775554793) (lf 6125057699778824273932) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 15944730714125) (lf 981871586225446942) (lf 9076897053841562697766) (lf 15944730714125)) (node (lf 4228341791) (lf 9371864810638310735902) (lf 4228341791) (lf 4228341791)) (node (lf 14967070875) (lf 88520216379406) (lf 14967070875) (lf 14967070875)) (node (lf 3252619) (lf 9076473702282449567758) (lf 3252619) (lf 3252619))) (node (node (lf 1026919682362613892) (lf 927841584031490102) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1468220762355195970) (lf 7600869301964008489006) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 1884388) (lf 1157560354500165658) (lf 1884388) (lf 1884388)) (node (lf 3375401) (lf 1107967979624251412) (lf 3375401) (lf 3375401)))) (node (node (node (lf 9887652997286160605194) (lf 3178861) (lf 891795197779296278) (lf 9887652997286160605194)) (node (lf 3288719405) (lf 7379409277394614468624) (lf 3288719405) (lf 3288719405)) (node (lf 990906280989720716) (lf 9298077857433082495048) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 66528305913909) (lf 1108019659557224564) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1252030385236410391) (lf 1080943082922860560) (lf 747687705345048612) (lf 1252030385236410391)) (node (lf 8120639541) (lf 9371765730346996776988) (lf 8120639541) (lf 8120639541)) (node (lf 1761367) (lf 725157614727577612) (lf 1761367) (lf 1761367)) (node (lf 69827243630683) (lf 747674512145039372) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 17044242358287) (lf 1116985074618228776) (lf 1044942873877610564) (lf 17044242358287)) (node (lf 17114325167) (lf 9372080983420424912926) (lf 17114325167) (lf 17114325167)) (node (lf 16980353237) (lf 107762944606228) (lf 16980353237) (lf 16980353237)) (node (lf 3244303) (lf 8560027918612425900046) (lf 3244303) (lf 3244303))) (node (node (lf 1035927981531660455) (lf 1117002666804314179) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 48933166964805) (lf 8043708253324154880046) (lf 48933166964805) (lf 48933166964805)) (node (lf 66528037642313) (lf 1157559255659610148) (lf 66528037642313) (lf 66528037642313)) (node (lf 3391797) (lf 909818389160312852) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 13221798021) (lf 3342661) (lf 111057922768916) (lf 13221798021)) (node (lf 128104984289447) (lf 1135020364117164099) (lf 128104984289447) (lf 128104984289447)) (node (lf 128107668906181) (lf 9371864822732938641460) (lf 128107668906181) (lf 128107668906181)) (node (lf 8855486620552901755048) (lf 91270270631974) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 25840603766799) (lf 3309941) (lf 738675008532152346) (lf 25840603766799)) (node (lf 12550856885) (lf 9372080975723843518480) (lf 12550856885) (lf 12550856885)) (node (lf 936862535504150670) (lf 8855392030659290234956) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 2023543) (lf 891789696731086860) (lf 2023543) (lf 2023543))) (node (node (lf 10330573028833030774806) (lf 783712101566103580) (lf 9076843009546522525732) (lf 10330573028833030774806)) (node (lf 12685107355) (lf 9371927859933582409756) (lf 12685107355) (lf 12685107355)) (node (lf 1777753) (lf 1157559254048997388) (lf 1777753) (lf 1777753)) (node (lf 1153060609204125884) (lf 9003056020057410568204) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 270367) (lf 819750794189783086) (lf 9003056054142271029322) (lf 270367)) (node (lf 9445588753034933305504) (lf 8855355982071061905448) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14966972575) (lf 1157533965952270358) (lf 14966972575) (lf 14966972575)) (node (lf 3424537) (lf 7453376396575170412558) (lf 3424537) (lf 3424537)))) (node (node (node (lf 10268844165) (lf 3342667) (lf 7453178242589612261398) (lf 10268844165)) (node (lf 59926672416805) (lf 1080983764853276707) (lf 59926672416805) (lf 59926672416805)) (node (lf 119860593524939) (lf 9371873831031705026614) (lf 119860593524939) (lf 119860593524939)) (node (lf 68726792233005) (lf 909835987185123398) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 927828394321764486) (lf 3162491) (lf 9002893898167406329882) (lf 927828394321764486)) (node (lf 16443220149) (lf 9298113859841822457880) (lf 16443220149) (lf 16443220149)) (node (lf 14027448465) (lf 9150566958536455831630) (lf 14027448465) (lf 14027448465)) (node (lf 140204310192311) (lf 9076473701182937939980) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 10404368998033204142090) (lf 1144000075715338268) (lf 9002902911963730853926) (lf 10404368998033204142090)) (node (lf 12685107381) (lf 7896026205547059920926) (lf 12685107381) (lf 12685107381)) (node (lf 14564368537) (lf 747675612126429198) (lf 14564368537) (lf 14564368537)) (node (lf 1056893) (lf 78072573493262) (lf 1056893) (lf 1056893))) (node (node (lf 99517413531813) (lf 1144009971319816227) (lf 99517413531813) (lf 99517413531813)) (node (lf 117111747289221) (lf 9372062974519473537064) (lf 117111747289221) (lf 117111747289221)) (node (lf 2105565) (lf 891801247240732698) (lf 2105565) (lf 2105565)) (node (lf 3178789) (lf 1107963581578444814) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1006739467) (lf 3490145) (lf 747680008763654166) (lf 1006739467)) (node (lf 4228243495) (lf 1144052852273938467) (lf 4228243495) (lf 4228243495)) (node (lf 114912724082885) (lf 9298086856935755857978) (lf 114912724082885) (lf 114912724082885)) (node (lf 7584194665) (lf 1157560357721391178) (lf 7584194665) (lf 7584194665))) (node (node (lf 7674638256168252850316) (lf 711647908310794256) (lf 9076843004048964386842) (lf 7674638256168252850316)) (node (lf 16577454263) (lf 9371657643955939688476) (lf 16577454263) (lf 16577454263)) (node (lf 64327672045637) (lf 9372081014206750490710) (lf 64327672045637) (lf 64327672045637)) (node (lf 136905641238745) (lf 8560027917512914272268) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 51129237069837) (lf 1116979577059827742) (lf 8560181070686570725444) (lf 51129237069837)) (node (lf 8523341879) (lf 9298086841542593069086) (lf 8523341879) (lf 8523341879)) (node (lf 6241869901) (lf 1157559254183215118) (lf 6241869901) (lf 6241869901)) (node (lf 3326211) (lf 7231817309306648477710) (lf 3326211) (lf 3326211))) (node (node (lf 10846928735012546469922) (lf 1135007169977540662) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 127008023060679) (lf 7600896323561772761134) (lf 127008023060679) (lf 127008023060679)) (node (lf 16443547845) (lf 747687708901818404) (lf 16443547845) (lf 16443547845)) (node (lf 3506473) (lf 909811792090447892) (lf 3506473) (lf 3506473)))) (node (node (node (lf 95117487743109) (lf 3342701) (lf 909809596288811030) (lf 95117487743109)) (node (lf 3288703017) (lf 9371720687753653223440) (lf 3288703017) (lf 3288703017)) (node (lf 5302214727) (lf 9150512912042392404040) (lf 5302214727) (lf 5302214727)) (node (lf 1675405039931916340) (lf 141303753949302) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 100615985504407) (lf 1143993478645571600) (lf 7305793448880598712356) (lf 100615985504407)) (node (lf 12416639157) (lf 9150422815860589019164) (lf 12416639157) (lf 12416639157)) (node (lf 65426780905495) (lf 725164211797442572) (lf 65426780905495) (lf 65426780905495)) (node (lf 13946306041455445885018) (lf 882782500026875916) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 52228882915343) (lf 900814488306475052) (lf 1098986069406154820) (lf 52228882915343)) (node (lf 96718788214909369626001440) (lf 8855220874082240544808) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 16980353181) (lf 141302814277652) (lf 16980353181) (lf 16980353181)) (node (lf 3457297) (lf 738668412401909774) (lf 3457297) (lf 3457297))) (node (node (lf 1384489) (lf 981896874993221667) (lf 1384489) (lf 1384489)) (node (lf 99135754527527676485877828) (lf 9371873826633658515502) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1621361844068098120) (lf 90170759004196) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3473719) (lf 1107976775717404692) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 1630343) (lf 3260743) (lf 127550597431316) (lf 1630343)) (node (lf 11879653541) (lf 1117009263874179107) (lf 11879653541) (lf 11879653541)) (node (lf 15638143177) (lf 9298239976024551850036) (lf 15638143177) (lf 15638143177)) (node (lf 893035) (lf 891820487016497220) (lf 893035) (lf 893035))) (node (node (lf 43432789794827) (lf 3228023) (lf 7231871359099246788634) (lf 43432789794827)) (node (lf 1523892) (lf 6862900447727854010392) (lf 1523892) (lf 1523892)) (node (lf 1712209) (lf 9371927886321861476428) (lf 1712209) (lf 1712209)) (node (lf 69826975031351) (lf 1098955282677137420) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 14564139161) (lf 927827290380066844) (lf 90168141643812) (lf 14564139161)) (node (lf 1532059) (lf 9372062967922403770396) (lf 1532059) (lf 1532059)) (node (lf 5973385289) (lf 141296640409612) (lf 5973385289) (lf 5973385289)) (node (lf 8523833439) (lf 1107962482066817036) (lf 8523833439) (lf 8523833439))) (node (node (lf 1319071) (lf 927837185984806947) (lf 1107996566927278154) (lf 1319071)) (node (lf 1613893) (lf 8855364989270316662824) (lf 1613893) (lf 1613893)) (node (lf 761937) (lf 88520753250326) (lf 761937) (lf 761937)) (node (lf 3162395) (lf 9076689875064563744782) (lf 3162395) (lf 3162395)))) (node (node (node (lf 13490135173) (lf 3359055) (lf 9076491721079005593622) (lf 13490135173)) (node (lf 11068316686594672459788) (lf 1135026961187029059) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 1679437) (lf 9150666024534118629430) (lf 1679437) (lf 1679437)) (node (lf 13429788191944845393964) (lf 108858899480609) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 1187857) (lf 3244411) (lf 8560181047596826542106) (lf 1187857)) (node (lf 1499191) (lf 6346391615862070296604) (lf 1499191) (lf 1499191)) (node (lf 16174948553) (lf 9298239990318203011150) (lf 16174948553) (lf 16174948553)) (node (lf 1144050661371592886) (lf 7231817308207136849932) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 120409073885339) (lf 810734797835231262) (lf 9002920926362240368678) (lf 120409073885339)) (node (lf 12685058221) (lf 8855274911780210950174) (lf 12685058221) (lf 12685058221)) (node (lf 9150562459341049888920) (lf 891801246435426318) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 2105597) (lf 5682272792713718054926) (lf 2105597) (lf 2105597))) (node (node (lf 125906229469349) (lf 918833285130903604) (lf 125906229469349) (lf 125906229469349)) (node (lf 954875284611965060) (lf 7600977387255553949740) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 1777825) (lf 909811795781828634) (lf 1777825) (lf 1777825)) (node (lf 3309861) (lf 1107963581846962190) (lf 3309861) (lf 3309861)))) (node (node (node (lf 5033287691) (lf 3195235) (lf 7305793441184017317910) (lf 5033287691)) (node (lf 11879702695) (lf 5829873768000938803216) (lf 11879702695) (lf 11879702695)) (node (lf 121509793849485) (lf 8855419042361449857082) (lf 121509793849485) (lf 121509793849485)) (node (lf 132506789224625) (lf 1157560359734657128) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 46732801187861) (lf 783705504496336912) (lf 84670583504922) (lf 46732801187861)) (node (lf 135801968320663) (lf 7822194192156302082076) (lf 135801968320663) (lf 135801968320663)) (node (lf 12544308438262711230484) (lf 9298276037806919712880) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 9445854497302006923448) (lf 738667312890281996) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 85837127663781805736230924) (lf 1144001175226703902) (lf 891820486546735172) (lf 85837127663781805736230924)) (node (lf 12819325111) (lf 9371909846634584522782) (lf 12819325111) (lf 12819325111)) (node (lf 8389369933) (lf 88520216494094) (lf 8389369933) (lf 8389369933)) (node (lf 3482023) (lf 693632415188598798) (lf 3482023) (lf 3482023))) (node (node (lf 100617059377319) (lf 981886979388424227) (lf 100617059377319) (lf 100617059377319)) (node (lf 127008023044231) (lf 7600959373956556062766) (lf 127008023044231) (lf 127008023044231)) (node (lf 16577798375) (lf 1157532867380150308) (lf 16577798375) (lf 16577798375)) (node (lf 3457325) (lf 84670582833172) (lf 3457325) (lf 3457325)))) (node (node (node (lf 112711552868493) (lf 3285391) (lf 1044917585110171670) (lf 112711552868493)) (node (lf 7583703081) (lf 7896026197850478526480) (lf 7583703081) (lf 7583703081)) (node (lf 6375989319) (lf 8855401035659521736776) (lf 6375989319) (lf 6375989319)) (node (lf 139104933028021) (lf 6124958620587021942796) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 100615985488007) (lf 810731500307120152) (lf 7453376408669798318116) (lf 100615985488007)) (node (lf 12416622761) (lf 7822338307344378200092) (lf 12416622761) (lf 12416622761)) (node (lf 14564384967) (lf 747686058225090572) (lf 14564384967) (lf 14564384967)) (node (lf 2072701) (lf 7453376395475658784780) (lf 2072701) (lf 2072701))) (node (node (lf 52231030431767) (lf 927836086473351212) (lf 9002920943954426413126) (lf 52231030431767)) (node (lf 1564833) (lf 7379517376979811090472) (lf 1564833) (lf 1564833)) (node (lf 8523604055) (lf 141303619682324) (lf 8523604055) (lf 8523604055)) (node (lf 3195157) (lf 8560036925811680657422) (lf 3195157) (lf 3195157))) (node (node (lf 57727649128487) (lf 1135019264605519907) (lf 57727649128487) (lf 57727649128487)) (node (lf 12101532535098593321028) (lf 9150666020136072118318) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 132506789404873) (lf 1157532867514368038) (lf 132506789404873) (lf 132506789404873)) (node (lf 3375425) (lf 1044942872669356052) (lf 3375425) (lf 3375425)))))) (node (node (node (node (node (lf 1106053) (lf 3522881) (lf 909835981346619412) (lf 1106053)) (node (lf 10920940896786848227366) (lf 963883575726948419) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 128107132035271) (lf 9372080992216517935150) (lf 128107132035271) (lf 128107132035271)) (node (lf 128108474212521) (lf 1157552658723962918) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 774704907479523460) (lf 3457393) (lf 1098960780638715926) (lf 774704907479523460)) (node (lf 16174686383) (lf 9371864802941729341456) (lf 16174686383) (lf 16174686383)) (node (lf 114912858267791) (lf 9298239987019668127816) (lf 114912858267791) (lf 114912858267791)) (node (lf 134705544077493) (lf 639588120148426764) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 963870386419859607) (lf 1134990677303123992) (lf 891802894360690724) (lf 963870386419859607)) (node (lf 16711622809) (lf 9150539909450900865052) (lf 16711622809) (lf 16711622809)) (node (lf 16577716439) (lf 909815644810723340) (lf 16577716439) (lf 16577716439)) (node (lf 68727329366109) (lf 891789700221157388) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 122606218043535) (lf 1080958476085649452) (lf 1044943973389238342) (lf 122606218043535)) (node (lf 2105533) (lf 8043618178033072422952) (lf 2105533) (lf 2105533)) (node (lf 14967070927) (lf 738678859641421846) (lf 14967070927) (lf 14967070927)) (node (lf 3162391) (lf 7305793436785970806798) (lf 3162391) (lf 3162391)))) (node (node (node (lf 13355901063) (lf 3457353) (lf 8188166164) (lf 13355901063)) (node (lf 12550791341) (lf 981902372551442467) (lf 12550791341) (lf 12550791341)) (node (lf 50032947060747) (lf 9150485880549023481910) (lf 50032947060747) (lf 50032947060747)) (node (lf 8255266891) (lf 107762944933956) (lf 8255266891) (lf 8255266891))) (node (node (lf 9961593105864873598986) (lf 3375481) (lf 9002758790178584969242) (lf 9961593105864873598986)) (node (lf 11363464596172608667668) (lf 9150395792063801491480) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 7583965261) (lf 9372062994310682837068) (lf 7583965261) (lf 7583965261)) (node (lf 140204444672231) (lf 6124994649384040972300) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 32437539397643) (lf 1080949679992365084) (lf 8560172046994641551398) (lf 32437539397643)) (node (lf 8389107771) (lf 8043555122140730982430) (lf 8389107771) (lf 8389107771)) (node (lf 8120901657) (lf 725164211931660302) (lf 8120901657) (lf 8120901657)) (node (lf 140754603131102) (lf 693632409685622798) (lf 140754603131102) (lf 140754603131102))) (node (node (lf 319523) (lf 981880382318559267) (lf 1099005860212736104) (lf 319523)) (node (lf 1459212463857246274) (lf 9150539916047970631720) (lf 1459212463857246274) (lf 1459212463857246274)) (node (lf 1827037) (lf 88520753365014) (lf 1827037) (lf 1827037)) (node (lf 3391773) (lf 9076707889463073259534) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13490266265) (lf 3539287) (lf 7453223278585886048278) (lf 13490266265)) (node (lf 12684992677) (lf 1135039055815114787) (lf 12684992677) (lf 12684992677)) (node (lf 59928551710733) (lf 8855337977568157040698) (lf 59928551710733) (lf 59928551710733)) (node (lf 7583948847) (lf 1157560357452955718) (lf 7583948847) (lf 7583948847))) (node (node (lf 9731956877) (lf 3506557) (lf 8560199061995336056858) (lf 9731956877)) (node (lf 11437512784544570728486) (lf 7379409283991684235292) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 14631485652) (lf 9298239993616737894484) (lf 14631485652) (lf 14631485652)) (node (lf 113643749955258445950812216) (lf 9002704739286475030540) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 119859250954395) (lf 927828389891694622) (lf 1098969576329019430) (lf 119859250954395)) (node (lf 16980091037) (lf 8043681222930297585694) (lf 16980091037) (lf 16980091037)) (node (lf 14832853195) (lf 1157536164438687758) (lf 14832853195) (lf 14832853195)) (node (lf 3195139) (lf 8559964868217642598414) (lf 3195139) (lf 3195139))) (node (node (lf 810742502202318980) (lf 1135006070465912884) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 47834058006599) (lf 9298239971626505338924) (lf 47834058006599) (lf 47834058006599)) (node (lf 876579) (lf 1098966830100152346) (lf 876579) (lf 876579)) (node (lf 3260711) (lf 909809593067159572) (lf 3260711) (lf 3260711)))) (node (node (node (lf 42333143965709) (lf 3178857) (lf 882787998524538902) (lf 42333143965709)) (node (lf 12819226767) (lf 8043483056850111528976) (lf 12819226767) (lf 12819226767)) (node (lf 936861435992506508) (lf 9372026955618059157562) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2007157) (lf 141303753916524) (lf 2007157) (lf 2007157))) (node (node (lf 47830836387863) (lf 927820693310562320) (lf 7305658340891777351716) (lf 47830836387863)) (node (lf 8120639543) (lf 9297969746852769595420) (lf 8120639543) (lf 8120639543)) (node (lf 16443482325) (lf 141302814277665) (lf 16443482325) (lf 16443482325)) (node (lf 68727732002907) (lf 747674511205515276) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 8117414157133615939724) (lf 918826688060915747) (lf 909834885056249924) (lf 8117414157133615939724)) (node (lf 12819292319) (lf 9150666011339979096094) (lf 12819292319) (lf 12819292319)) (node (lf 16980353243) (lf 90170758299668) (lf 16980353243) (lf 16980353243)) (node (lf 3244301) (lf 7231862345302922264590) (lf 3244301) (lf 3244301))) (node (node (lf 127005875364007) (lf 981894675969933347) (lf 127005875364007) (lf 127005875364007)) (node (lf 1035945575865442438) (lf 9371864819434403758126) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 15503777959) (lf 90170758889508) (lf 15503777959) (lf 15503777959)) (node (lf 3440943) (lf 90168141053972) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 1613957) (lf 3227973) (lf 1107994367903711252) (lf 1613957)) (node (lf 11342766245) (lf 1080977167783411779) (lf 11342766245) (lf 11342766245)) (node (lf 15638012103) (lf 9298059832039456702516) (lf 15638012103) (lf 15638012103)) (node (lf 136904835670185) (lf 1157559255793827878) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 918828892453707908) (lf 3178869) (lf 7305649328194964455450) (lf 918828892453707908)) (node (lf 11879653521) (lf 9150512881256066826256) (lf 11879653521) (lf 11879653521)) (node (lf 122609439662223) (lf 8855365009061525962828) (lf 122609439662223) (lf 122609439662223)) (node (lf 1117027413064843444) (lf 693631310173995020) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 31337759301653) (lf 711654507528044572) (lf 9076707901557701165092) (lf 31337759301653)) (node (lf 1414164371881811994) (lf 8855419025868775440412) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 16577650839) (lf 88520082161676) (lf 16577650839) (lf 16577650839)) (node (lf 114852675792886373586534460) (lf 9076707888363561631756) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 8191210140627843104910) (lf 1144008871808172067) (lf 9076897071433748742214) (lf 8191210140627843104910)) (node (lf 1450145) (lf 7896107275837910876200) (lf 1450145) (lf 1450145)) (node (lf 17114587351) (lf 1157516373765963798) (lf 17114587351) (lf 17114587351)) (node (lf 3293463) (lf 9002893891570336563214) (lf 3293463) (lf 3293463)))) (node (node (node (lf 11342651527) (lf 3195211) (lf 6051225692985136201750) (lf 11342651527)) (node (lf 1523884) (lf 1135024762163740739) (lf 1523884) (lf 1523884)) (node (lf 99740291233316286277107722) (lf 7896134305132256542774) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 68727060930637) (lf 107762945048644) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 113811198697607) (lf 3473785) (lf 7453367395972985421850) (lf 113811198697607)) (node (lf 12416622757) (lf 7822338305145354944536) (lf 12416622757) (lf 12416622757)) (node (lf 14027448525) (lf 9298122896727891165262) (lf 14027448525) (lf 14027448525)) (node (lf 136905775308983) (lf 8559964867118130970636) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 50029859659787) (lf 1134992876326117404) (lf 882796794617561126) (lf 50029859659787)) (node (lf 4094009373) (lf 9371729702649489375262) (lf 4094009373) (lf 4094009373)) (node (lf 14564384921) (lf 738668412871671822) (lf 14564384921) (lf 14564384921)) (node (lf 1153061708849987774) (lf 891790796242714638) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 1315075283132653602) (lf 1116988373153112110) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 125908377215173) (lf 9150666016837537234984) (lf 125908377215173) (lf 125908377215173)) (node (lf 1826977) (lf 747686059164614682) (lf 1826977) (lf 1826977)) (node (lf 3440927) (lf 9076842997451894620174) (lf 3440927) (lf 3440927)))) (node (node (node (lf 900812294652477572) (lf 3408225) (lf 9076536757075279380502) (lf 900812294652477572)) (node (lf 103915460010125) (lf 1135043453861691427) (lf 103915460010125) (lf 103915460010125)) (node (lf 100344237589254090412032012) (lf 7896134307331279798330) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1648379043382935598) (lf 111061479817290) (lf 1648379043382935598) (lf 1648379043382935598))) (node (node (lf 11879456909) (lf 3506559) (lf 909811795312066586) (lf 11879456909)) (node (lf 16577405111) (lf 8855148809891132719132) (lf 16577405111) (lf 16577405111)) (node (lf 1744981) (lf 9150666042126304673878) (lf 1744981) (lf 1744981)) (node (lf 136905775456473) (lf 7231862344203410636812) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 33537051025429) (lf 981871586225709086) (lf 1098969576731738150) (lf 33537051025429)) (node (lf 8523341883) (lf 7896134291938117009438) (lf 8523341883) (lf 8523341883)) (node (lf 14698504347) (lf 78073983500302) (lf 14698504347) (lf 14698504347)) (node (lf 3260675) (lf 675618017618608142) (lf 3260675) (lf 3260675))) (node (node (lf 1026919682631049348) (lf 981884780365135907) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1468220762757849154) (lf 7600878309163263246382) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 16443580645) (lf 88521021800474) (lf 16443580645) (lf 16443580645)) (node (lf 3408169) (lf 82471559544852) (lf 3408169) (lf 3408169)))) (node (node (node (lf 9887797112474236461066) (lf 3195245) (lf 8560199059796312801302) (lf 9887797112474236461066)) (node (lf 3288719401) (lf 8043492064049366286352) (lf 3288719401) (lf 3288719401)) (node (lf 1695823) (lf 9371864833728054919240) (lf 1695823) (lf 1695823)) (node (lf 68727329169461) (lf 1157560360539963508) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1252047977422454807) (lf 1134986279256350736) (lf 9002758795676143108132) (lf 1252047977422454807)) (node (lf 3825541145) (lf 7527109337371195686940) (lf 3825541145) (lf 3825541145)) (node (lf 48934106488855) (lf 1157503178955145228) (lf 48934106488855) (lf 48934106488855)) (node (lf 69827243630651) (lf 7305793435686459179020) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 34636696870935) (lf 1134999473396146216) (lf 1098986069003436100) (lf 34636696870935)) (node (lf 17114325151) (lf 7379481348182792060968) (lf 17114325151) (lf 17114325151)) (node (lf 14832803997) (lf 108862456250388) (lf 14832803997) (lf 14832803997)) (node (lf 3293455) (lf 738668411462385678) (lf 3293455) (lf 3293455))) (node (node (lf 1035923583082487942) (lf 1135017065582231587) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 57729259987013) (lf 8855364992568851546158) (lf 57729259987013) (lf 57729259987013)) (node (lf 66528037642281) (lf 1107975679092113444) (lf 66528037642281) (lf 66528037642281)) (node (lf 3359031) (lf 1044926379994693652) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1171591) (lf 3162439) (lf 1098989367538040852) (lf 1171591)) (node (lf 12416524455) (lf 1144027563506122787) (lf 12416524455) (lf 12416524455)) (node (lf 14564270277) (lf 9150539922645040398388) (lf 14564270277) (lf 14564270277)) (node (lf 9150634525732254580904) (lf 141298385240102) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 43432789811215) (lf 3342709) (lf 9002749782979330211866) (lf 43432789811215)) (node (lf 12483739828) (lf 5829873772398985314328) (lf 12483739828) (lf 12483739828)) (node (lf 999913480378728590) (lf 9371900864724097204300) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 69827109511255) (lf 909804095509004300) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 10330573028833030774804) (lf 810733699330375708) (lf 1044925281691566116) (lf 10330573028833030774804)) (node (lf 12685107355) (lf 9298239962830412316700) (lf 12685107355) (lf 12685107355)) (node (lf 5973401673) (lf 1107974028415385612) (lf 5973401673) (lf 5973401673)) (node (lf 140754468700348) (lf 9076842996352382992396) (lf 140754468700348) (lf 140754468700348))) (node (node (lf 270365) (lf 900815587818102830) (lf 9076843030437243453514) (lf 270365)) (node (lf 565315) (lf 9298077839840896450600) (lf 565315) (lf 565315)) (node (lf 17114587295) (lf 909815645481811990) (lf 17114587295) (lf 17114587295)) (node (lf 3473689) (lf 8560181040999756775438) (lf 3473689) (lf 3473689)))) (node (node (node (lf 11342585989) (lf 3391821) (lf 8559982887014198624278) (lf 11342585989)) (node (lf 33538124849165) (lf 1080983764853276739) (lf 33538124849165) (lf 33538124849165)) (node (lf 13826097355) (lf 9371900852629469298742) (lf 13826097355) (lf 13826097355)) (node (lf 13429788193594314408012) (lf 909835985037639750) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 927837190414786694) (lf 3187075) (lf 9076680874462378754074) (lf 927837190414786694)) (node (lf 16443154597) (lf 9371909843336049639448) (lf 16443154597) (lf 16443154597)) (node (lf 14027432137) (lf 9298140911126400680014) (lf 14027432137) (lf 14027432137)) (node (lf 135805189939383) (lf 675616918106980364) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 10404369013426366930954) (lf 774706000279396382) (lf 891803993872318502) (lf 10404369013426366930954)) (node (lf 12685107373) (lf 8043600158137004769310) (lf 12685107373) (lf 12685107373)) (node (lf 16711885001) (lf 1157516373229092878) (lf 16711885001) (lf 16711885001)) (node (lf 1056889) (lf 1098956382188765198) (lf 1056889) (lf 1056889))) (node (node (lf 95119098552453) (lf 1144009971319988270) (lf 95119098552453) (lf 95119098552453)) (node (lf 125907840311429) (lf 9372080988917983051816) (lf 125907840311429) (lf 125907840311429)) (node (lf 1810593) (lf 1157533966220705818) (lf 1810593) (lf 1810593)) (node (lf 3195173) (lf 78073513738254) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1812045835) (lf 3514795) (lf 9002758787979561713686) (lf 1812045835)) (node (lf 3154436111) (lf 1144052852273938499) (lf 3154436111) (lf 3154436111)) (node (lf 114912724082829) (lf 9371873833230728282170) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584194641) (lf 141300801159242) (lf 7584194641) (lf 7584194641))) (node (node (lf 29139004497941) (lf 711647910458277904) (lf 1044919784133427226) (lf 29139004497941)) (node (lf 12282290327) (lf 8043537106642709839900) (lf 12282290327) (lf 12282290327)) (node (lf 51132995510293) (lf 9150666044325327929434) (lf 51132995510293) (lf 51132995510293)) (node (lf 136904835801273) (lf 738667311950757900) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 51129237020685) (lf 1116979577060089886) (lf 891820485607211076) (lf 51129237020685)) (node (lf 4228243487) (lf 9371873817837565493278) (lf 4228243487) (lf 4228243487)) (node (lf 8389369947) (lf 1107974028549603342) (lf 8389369947) (lf 8389369947)) (node (lf 3350935) (lf 7305604285601620901902) (lf 3350935) (lf 3350935))) (node (node (lf 1324083581899038754) (lf 1144014369366392867) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 127008023109831) (lf 8043618181331607306286) (lf 127008023109831) (lf 127008023109831)) (node (lf 16443547813) (lf 747687706754334756) (lf 16443547813) (lf 16443547813)) (node (lf 3522857) (lf 1044919782924828692) (lf 3522857) (lf 3522857)))) (node (node (node (lf 112709673787525) (lf 3211631) (lf 1044917584170647574) (lf 112709673787525)) (node (lf 3288702993) (lf 8855220860888101011472) (lf 3288702993) (lf 3288702993)) (node (lf 43435743043599) (lf 9298086864632337252424) (lf 43435743043599) (lf 43435743043599)) (node (lf 1675407238955171892) (lf 639588114242846732) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 118208171548823) (lf 702645109250031640) (lf 7453367401470543560740) (lf 118208171548823)) (node (lf 12416639145) (lf 9297996768450533867548) (lf 12416639145) (lf 12416639145)) (node (lf 12618104422856315822150) (lf 738678858970333196) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 13946306041455445884986) (lf 9002893890470824935436) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 52231030431771) (lf 918828887084204067) (lf 1107993268660912196) (lf 52231030431771)) (node (lf 1564861) (lf 9150368779262130241576) (lf 1564861) (lf 1564861)) (node (lf 8523604059) (lf 7248027668) (lf 8523604059) (lf 8523604059)) (node (lf 3490065) (lf 7231871352502177021966) (lf 3490065) (lf 3490065))) (node (node (lf 26940786663461) (lf 1080976068271767587) (lf 26940786663461) (lf 26940786663461)) (node (lf 12101460473106039095364) (lf 9371900848231422787630) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1621361844068098088) (lf 90168611520548) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3359035) (lf 91267652698132) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 10134610055) (lf 3293511) (lf 1099005860212703252) (lf 10134610055)) (node (lf 15637749925) (lf 1135023662652096547) (lf 15637749925) (lf 15637749925)) (node (lf 8560262142083443769540) (lf 9372026952319524274228) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 8255283307) (lf 1157533969039278148) (lf 8255283307) (lf 8255283307))) (node (node (lf 43433863536651) (lf 3252619) (lf 7305658335394219212826) (lf 43433863536651)) (node (lf 1523894) (lf 8043492068447412797464) (lf 1523894) (lf 1523894)) (node (lf 5436465225) (lf 9150666036628746534988) (lf 5436465225) (lf 5436465225)) (node (lf 1684415537923154006) (lf 1107962482066096140) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 972878685320454294) (lf 927827290380328988) (lf 9076897052742051069988) (lf 972878685320454294)) (node (lf 1548349) (lf 9372080982320913285148) (lf 1548349) (lf 1548349)) (node (lf 8120901717) (lf 88520215658510) (lf 8120901717) (lf 8120901717)) (node (lf 8523833407) (lf 76974002110476) (lf 8523833407) (lf 8523833407))) (node (node (lf 1319069) (lf 927837185984978990) (lf 111058862571594) (lf 1319069)) (node (lf 46734412161093) (lf 9150512894450206359592) (lf 46734412161093) (lf 46734412161093)) (node (lf 729169) (lf 141297311383574) (lf 729169) (lf 729169)) (node (lf 3195163) (lf 891790799732785166) (lf 3195163) (lf 3195163)))) (node (node (node (lf 13490266245) (lf 3391829) (lf 693636814174634006) (lf 13490266245)) (node (lf 11068532865974057410572) (lf 1144034160575987747) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 44535388921925) (lf 9372026953419035902006) (lf 44535388921925) (lf 44535388921925)) (node (lf 8523751531) (lf 108862456561734) (lf 8523751531) (lf 8523751531))) (node (node (lf 26939175854093) (lf 3277179) (lf 891797395863027738) (lf 26939175854093)) (node (lf 31339772698647) (lf 6420178592157042720796) (lf 31339772698647) (lf 31339772698647)) (node (lf 14027399313) (lf 9372026966613175435342) (lf 14027399313) (lf 14027399313)) (node (lf 1117028512710705334) (lf 7305604284502109274124) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 120409073901723) (lf 819741997224189982) (lf 9076707902657212792870) (lf 120409073901723)) (node (lf 12685058205) (lf 9150422816960100646942) (lf 12685058205) (lf 12685058205)) (node (lf 1794139) (lf 1157533965415399438) (lf 1794139) (lf 1794139)) (node (lf 2105593) (lf 6051207674188580175886) (lf 2105593) (lf 2105593))) (node (node (lf 125905424130181) (lf 954862082686738484) (lf 125905424130181) (lf 125905424130181)) (node (lf 1026932878649892996) (lf 9150503889449974857772) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 2105553) (lf 1044923634571608090) (lf 2105553) (lf 2105553)) (node (lf 3326245) (lf 693636807732150292) (lf 3326245) (lf 3326245)))) (node (node (node (lf 5033385995) (lf 3228003) (lf 7453367393773962166294) (lf 5033385995)) (node (lf 11879702671) (lf 6420169578360718196752) (lf 11879702671) (lf 11879702671)) (node (lf 114912724033677) (lf 9150566947541339553850) (lf 114912724033677) (lf 114912724033677)) (node (lf 140753663492304) (lf 127554154348648) (lf 140753663492304) (lf 140753663492304))) (node (node (lf 1243039680132481045) (lf 810727102260609040) (lf 9076897047244492931098) (lf 1243039680132481045)) (node (lf 9076653869361651826838) (lf 8043555121041219354652) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 102762974726248130400518164) (lf 9372063014101892137072) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 9445854496202495295672) (lf 7231871351402665394188) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 121508719730843) (lf 1144001175226966046) (lf 8560199085085080240196) (lf 121508719730843)) (node (lf 12819325103) (lf 8855419026968287068190) (lf 12819325103) (lf 12819325103)) (node (lf 6241755165) (lf 78073983614990) (lf 6241755165) (lf 6241755165)) (node (lf 3514795) (lf 9002704740385986658318) (lf 3514795) (lf 3514795))) (node (node (lf 127005338443943) (lf 981886979388497978) (lf 127005338443943) (lf 127005338443943)) (node (lf 1035945575865450695) (lf 8855337970971087274030) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 15638257863) (lf 891802896977936420) (lf 15638257863) (lf 15638257863)) (node (lf 3506477) (lf 747687700647411732) (lf 3506477) (lf 3506477)))) (node (node (node (lf 95118293049477) (lf 3309935) (lf 1098960780235997206) (lf 95118293049477)) (node (lf 7583703057) (lf 9371765723749927010320) (lf 7583703057) (lf 7583703057)) (node (lf 5302181903) (lf 9150548940839411433544) (lf 5302181903) (lf 5302181903)) (node (lf 136905641205973) (lf 7231763265011608305676) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 118209782210711) (lf 927825091357073432) (lf 8560181053094384680996) (lf 118209782210711)) (node (lf 12416622745) (lf 8043699236229295472668) (lf 12416622745) (lf 12416622745)) (node (lf 16577667287) (lf 747674512614801420) (lf 16577667287) (lf 16577667287)) (node (lf 68727732084845) (lf 8560181039900245147660) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 86440483642843358226989070) (lf 954857684640227372) (lf 9076707920249398837318) (lf 86440483642843358226989070)) (node (lf 2105535) (lf 8855256902879259574312) (lf 2105535) (lf 2105535)) (node (lf 6376054815) (lf 135250735710228) (lf 6376054815) (lf 6376054815)) (node (lf 3227925) (lf 747675610717143054) (lf 3227925) (lf 3227925))) (node (node (lf 57727649128485) (lf 1135019264605519939) (lf 57727649128485) (lf 57727649128485)) (node (lf 114912455614661) (lf 9298239972726016966702) (lf 114912455614661) (lf 114912455614661)) (node (lf 136904835915977) (lf 891803996489564198) (lf 136904835915977) (lf 136904835915977)) (node (lf 3408193) (lf 107759387836436) (lf 3408193) (lf 3408193)))))))
set_option maxRecDepth 524288 in
private def p40049 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4ac40da8692a58f1cf439d8c430e7e310461b86690e8230fc1c883871a2234543188693177206d412852c18e761d0461f84ad0e7e310429381990e7a310c03080c50ee21dcc3ba87590eb61d743d387db0f2a200c429811502fa2bb40428bb90c620cc411f417d81c61cf439d8c430e6216b41c9837f0ac20ccc2d2815b06ea05f4090818d16714afe39d873f18821d0461f873d188616fc2dd85b507260e3496386310c5e2ee461692d125924b04236806100fa021453f8aed033609fc2b0833325761dc43ac87a702b6057495f852725ab2aac969cb8b023d4b4639d873f25963102964c73b0e7e310461b851f0e7a310c33487310d9622bc3ae87d311561d6c3b98741187e4b1c3178c2d0c622ee42df85b507220e1c96292bb08da09441d584190352396c1048693036a2e0a95dc06100fa29fc0cd92baa58f1cec39f8c410e8230fc39e8c430e6239642078419258a4b1c442875b11564b2c9648c370cd2147c36552c98e761cfc62092cb1cb2103c20c8e291c820fa44ec84cf259214641e692cf874a4b368ef8816a5970bc41798b83008e2aaa964ce59081e106439d8741187e4b1496388850eb622ac39f8c410e6216ec2da86cb0cce13aa963c73b0e8230fc39885bf0b6a16b432d84a7094212b46168c3514fe11b40638498a58b09f413f8b83008a29fa961c4f518754b0639d8741187e1cf462183a9185a18bc20c8e58a57f048439d873f18821d0461f873d18861cc42df85bb0b6a0e4c1c384eb02ca199c57686cb256e053445586310c5e1d6c5dc8c2d0ee611b403e8a7f257b09fc95dc4ad01894ae6196870ea56f0ccc2b086cb0e1e22a495ac8c511854ace3de88139096204a957d2af18114ac639e873b18861cfc6208c370cd24a82957c1b505754ab63b0879aa55706d411252a99b021b146ba52a787464a962e4880b254722dc42d52a18e760e1c2da839302d22bb468a8d7d029a372494fc31d053d4a762dd8393071a006408f529b8b6a0e4c1c38168a5330c7414b529787360174216529588ea392a949c5d723e54a4690a81da80e701cc0b452398f9648e41e6528f8a1a0f9a946c2a503654a2e1bf85ad031d4a260cf8164a4eb169493a84dea50f16943929271109949fe2588587250e49fc2e184330a620f0a681cd011a060e52332c7410cc94a1e2b1856507854a162198492a5071ffc1ba52818caa193a93fc4b10b861004249527d8ec2216293dc75b115549e646287daa4ef067c2b9808502cd49d64279273918a20fa42ac75f10aa1692938c8cd119549be3cf878991761e22936c8c50fd949ae29b86dc8f43227c3d04ddd9bba376c1ca52698ba20f02933c2d3053d33e630786de99ef33e467b8394a4cb37d46fc8394a4c70cf41448394a4c317642314189833a06226b5cd691ad60e528dec791237a172292fc19d06c206223b5c76b117620ba92ec7a51096230292dc89f0ed9496646687f6a4af0dd44438889100549564628882a4a7227c45e52518492021a927c2bf05820dd2926c5d70b99210e4668842907b233441e486d916e21b23a2c74510da18da925d21503ad492642e85c899b71f1c3c6c87d0f1931a63a0873d0e76301c600862f17cd2e2e2df85b5003200240078b89801611b25c2c391070e005400982508de716fc1c9839100fa0352373c73d0e761b9c37486ef0de6336a376c7410e7e2e2c5c285ed17111b9e39e873b0dda318c3738c688ddb1bb43708c60a48f48bc1e552459096207a921c0170169490690187c0a47f001491ec74b0f41333e3a0873f199d1d5e3ab87caa4771f2c1e792398eae208291bc16d0272029c3cf923591761daa919c50d004e042a918c1f503f637c400681caa4530e6423b9228a45f207c42587c88e9f1d3c002522d801e0022915c16b021530f63a0873f0be217cc61e4ccf8be217cc66752298c4247c2418c89f1061489e1d3922590161d143a1c7430009488e30e85c88f7f1d5c3df51d380ae474a8ebc00523ae06ca3cec057029a04dc070879d0ef722dc3bd522183ea072a90fc057029a04da618c6490c8a30c2909c1a72425487600c8008a43709a411852198806184290bc5c910ba1d2411887c304a6076a90ac5c90f8622ec42e521384ae076a907c625241d48460fd81d8a41f1874728520d80260022905c0db1af948262dd85b5002a13aa903c14d01c14816274868890c321842e45203916e1ed2900c1a70e9947fe3ce8765916e1d928fec39b0c421d328fdd1bb10611d2e44f874aa3f31a7460251f78d3a47d634d8cc2a3e71cfc39e82b70d1547c68f28430a3df212c41951ed9bc607ec72651eb804600226f6cded03f6396a8f4c7410e7e1cec5da8baf0c8a2dda3a6c42f10621d348f3c74b000947968e18830a3c7471441751e1905a477e45b880aa3bb1cfc39d850b0d71476e1cd85c8a397472c3e147538b92218c3a8c7530ea200128ecc01f0011475e3da88b70e85475602f823b088e474e0a68070a3a3005c00451cf834e17228e6c3cf1032472e3a487478e8e00128e4c5c9079e471e42e91c5917620628e1c74d2383217c2e451bf8e7e1cf45e68bf10cd62fca659ccb90c8a32ca8dec75710c946ee44f885ea37322ec3e151b787320e6c71c51b5834e076a8d9c73f0e7a1cec35e86b9052a172c34551b185b246be2f286baa35b16fc2dd83d1083d) (ReplayFast.packedGroup 6 0x2f0c3188e590bda17bc6378b99008a00fc54380911606022c94d42418e761cfc653873d19521d046518259002209045cc85ef192e2f0c0e586310ba6396264bc24904b11f3e8e385c88483096403081a90e761cfc653873d19521d0465187310f9e31bc29184a90bda09045e181b5182a19ac19682ed0d9622a4634c7590fda0aa259cc73f0e7a1a2a120c2790c620cc4120865b24aa1f6a3e7c73b008a2a1c05e825900222ce212cc1a90e7e1cec653873d19521d0465185b507260e1c12c85ed0bde31bc5cc8045150e31a40cd87cf036a3054196816916060bb40238ab10a4e035c08b82ad24da1e4a3e7c73b0e7e329c3a08ca304b217b463785ef17320114543873d195216d41c98387178618c468880650f9d31a639d873f194e1d0465182590bda31bc2f78b99008a2a1c39e8ca90b6a0e4c1c3866b182a06d40dd8bc301221f3a12cd2c104b11f3e0b48b0284b31f3c95d873b0e7e329c39e8ca90e8216ec2da861904b219a464b841909d5096695d87410e7e1cec6538b9905e2186495f81a904b11f3e95d92bf0e7606a439f8ca70e82199c9608b990c320bc412cc73b0e7a32a41c385b5072605a458183330ac2065c9628a870e821cec65184ad04fa1cf4654873107220dfc10487cf0fa21d643ad88c30ee6200438780c306ea024c12c826918d14b163a0873b194609f439f8ca70e62010c1048ab10fa6149c3ae88af0d954b0610f92baa57f174c3a0873f0bc2084430952bb8e761cf46548e5925264ac672d86ff1cc14abe95283a6a3f7216c2e44c9d8a321b2a620c5c923f610b261fc73f0e76329c39e8ca9071a0e1c333866b05763052614c7a7118a1e4a604c38d070e199c15d4bb9989a1bac64e4b83871a0e1c15d4aed87220e1c00481c10c37002c1284091829608cc31880650122344230cc61b0b961862555c5e71cce0b0c70543fd8d960ff453fc8af104f2224413469387220e34303c22508a700348e8417d8e821cfc39e873b0e6216ec2da8c43187e31042298c290952148c2f686070d2605f45dc82790c62196c442875b104a29fc1fe44f383520aea0bec73b0d261d0461f873f1882114c61485ed0e7a310c1c6838709e619ac604817d185a18bc72c82bb0e821cfc0e181b50c3529fe1ce84ea82fb1cec39f8c41255e2aac179819908a630a42918741187e12a45c18061010a01f45768a7f04fe4aec3b887730eea1d643ad875d0f4e1e54401885302fa04525c1c73b0e7e310439e8c4309e619ac60492af15560bcc3a08c3f08a630a42f68523095216fc2da8391070e11b4128839d035206d41fe8b83105609f410487610fad13ce39d873f18824abc55582f30d261d0461f8453185217b429184a90e7a310c39885bf0b6a398c365862f115e30b43ae882707fa13cc1ce846ca55f1a4c95786070b7616d4275929d170a0022957c6930c0e1cec3a08c3f0e7e31042298c290bda1cf462185bb0b6a0e341c38bb90c623964731866b181213ac15d85d1001e4a8610f81ca8d271cec3a08c3f0e7e31042298c290bda148c254873d18861cc42dd8393071a199c3498bb904f218c4198865b110622143ac875b118622ac38786cb0aba0bcc96a8c2c8d271a4c2e7873f0e7a1d04229868b0c36199c39d8391070e06d4128800b09e630dc55544f380c21cec3a08c3f0e7e31042298c290bda148c254873105e61b2c455875b09e606643b98aed00f229fc13f80c489e7018439d8741187e1cfc6208453185217b4291873d18861cc495b84f30c5e29fc03e8c2c986f4a7400446938e761d0461f873d18861cfc6208453185217b472c862f185a18c45dc86670a4616ec1c9838d0d26018403e808514fe2bb427982f325a91a4e39d8741187e1cfc6208453185217b46ba873d188639643178c2d0c622ee42dd85b507260e441c6838704a205a457692d503521cec3a08c3f0e7e31042298c290bda148c39882f301ae1b2c60488af036a1d745c187d304fa0822303c73b0e8230fc39f8c4108a630a42f6873d188630dc3348693186a004c5c292a11772181c3188e58986b0f0493485d51cb51a4e39e873b18861cfc6208c370cd21d0461f8453185217b42df85b5071a0e1c61a8c2d08da018495886071cc618c45dc807d010a29fc576869305e20bb49578b82a56316d42df873b0e7a310c3a08c3f08a630a461a8c2d08da018439f8c410bda39643188bb900fa020c0428a7f15da1a4c17882f317062aac0178008986b18bc1cf8e289673092404546078b9e1cfc39e86888c03181c30085cc906f0ea427544f38e7a1cec62183330ac21d0461f84ad04fe066c39f8c410e620e4c27946938e7a1cec62183330ac21d0461f84ad04fe066c39f8c410e620e4c334851f09e71b2c45488ab0eb21d6c3d3877310a2056c06085a5024205d4049928b1671114e39d8741187e1cfc62092bf0bde2e0c2f5873d18861cc496292cb008e01145558a7f0332149c2568693185a157431792b100c203143b887730eea1d643ad875d106e1e54429845308a204542d2839d08f230d48d68c3b0d7a13cc73352b18e761d0461f873d188618bc688806725611a4e39d8741187e1cfc62092bf0bde2e0c0228a7f008e2aac96592c50b7e16d4960846d07520eac963869317720194958d29b15d91a4e39d8741187e1cfc62085ef17061cf41c8838704a2)) (q (ReplayFast.packedGroup 6 0x16ec2da8393071a2ecc236839d07523324334851f09be03649698ab8976705fc120800d02f21fb490e8cf28fdb1d0439d87ec8fff4a4c68a47ed80ce2a4c01680088fb717641e047ad84b209020bfc00d0e761d040bf87db0f5a307c06b8c3715711f6e00687410e761cfc66f87750c3248746cd47ad835201043ac87db0e761d040da820f043e2f24349873d0e761d04670833302f216fc1c9839101aa2a4c032827704790b9e28782db0d7905fe2df8391072605e439d87410e7a33842b0819700821d643d3815d0e7e337c19987ed035205fc60f80f91526114c06a42ad801a002207cc7410e7602f403280f9179105fe33582ed055903e600681b5009a4a7402940418e761d040cb873f19be1e4c0208ab90a4e0bcc08a40418b760e4c1c6811f0e761cfc3a08cdf00820bc407c8bb280831cec3a08c01183e0104669873b0e821cc4454873f19be14641c68387186e003465382bb0cce1b2a07cd29d197d010639d87410ffe1cf46708333032e1cfc66f873101ee03ec07c8b6b02fa0b9c1a983750e761d043d6819702f21cfc66f85bf07260e44644920b1526010406a92050c32024c6ba8d0d029a05fa905c7410e7609ec5d98cbf80760022644c7410e76010c0238a9304f62eca600c7ff0f5a1e4c39e873b0e823384199819702f21cfc66f87310b7e0e4c1c882ed18022ae465f85990a32148c6698c89194603dc07d8b6b02fa0d4c1ba81830126035454987410e7609ec0238bb2a40b01040218774997f1cec39f874119be0bb439e8ce10cd61cc445486cb0f26300455c8c37194f00f401d877498030bb40cb852701ae044a0bcc00b02f200225f3d2a91af91fde39f873b23611f4e44487d28f2b06645f347718e7e1cf49024763915a1e52155c73d0e761d04670873f19be16ec2da838d070e0aaa3adc80106e90aae27582bb19920aac60f44a38ba218420bcc73b0e82128c6538ab9002e1cec39f874119be0bcc29387310b5a0e4c1bf8019003a006c016802b03221dd430c8b6b1b363524905817902da1a546e086c9114e1d8c3fb873d0e761d04670831d18ce0c9c18744a38e761d041c8837f1526128c00b8019003a006c0198c8909561dc42f5875b04d230023adc73b0e8216b41bf839303222dac39f8cdf194e2ae41798527033201843988271012a0314692877324161d6c34a88ab0d911dc639d87411526128c0198c890956006c1c8838d044a06a439d8741194e2ae40cc80610e7a33841248bc9066209dc11e80c50fb623143b844a38e761d045498bb304f6329c55c80070e7e337c17985270332018439e8ce10e6216fc2dd85b50b5a0e4c1c3837f002e006400e801b00a606445b584a3018a1dcc3ad87951156045490580e701ca1a54669817d0d921b1c2f586690cd6107c6648c1f0752130c14a808902920592251c73b0e8216fc2d684a3093232fa960c199022e031495cc795115a1dca905c7410e7616ec2d6838d06fe144c16f8cd301d205f2653d29d18dd1fbe46687ee99470e4c1c685bb023d30fe4588c2990ae1e6260ace3b08ea39320aec33302b92e6633592b896070bb436547758e821cec3ba85ed17311dd63a0873b160632223aec75d0ee91eae46687aa8e931d2440c83ca97cf045c614815c97871d0439e873b16da18bc5b5489b9176226a558c5d70d1509663a0873d0e7609645588ce0973317cc5d94b938bae07325a6ce2d08863952581c5ef172505ee39e873b0b5a0dfc1c9819116da1cfc67187310b7e16ec20f8d491c4a38ec6cd8c8d02f60fb42d286cb24f62142558c63317952a1e16f829a84b31d0439d862f0c6a2f22120cc150482199c048806104b217ac39f873b194e1d046518731187e4a7455881990a4e1b2c455875b0ee62c0c01592bd150d2c0e61f82590482173c3a0873d07221cfc1c6837f0c2617842ee868b16060b7c14a801f24352c0e1c382410e7e096439e87410e76328c5cc827d194e17ac3338c150e6230fc94e8ab10a4e1b2c455875b100206646548b4d0c622f0c2da839302fa0a7c113831d17ce05941a88b0306660dd260ac73b25821cfc65382f117324b2c00442ab8cd6482a120c2410e761cf46548387258209642f5873f194e1cc42da8393071a002494e82bb1562305414e852705e60c74155816501ae2c0a155c66b065a0aac36587ed118a22a2965c73f0e76329c179802f15614b2620c83be99370e9c95981b0969b2d3461fd2c100112d36960825904821cec39f873d0b5a0e4c1bf8019002e30fc6cf8d510322398c5a685cf02da1a2c3448dc5186e2ac407280e702fa326c963c29509860522048d2c104821d0439d8ca30e7a32a41c3839104a22f0c9638a8701224a6c58152c787224b042df8393258b474406a52c184b2090439d873d19521d04651873f0b6a0e4c1c88387001609445e186311a2205a45818065150e4aee01b80390c3131363b0877884b309041c8838704b2094400580090032005c39d873d1952090439f8ca70e82328c95d8b990bde00249608dc1063a31341938c371562149c17887310b5a0e4c1bf8191169a30fc1a686cb061e496445352c18e7e1cec653874119464aec5cc85ef0b5a0e4c1bf81210032005c6cd818d1a9205b45a652bb8482096492ac387072209441c68225192f006c637c00b0011096639d873f194e1cf465487411946) (q (ReplayFast.packedGroup 6 0x107c71d8c8d07d6196c3acc44d08da32a212cc17f0e7a1cec58f81970cce1cfc67180410e620e4c2df85bb071a2aec08f8259083e010c02387ff152a2edc030827f095a17bc17880c50eee143442b8cd51162327212cc393071a16ec39d873d1576047c3ac8c210cce1cfc67180410e62323425485ed0a462ae45db827d05e21b2c45588ad110a196c5768259171632a255cc73b0e7a32fc55d47a985e20bcc5db804715750ff625485ed0a460ff23acc0850e7e1cf4150868a810b1cf439d85d70b9e1ea40058ab90d0e30845708bcb010a2c7c004873d0e761cfc6718041253a2aec06b8d750bda17bc6468033176d0216005873d0e760e4c2da838700f202140b28a9500121d6457dc54f08712b8639d873d15721a1c61085d70b9e1ea400585d50e7e338c2df85bb07220e34004801d0036107c1128bb70eea2b8255cc7a900161cf439d8ccd15720022570c1ab1bc922a6119808e8f53175439e873b072616d41c388a90f5205a45e58ca901f201ac58f4ab9803a1cf439d873f19c64a7455d82f30332173c2ea8667008216fc2dd841f191a12a42f68019002e35d471284d702f529d62e784de8eb31cf439d873f19c601041c985bf0b5a0e441c6837f003a006c00c8017044a124c0c88bb7198a2db42f780971a9105762b0815d0eb21c3a3ffca7501221cec2df85b507260e441c381690ffe2ae412080f902b603540c280090e76056c01a8ad98a1a041207cc0f904811ffe1c385b5072605a43ff4ab98f52175439f873d0d120ed40044a69801e10141df47ff94ea02442d6839306fe05fc3d4824104b2344471484451ca2153c0a187b303211ea62df85b508d91e9e0cc82f30a4e044c61f86ca8eb3231c42b87a8846f0e5c9534159880a013a048c73f0e7a0e441c6929302b2172c2f385df0d12089400481790b7e16d411b8259012209e61da846c846f16d41c3839302ce010439f873b0ffe1e9c72c41598b6a0e1c1c981670cce010439f873d0e761cc455c8b150482129c12c87ff1a2237a458e8b1f15c2056411b855d04f229a43ac870e9187179c2ef8e0711071954705475991861d64441865b0bde17b456c804515f52c562df85b508da2be62ea85cc957322a42e642ab85562c5457c813115a90aae1558b43024a318a549c6551b8129d6949817891530e441c385d704a120fe2f382688f67122c21d47618ec21eca3ffcdc51a2205346bd47ed8bde0bc492b865a8f4f2c742f78ad88ebf101402642ab8256048c5b2417987220e1c128415b82b229a40358a7482b3019c0348ae080831d0439d85b507260e1c0bc804102d22c6207cc2591a21010615581790b7e16d43d380f9032e1cf439d874119c215841998159199201043af815b02f20e441c3806b17924a4c12840f9832e1cf439d874119c215841998159199201043af815b18122ae439f8cdf0a4e0bcc41f80d7183e16ec2da838d070e13ac15d800f0bb203e412087ed077d03e639e873b0e8233842b0833302b233240208c0915721cfc66f852705e620fc2dd85b501ae307c1c6838709d6003c15d81970ebe056c0bc85bf07260e441d480f9258a2a4a3afc2ab02f216fc2da875f0f4f11a4048475f8e7a1cec3a08ce10ac20ccc0ac8cc90082302455c873f19be149c179883f0b7616d43af866701ae307c1c68387057613ac2ec800f02f210f41df87a70fda34423d3c73b0e821cf4670856106660564664804118122ae439f8cdf0a4e0bcc41f85bb0b6a199c275838d01ae307c1c382bb0bb2003c21e83bf02f21bfc3f68d1c8ebf1ea43af88c70f4e1d64454873b0e8205646648c0915721cf467085610666010439f8cdf0a4e0bcc41f80d7183e0aac0bc87310b7e16d41c883870d961c3c234824104b209440da87750ffe05e415585b50b7e11a4120838707220964128800d0fd9010602080e30e821cec2dd85ad07260e341bf8121031a2dac0928c0119b10566155804101c61cec3a085b50b5a0e4c1bf8159024206345b581250aa233620acc73b0e7e1d0466f873d19c2010407183330ac216ec1c9838d1766147c0cb82f301b20562155c7410e760aac5cc854f19b12e6629f82ab0296051c18e82ab8082038c3a0873b0b5a0e4c1bf818d16d60aac66c812518122ae4072817d1732035c60f8dd10e7a1cec3a08ce10dd60a546334b998e761cfc3a08cdf05e6149c39e8ce10666158441fc19702b305643d387590f26045a155c04101c61cec3a085bb07260e345d9873b0e820aac5cc8cc901b23592155c2ab107d302602080e3194530065cc8bb3823e2ae241fc83f00112e6639d874106fe16b402080e3072606345cc8b6a85571cec3a0837f0b5a01040718393031a2dac0918c670e7a1cfc2dd838d001a2ecc08f8ab9001e0394155817d052a1a325d9c73b0e820dfc2d680e3072606345b585bb071a047c55c8b9981ce130c669483f8e761d041bf85ad0082038c1c9818d16d601040b68179002e33bc0a68d208ee3174c26fc5dd0b9905fe2ea87708083137c0bc8041171633ca020c0410e761d040bc8387072205fc1288bc909be08ec5c58d8a80831cec3a0817f00821d64461873d19c20ccc2b0873f19be1cc45cc870f1812307a26fc17f02f21d0439d8391070e09041288bc904b201ac688417f82fe01043ac883f0e7a1cec3a08ce10ac205e439f8cdf0b7e) (ReplayFast.packedGroup 6 0x22ec43b4bab8bda2eaa039c3930b6a0e341c3837f053e0b7c00f8185001201cc05a4be790ca1722039c07302812f4e66e8bb10be6321a5e5c5bf0b76107c5e4c01724591bae37886eb00852ef61c6837f053e05240c282de976f2cb465c8bb38dca32da5ccc4751c812cb639e873b18a2315c3718c5494ef190c53b809716592db6324864700812dae42f91da96cb069c925476d888e1db25a1c7410e762d5c5a8864516552ce62f68cb4963f17248e383ca8edb09043a0873d191e190c5de863119211d2e5ee8c790c8a31ca029c16d014e00143a5876c80a3014c00380508f37065c06c82ef022d01e608b83fb00f21e6a58ec34302d1196e39c827d0be2196a58cc28b01a91cbe2c4872e962b2f4c8fc8bf896070524266859103212b861a38716957712bc9424ab9896e15942e14a95834203dc0c848ab897e0352342c6850ada1c52446c73d060219f436d4169833e05a2443c01902151c36199870c910b003c2e892c8907f03ec17c80848fff169c2d584688faf14ac2c684b10b851e661c48379107d1e5600f80b28947001491e8132810b14bc08f4043870e0e342da85bb07261cec39e80850f32128c55d84eb0f2a010c6668169163e037461082bb001a30da251c4a30087010c00b8799010a35f4004800d1109128e3cc80850e7a1cec1c985bb0b6a0e1c275879502d2128a3d4c25104511e5600587948f33003c3cac009002e010a3bcd23903b11dde01980088eb311a41de459f84ca08c2251cccd01b22c7a1fec7410e7e177c022c4030945010e021859f081e167c1fe8043010a1cf439d873f19c601042dd85b507220e341c382bb0eb230842f78bb7044a1014023804509d62aec06d8ccc8b3f0ff439e873b0e7e338c0208c8d0bda167c3acc0851cb6379439e873b071a0e1c58c459f80821cf439d8c8d09521cfc671852300860f142f683fb1052215c45883fd010a1d04398838d070e177c30885d1057622145818c208b3b0bc410443fd801a0ff226bc5e323b90ff61fe800884b3116c044417b8ef201e6404882a80870ff439e873b0e7e338c020825900850116042873d0e761cfc67187f717cd010e39e873b0e7e338c45587a911562c5457084190b3a1cec39e8043152a066c02288570eee030c062817b111a20243eb8887111222bc39f8ce30e6201e45db8047043e2aec29388850d9505ee03080410e7a1cec39885bf0b6a196c3ff87591c3d01e610381d102f5011639d873d11562b8458a873f19c61f540bd81d104362edc1788206808722ac5708419162a021439e873b0e7e338c1c985bf07220354022804300c22edc55d82f10332149c26b8795199a2ae45e58079163e03642cf811706561e64610885717061f540d4820895731cec39e8ca9010a01043198e631c522ae46bd4795810a16ec2da84ea89af1cf439d873f19c6149c03080850b7616d403e807b17962c7c19784d70b3f03642ad87948b3b021439e873b0e7e338c02083930b7e16ec2da83910b3e167425684a7152a32a406a8045008601f403d8061176e2aec5e58b1f05e20cbc3ca80d909ad2c666ba82bb054a308258ac0410e7a1cec13e827f176e011454a48ab91562b866a48e3b0fff1cf439d85bf0b5a11fc3ff4ab9810a1cf439d85bb0b6a0e7426c84d691571cfc3a08619043605ee2df85ad07220dfc0bd4885810a1cf439d873f19c616ec2da838d070e0aec2758c210cda33323ffc4991989135e2758ccc87fb16b41bf801b003a16fc1c8817b893209a439e873b198a135c020415790ae1dda042c73d0e761cfc67180410e62199c0ab85eb010a4a7455d819905e6149c36588ab115a1dcc0bd806107fa4af454a43fd8e821cfc016802b0c31030613f84ad018105ee39e873b010a05ec1fe8a9489af191c60343fd808209fc398873d0e761cfc6718667010a4a7455d82f302ae17ac29386cb115622b4256877303320e4c2df85ad07220dfc00e801b0032005c0618191093209a45b68cc50142301a0bdc3930b7e0e4400b80d4810b00240ab85eb010a199c39e873b0e7e338c02087410e620e4c2da838700162ce40b48b1f032e05ec64686190952148c01d803715762a54179827f0d9622ac4568773018a01945768bca82f71cf439d83870b6a0e4c0058169163e065c00681570bd6199c39f8ce300821cc41c8803d00722aec54a82f30a4e09fc25686cb115622b43b980c500ca09445e541658e7e1cec2ee86b882af05941c385b50726055c637816882cb0e1c2da839302ae059404286670e7a1cec39f8ce300821cc42d6837f253a2aec0cc82f3003a006400b819116da1ffc64684a90bda0ff46ba8d9b073a039c0728b3902f6335462184d7258e33323ffc01d0ffd055e39e873b0e7e338c0ab929d15762c7c02083930b5a0dfc00e8019002e06445b687ff191a17b46ba8d9b1a920364073816d199a33546e084c302851ffe2df85bb02ff05fc20f41578e761cf439f8ce30082055c12cc5ed0bde32345db803f0011055e63788850e7a1cec39f8ce304b2149c1798b1f032e199c39886cb1162215c3cc811501c622ac456885102fe38946ba85bf0b7616b43ff8d0d083e38ec0ab8c8d07d616940bd84f10d2633548d88512910b1cf439d873f19c6199c12c82f30a4e1cc436588ab115a22140bf8e25008216fc2dd85b5176e09f463787ff1a1a)))) (q (q (ReplayFast.packedGroup 6 0x310c7308e6b0caa1dd467587410e6208b45ba825518721c9421988cb193a2334718884d07de16942248c6a962f0e6465380f90bba172c39f873d072616d42d6837f162e14fc2a88c8909da1adc28784c3053e06343448309190639647038e5b190b069c5ef4c838e7e172c39e868917961a4c642873f0b961cf434483090c460e640d38c8304a6089c6648bdf0b92217445d88190f860f340eb83ef1bda38ac00a81ca9993069c2e583990b92217445d88190f860f340eb83ef03f638a46f480150781320e1cc8cc910ba22ec40c8c8299130e642ee873f0e760e4c2d6837f0d7a0af416d818d0e92381c0d38c8904a6076c3e587fb10ca488c72c4c898a7e177411883092366396c72c8bdf8c461bfc91186f924a6217a3a4c5dd17961a4c3a48bdf236632167078e0b0caa1bfc5e94bdf97961a4c64447498bba2f2c349873b0e7e1af415e86230732069c62181a70eea1cec39f86bd057a188c118829523661d245ba864317bd1d2611687750c462db43228bd30e9210cc61c4749834e0e6464e8c850dfe1724715885d07de1d22642c7410e7e398c71483ef181a19ac6424c9d8b962e141df4c83879e11bc61c4b1781f217745e58693099a132c276850f193a10ec21c8b1717c302bc0048279801609e258bc439087611bc1bf85ad072606341cc85dd0e7e0e1c11692770c46320c70383cf1036227c43c8be10eea191458b8bac9907188c21d846f19052ed63ba8bb516f9327607c84cd09da17745e5869319ae327460a87750c862eb43718bd299af381c6d88e031c16150c32a8bac99ab19547204cd38eea1cfc39d86bd17520af4322864319712dce5b98b7916e9331603a8250962f1d0439e86450dc62f4c5b48b17024a370265cc399247646d23a5c7410e761d2a61cc01701752ece1cc924723691b9e373873d0ca22cb43758bb2917b227c43c47ad85760a6a3b6c8b70f6a06ba07cc73b0b6a16b43b684c9099a14fc3d68cc506120c74113855101f2392c7238e011c82188c38d81a70086010437d8631117a26448e140f98bd2005c1cc83930b6a0e1c0048c6f02ce31946698c3904f203e438d8e13034e32e213cc5bf0b6a09e207cc73b086e02ac07c815b048132e66e68d191972015c91f4c399ba2347402b8c3899a72e2c08280b1086d30e670b81a71cea1d041c6837f05be36a427a82c30dde05f43218c38998b0e341bf822f053e0b7c00f8cc48f5b005c3d64cc5801231bc6624ccd8e361bea65ccdcd1a32487c6c0476d8b7616b4289876d1c96391c38d8043008233347204cb7817a02d23b6c5ad0b76144c2f484ed196e32e43b68e130e36010c0208e0b199b2e2c631c62f04811eb66378ccc8edb0e6400f8c6f199a094c1138b8b18c610dc31187ad08ea0f3c40d889f10f2194438d8d190eda399a3d6ce551ca21c6c3d64c6384a6069c1cc801f001211bc05883cf103e212c3e481db03ae0af40fa8c63020533360048cc50459332631191ce998b0e441c3800d04a132e600f8c6f00120e441c3822f053a07041284cb78b5a16ec289801f0bd2002465b8e169953395c94a8ca8996f069c1cc84ed0e821cfc6628cb904a639ac911885d117620643e183cd196e075a662c39908de0f3c40c8cbf9cd622ec42e922299731d0439f92bb016d32de1f481f50c3132ce6e08e4d0c4e017c2a184309953017c3774ca78b7e16b41c8837f1ac234dc69f8ca70bba09a424c8d4904620c746948cb30a7e32a418486230bba35241cc81a70e821cfc39d86bd057a172442e885f1176227c40c87c3117a076c0ec86fb16da19141e58cb58be632ea659c7410e7610ec6a384750a8632cc5f64ca989da08c418486230732069c3a0873f0a7e172442e885f1176227c40c87c3117a0f3c1e686fb16da190c5fe85f303ad329e6b08d591a7e0e6469b81a70e7616fc2d6839106fe09a424c82310c461c6c1848ca70876351c23a8cb9063a150c6944ca78a7e328e37d91c3117932763118c82991b18747354c8b80164a6a641c1a7073247225d6c7410e7e320c66b85f317592dd63a0873f16e932264418c2698fb0e64624c1a725211bb639f869317961bb461385f10bde3122633c6551b3d319601d8c638e821cfc01e861898af488c7354c5599862fc4623c64519752c563a0873b162a2faa621c253252130fe6178c3d8d3232b25d4c741175130de16b810a984f1dd43a0873f17a61b943768c650be6311a5e9c7410e7e1cf45e94be196e62de43274bb58e821cf40e9864517621b8c5d64ba99752333c63e47758e7e1cec0208775176a17c46454bdf8732076c3e487cb10961fec40f88810796193c2f685f123d12de62f785f117c12dce39e873b16f62de43718b7296eb2ff45ba85f317bd30962a784cc984306140a44c1f8caa39aa604c3930b5a0dfc2458023016e02ec0c6850d001200e41f046ef87324732374c6e90dde010a5bec7410e7e2df461e8c250bde309a5c0c00d1be12df63a0873f16fe2e042f68b7c980f003c90e4c01a42a07625cfc00d24392e76004803502052e365ce8b9f0bda2e325dac73f0e761dd45da4bfb8e36194234dc73f0e761a6a5eec7410e7e2fc45f785ed17b92fe627a8d9a97a316b42dd85130e821cec73a8e4b252a36a427a8b1599621914655469b962a1a6c34c869717a11a6e39d873f162a05f434d8bfa90ef) (q (ReplayFast.packedGroup 6 0xe4c94585bb083e2dbc0078009005a1d2c5b88b2b1b8205b46cd474b872601cc049928b0e821cec23f8a771b6e36540b68b2e87b70eb403980930b7e16ec2d68bab1c26177424c8b390e96107c007823100e6024c1c9831d243a4a2c6d88d8f02da2d0a1d6cb8d075a2e9434a838d06fe0b7c2868027046208b4039809307260c7494583db17512e962ef869b07aa143446587491cc10f6e2e5873f0e7a16ec2da83d707b6132434d8009052a2e145de43ad971a01cc049873b0b7e16b41d6849916722fd438d8e16906f153c21d43ad80e6069c5c68695045a08cc11880930b961d0439f873d0b7e16d42d6838d06fe0c745d2861909320fa45e782bd05be0a540ed868b0f921f0c58b884b1176154440f87b7086e20dc276810100120eb43738bb5079a3784721928d1ae120de2dd85b5106e13225e7c5ad0b7e01cc04984990b961cfc39e873b0d362f2c576847f0876392c261871b0d12010c6028bf70cd2390a5e5cbcf17371cfc39d8bf50d322fc25c6cb8d0bbe16b42df807301261264118822d0e760e4c18e928b17562ce470b8db116861c6c04a816d1522363c5cd921c977b1a2c2754bb58b7e16d45d6c24908d92e365d2869500e62eac7038e17171a1c6c1e987749757095c0394ba9820a002401e83e0974b1a542f448a190fa22820d9c1a5036522fe43e88be97431a745be4b9b872616fc1c8807501a92dc63a0873f16e22fc42f78bee971f1cfc39d8bf50d2e2fc25bdc041180a17bc5bd4b8d8e7e1cec5b682571c0e384c70b871b0082330c2f78ba2969f29e404b8b2e95172d3c04a8a8a96ff11fc71d4b798e821cfc39e873b189e32ac6588cad195e2e6c2f786e51cc12dde61f8cb091971cfc465474b81260dfc1c882690b5a16fc24c87410e7e381c59c874b0eea2dd43228cb496eb1d0439f8b8c96e7075c30f921496df16fc2dd8c07083d2ce623f8e00962f16b42df80730126126439e873b08762bb45fa8bf317da46fc3718e7091972dd45bc8b770bda2dba461c73f1196230a576c47b08fe38e2555c6ff1c852a8653e80951669232e39f8ba9199e2eaa424c8bb103211ce1cc83ca80e701cc2f285e1109235846a48d590e3611cc020484980e617942f385cb0e7e1cf41c985bb0b5a0e441c3837f04ca0084116823100120c7442482d7052a144c0c6868b099202cc9048cc491872ea463f85ef171d2126576829a8f6b020c23646e787320e5c70f4279836603e62e492a30f6902460d28c9a80e703e42f185df0b6a16b41c6837f0dce01cc2a888490122358470b80230d26122c004843704f2008c00485df1cc20e4c2df85b50b5a0dfc5c5818d1b5202d4161807716fa0eb423648498dce16d42d680f900e615442f185df071a0dfc6ac8e1300461a4c2458c09001210dc424827985be143413c84c89093008c00485e30bbe39742e58741072616b41bf829f044e48c47338b8b0caa06346d28b7f164602d407280351541024637385b50b5a03e403985510bbe1c6c02080910ddb3524239c6551aa1024603985e30b7616d41c6837f0046122c004843708e60b7c28684c9076a002c04884ea88e701042ef817d11862e2c16184730caa366a039c39106fe0c7490d80230012178c18e823100e602c464581408dcf03e42f185df071a0dfc2a284cd07aa0f74286800905be0a6c37688491c2e398473a86e71b51212607c84cd07aa14342f1838d06fe0b7c1eb843b0bbe1d2472e8dcd1caa36945be8543175a195455547498e3605f43ba8e070586366a376c391071a06ec11246e785862df2327cbdf1ccd15161c8837f063a08c45de826888e7178c5558d9e83fb187443040f9994e03e42ee81fd063a11cc4248e4a88e7329c07c81fd063a0a7c35b82bd0462094c2ee8bcb045e0e642398e171cc2069c0ed87c9109620cc61284cd1cae14fc94a862508522ecc21e83ef193a38c2239c399194e03e40fe831d053e1adc15e823104a617745e584731c0e069c0ed87c90f96212c3fd883311023094311823104a608bc2df85ad0922305472686e70a7e10a421e8c9d1cb2110c7124473863a0a7c35b85dd17961a4c118873d0b7e16b43ba86ed184e1b943218473092202c43a4814888e72e842f88c7683fb329c07c85dd0b961d0439f873d0d262f2c0fe8e4b1c0238ec0d383f108e614fc42483090c9e130c344854490932f2c3498e3b19aa309a327c53f0bba38ec3a0873d061246cc2a2ce431c822f7c37f8655149111ce2ee8e3b17961334265843b08721adc5da8be10e7e2dca1f8c7751b6e392c39f85bf0b6a16b42a884911c72150c5d68643167231c20fecca701f217745e586930d2a172c3a0873f0e7a1cc458b8ceb1c2e39843ba8c3909da1adc2878b7d1b520d546448421183e2f4c2a28bad09861a247358e710c3a1c24383884904a6193c239847d0e4a232c466884d0ffa169492783f103fa2e42327c399079e193c45e881a90932f4c3a08b7503a647a43348ba48a8b155c2bb85450e4a212442b88ce9913385c0d38ca91ba130e60d385dd1cc22f2c39f873b072616d42d6837f0d7a133415e82db0aa2063473586550c3a30e411782310466094c0ed87cb0ff621d4440863b0c9e320e21e8c4388de10da61cc5dd1cc239ac32a8bd30c3a334c39d873f0d7a0b6c6d484ef0eea15f415e81a707321a548d98e710e0e) (ReplayFast.packedGroup 6 0x13b415e8399034e188c17386eb079d0b9e3118399034e1f3a0e1c399034e070c18486e9053e08c42e482bd04a621748dc91b48387070c29f8399034e0fc41738e5d0773188c38d8ca285cf074454181b70732069c1dc84ed07961dd4311871b0b92217445d8819079e0f345b683ef05ce38b21e5c5bf0b76107c1d8921c8773074454181b70e8213240dd877511861c6c1dc847f078e190c6ac8b91003e07ec5c080088773133c1cc85bf0b5a0f6c24c801f00120ee471683ef259e0f2a0dbc391071a06dc11243f1838614fc54181d1034e16ec2d6838d06fe144c16f84c9053606ec0ef868707e21d2472e43f187320eb43278e6e83870e640e18a8303a216fc2d6843b0872132c266846f093210f40bc84cf076613b434983cf102e22dc40583a71c4a38b438d877483871cfc54180330e76151453c86bb057a38ec0d383f1053a0a8411782310466070c12987a687e32a0c2a285ad1c7238ec8db81d1034e16d41c8838d06120c742a88db70996150c0dd83f1044a4a4c7218bdf1c81151639f873b0066151435d82bd0c4646dc0d38833063a485a419ca830e7e1cec01985450d7216b435d84ed057a188c8db85bf0922069c2da8551099606ec54686eb96da4a422a2c62315060744551829d03be1bac2a2853f10651bae2df85ad09222a0c2da85510dd6132c60a81bb151d2a8e8db85bf0b5a124454181d10b6a0c742a884cb099a06ec2768a8d15da305423a8e551a8e1c6c3498774951b07440d383cf1032207c45d884b105e1f2465983db03ea077c0ec82bd05351bae59686eb15192a2e02087410e7a2a2a547c7750c86309a546c73d0e762eda419c5bf0b5a12443a0873d1066397472a8e6708ea19540208a8b98a61b9465e4833a36e16fc2d6849103a2069c38d804300822a2c72685c9182a3964431862f109620cc2144a8b80821cfc39d8391071a1954728847519861b142f78e6317464a4c1124a838066173253cce471c76392c66a871b008129c61c9837f0a9e0c7414f82db160529b61c683870ba6173c15d829c8f4f37840fd81db248206b23b7c0330e7e1cec35d86b9057a13b465c46f390961dba173c1a70bb237c473381fb16e509e60d2827883c713d41e741df87220e340de8224837716fc2dd83af083d06de0df921c82f316fc2dd83ab083d040659a809714f900ce173803303c600240f0829b0376002c0ef8179045900ce1738391071a00cc2ef822500e7007415640338b5a16fc039809309320dfc1c88269072608b4118831d251604040198aed086e1bcc039809306fe0e4413487410e7606dc04b8a7714f106de3a0873b14ee2cba019c10100e6024c1bf839104d208b42d685bf09320b9c0fa87410e76267c5fa8bef133a1e9c01985dd1c2618fc925403380e6024c1bf839104d20b9c2e5838d044a47cc0da81b7237e002472d803317b91e9e080807301260dfc1c882690d2a1e9c2f585e882032db41c9807301260dfc1c8826904620c74945822d0b5a16fc24c82e70e821cfc1c681010f6a17741128249036e03540048a8f006629b412b8e0694db29b404a8a830bda2a32536cb510bda2d123dac2571c2504061c9807301260dfc1c8826904620c74945822d0b5a16fc24c873f0e7616d41c6869514da154421b86f314e20b7c5478a910d2e2a2c0808009170a1ed2548cb57012a2a42547cb53012a2a3a538c07301260dfc1c88269045a16b42df84990b6a08c418e869514da154421b86f307264a2c17385bb14e2144c00c8aa1a43a00ee01d810294e329ac39f873b154230f46584a6d8bd201cc049837f072209a411885cb0e7e1cf42dd85b50b5a1334265851314da0a54080868b0012003c2754a6d872601cc049837f072209a4118831d2516006490e8c650205014e02d805294d71cfc39d8a6b23ea05f2535c6970d3a30ca3d3c5ad0b7e01cc04984990e7e2fc42e5873d0e620e341bf869517962e6c5c782df14d62fac071829501f61a2c58b91bf179a2a8c26187a701b62fa2535c73d0e762fd45f98bd5171e1b9470b8cb91c95194627a8c6685cf0b9c2f385ad0b7e01cc04984990bca17845b786511cba391c23f83da8ca30b9c2f385ad0b7e01cc04984990bc229ac71d8b7f1cc2188c38d8a6d04a6079c328817d10fe491458f4a6d80e6179c2f08b7f0b5a16fc04984990e760e4c1188bf5063a4a2c6e08b57012a05b45488d9b004a0b5c5ce4a6b85ce2dbc2f385ad0b7e01cc04984990bca16ec3ba83db15da10dc53581e716fa1a744618b8b0a2529ae1c9807301260b9c2f385ad0b7e12641ed8aed106e4a2c21b8741045a232c3798099014229c453685f114d52dbe2f385e10b7e16ec20f8b39803648b2173c07301260e441bf826905cd2c7e1cc873f0e7647dc1e7474b8d8a1a8a1edc74116ea0f6c2f985ef18e50f6e3a0873f197617c463a43ad8eea16ec2d6838d06fe144c16f8ba111850b9e03980930e821cfc39d8393045a0eb417385df0bc6384c72e825711960f4c5b8847b1caa10dc41b86f3251629dc5bd42e7875a01cc04985bf0b5a0f6c1738e130bba126459c8b711c0d0b9e03981a707b60eb411887410e7e0c7417385dd0c32391c73a83e9073211fc3118b1e85cf16b42df8073012612641c9928b0e7e1cec2f4874b11962dfc6e08b4302da0b9c6cd474b8b5a16fc03980930932))) (q (ReplayFast.packedGroup 6 0x1fce45687f28ff323143fc484d90fa224a3d1c87d0f451e0643e8780907f227c4384767913e1d9a419c8bb10d1207e45b888e903322dc43345c990c617222d2c8590b49202e42985a4900f21442d24805909e1692401c84d0b490dd640283748eab200c1ba40058eaa00120c0c1950301030e0cd80c283b3069c0ec41d5834e07520ebc1a703ad0f3e1cc83ce830706540c1465b8952196a400c59115291ff62c38aba8e5f1cec39746858e7a1a123fbc73f24d51f8e39e8ae08fb7068c58c47d1834622aa12cc01304b102160d080848f9700543ed40c1833603023e1c1a525191ed6013928e8f5b004492840d5834603520b1c19f02c505860cf816082cf067c0b34191833a06420c6c19d0319198e3a086628cc31d04330465f8e82197a08fc1a1023d1b7e39f86de8dbb1cfc36e46db8e7e1b6a36cc73f0db1062e0ce818a831f06740c7472d8e761cb2395c73b0e551ca639d87288e4f1cec39347178e7a1c5a38ac73d0e291c4e39e87128e231cf438847a7834220fa3b6c34324ed081e10386eb86ea2004373c8ad0fa11a6e1ba85a524fa201a327c5c90eda216a24dc7fd06e912561ba8809100d0e4e063808a83bf069c90841db8b9246ec43c4165893616ac24a403b83be00ec01981651c96188c2e685d30ba21a6c6f08e410dce06940ed87f71c01076e02180330e7e1cec35d82bd0b92217442f88bb113e1f0c43881db04a6191411682330c7105960ef87f7007600cc0ef864f14ea0e6439f873b0d760af40b2850f09da16fc2d6839106fe1bac8e8849914e209a421d82310a7e0c241c98da91c2e35846e881a70edf095c23f805287270e641c9847f1a6e35446428d54872716b41c9837f03220e643d346eb806617342e885d314ea0e642df85bb0b6a0e441c68387001613ac15d825108da132c14e822d086e14fc184825308de1dbc37547a7879e2d0c40c881f1176212c42e87c90f4e484c6c7816d1b611e9e69b8d51034e488a3bac44323f91d2602e92288ddb188c5fd41df8b5a077c01d80330b7616d42e685d10b9e1bb416b851309d61322376c03b006617342e781df257e0e341c387ac83bf00ec01981df1c96391c38d80430b9a1a6e2e78aab1c81077e327803b00660e4c2df85bb0b5a0e441c6837f0b9a174c2e885cf14da0c2418e86ed243a002428982df031a005c24c826903be35646e68da50f6a11fc0b68b2a83bf077c5b6869a8ddb0e642df85bb0b6a0e441c68387001613ac15d825108da132c264829b045a10dc29f84ed057a094c2378cb90dd7385c7058e0f1bb206945ef43cb87320f2a374c8cd0fc51a4e38d8e568c9f00ec01985bb0b6a16b42e685d10b9e29b418e855109d6132a1f8d1c50f6d0f2e0d3877885cf0c240dbc233045d00ee01d81b71c021fdc53c417984ca008405d403b80761cfc39d80330d72143c0db83930b7e16b41c8837f0fee381c70b8d8f05ce05e424c82691a6e064423f8b4302da36c40bfc31d046105e601d873f0e7600cc35c81b70c46381c2e684ed07321a4c0bc817f0b92217445d8819079e0f3423783ef086e37f400b83b700110b9e3a0873d034a37649498e0f1c161bfc32a8a4682ff16fc2d684911c0611d41ed41798b7e16ec20f83b123a100ee173817f036e00cc1c985bf0b7616b41bf8e751cc2385c2e683f10932358421b883708fe05e40c783cb0a260b5c012803300750f2e0ef87410e7e0f6c32781dd162a2f7434b8c4685cf06dc0bf8e170b7e16b424885bb1cea395c94a82e7053e0b5c2898da917a213d45f581dd16f1077e535873f0e762dda0bfc17f079600cc1c985bf0b7616b41bf85cd07e2126421b8837031e077c289802505ae00ee004803b03e1077e2d6837f0726063c0bc84c90766077c328c025186d077e39d81df0ca211fc6ac8d3b0dd61c6c1f78c8083bf39746cd871b09ea077a328c5ad06fe0e4c0c7864f0e3635646e68da51c5a05b41f78b448c9f1cfc39d8041198617b463c43f180660994010823103de0c741f843cb836e381c709871b110601020bfc1b70b7e16b4248817f0b760b9c14f82d70a260f2c3748a8b0c9e19445fc8e5c8ca319543288e668dd7356427a8d248dd32bb423a8d468c9f1cf439d8caf189e1b94658417f8e7e1cec2df85bb1c0e384c701871b08ea010466186c50bda383c0bf8c7887e300cc1c985ad06fe099401081bb00120b5c0c6803701650f2e0198265004202dc0f783ad806e0022173c033072616ec2da85ad06fe0c742a884cd0a26009416b81bb03e2063c55041df8e760104658847f0dd9071612881c3810600220ddc265004207ca0dbc1c31c9606dc01981a703860e6439f873b0d760af435c84ed197e0b9a0dbc399038616ec2d68e61036e13b428981bb079a206445d885d0732069c62b41bb87de301c71841b783a22a0c0e18e75036e39841cc81a707220e341c3837f099206ec1d688c30eea1a7464685c910ba22ec3e181d9236a07ec1299265045a071490e41b7871a0dfc0ef81b7150d070e39f8a8300661cec0e18a790d760af471d81d107220e341bf83cb0f961fec43283f1044a1a4c0dc854584d208b21f8c6231c76069c3a085c90dce17646f08cd503f625aa1e5c1a703b60764909825303f634fc1168de1038a4742173c399034e20643e183cf16da076a0e1c73f00661cec0e186bb0d72) (q (ReplayFast.packedGroup 6 0x222472e865516d102060408afa911300ec26b85cf0bae1754311817d09162ed42378033152638b46f88e5d072e06948fd91c1240622f4940825304ae08b4709823311112a4e26b85cf0bae1754311817d09162ed438d80410caa18bc7128de504820e5c0d280810b92326c5494bb59aa235846ac871b0082010c32a86ff1a92173c6aa4a9180360022427c05b246d02062df85b502fa10cc26583b308da133401e85ad06fe06440a1808100120f6401d41c587220e1c4278251099a020c1ec800882fb00f441b81c50076135c21b8d3f044e05f4427c5d9176905f662a85ad06fe06343a08391071a0e1c128845b00fa020c05c800900520b7c0be8a910d321c6c6188d61109e2f2a548c5ad06fe06343a08e2d1be235647098397034a213c12b8ca882fb0e341bf82df152205f269fc03b0b7e16d41168cab00120edc5c441c587220e1c0e285d91a76094411741c5807608bc1188437176a32ac1c88387045e071421b403d806600f43da803a9a77116c21b403d807a143401d403d899a00cc69d80090a9e16b41bf803b09160f940c7803d020934ee013803a9a6f188459643c989da0f22694c4cf17e9349641992489a43133c1d24d1d80520f9268cc2490022072a68ac0330b7e16b401483e507c613b424b874b057a06ea67cc5bf0b5a099424b4cd9801a3362679c03319d533be72b84431c6133ae00e83e299c7135c733469f8e361a7a66fc03319be31525fec03308de337c5fe4b5396a618f23afc01d0ebd33860fd81d699bf32ac1f14cd9841e072a66bc2a5036103e607c87c31ae9335627682bd19a711bc65c4ccf83f606bc92081d68e9b0e6c3a64cc9857a330e150829a997f00746374cbb834a2fd265ad1df074932c643f85c9034a32c2659c16d014d32a66548d58996337c43768df8807300e405a4cafa56606ca656d24508e532ae1c8837f004600a41344ca99b9a014c6d24ca7917e1bea651c6230ea5327612b81d69937016c3a84c8d803a0f925fad2a5074907060e0829c95232a4469b8d59058634925a7c01d00112a4639d8a91169e2fd2548c73b16da2a42645d2b5100931565fe87410e7e1cec62a4c898eae46d25ffc64317fd321645088609903069c8e04c7f9cc21c6c72e463f8c7e172263cc46f085131de0d78c758f6e46e40ec4849885a21244174c05841e31c25fecb6d0e821cfc39d8bfd0c863012638c01b03dd232e4658b6d07b52d161f78b4498cf4b342394b4588e62d1440b4c6587de4a9a62bc2fb0db9314e29a852f0991313e2b7833902cd311e2b18550988300541df4c3f850e198a61ec02903e530e61b5818e986f14c429483de986719545a9863a984f34e469d85c2984b1b142fb487d8bbe21f260fc475085930562c984909813366c6cc839497f71c2c95a928296f7110c5bd4bf9899e2fde29f84ca97e30534038876723cd2e6e2e9821f081e2e6c0e583e3051a2c7a5f7c2c303b12fb62768beb899e13225f4c23324412f8619e828107292f76362867297ab0e6c5b24bd1888e110c76f4bcf8a6a047a5e6c28d0cc52ef645087c6975317845d44bb7897601325d5c2bd03b12ea610881ee974b20c42174ba3856e0a6a5d0c4bb0fb52e7626c885e9737174c10f840f0c292e462e583e2971f177c1f14b8d89da2a52550c41915412e2e005804e970b0d0438a4b8185f61b6a42dc47710b611ca5bfc3ef07452df612991b496f710bc5bbc53f16ed2de627683cc96ef132c26783a696eb13a41e04b738baa13a41e1485d87d221725b8c53f09da13325b7c3050db52dae34385da96a721b48fd4b5189d213225a2d1df07452d0e1f483e285a317841684b35a44a0e8a597d245079d0b4610c82d103e12cb6216883116d52cae25c8662963f12cc3314b19a48a0f3258bc6550bf12c562e785cc9607003c0264aed805229da570c76910292aee007840507812aae1ff83e29547177c20183e29543003c9344a778bbe29da54ac475079d2a3e23a83c8951b0b0c8da4a8b8f620dd253cd1e3086129de20183e48f9f1f3c1e64a718736110c6204a6d8a5a1b6a535c5d10b9923368f0842c918b0c2415e829e91870fbc1e648bb818e013245bc2a1115b1b1433a48ab81e21e343a7489f88c20f0a449c3670321223e23b86ee90bb21741f14889805207bc441c1f5035d21f61f183e9074521e61f4846f07c521c68f083a290d3203c41f863c90cf226c35148658bb20f0a431c5d9002a0f0a42fc443074d2176237842c90b710b41f4843d077d2166202801d0095215e223842c90a70a840d9485188ee0f3a03cc52500f11fb613e87ec909f192453b415d832e0572425c735256d1e6e290879a82b3003c0ac475f801e1d7a386c7350e1920a617e926290131cfc67c43a7872e0e9a365c7370d951b2639b86c88e4b1ccc39243a1872e0e821d2c39707490e8e1cb83a28d8f1cdc36341af834a06ba1e4c39907910f361cc83cc836306940d841ad834a06b2062c19b0189045e0cc811682270664089411583320452385c7350e151c3e39a870e885b0e6c216442f873610ba215c39b085510a61cd842888630e6c21847e190121f823fdc85710511ec642b87b0800b1fec00247918ff61e423c2c7fb0f091da63fd87688f4b212c3d2478f90961e3a3c1c84b0f051fa644487e88fbb22243ee4845915a2112412c8ad1049) (ReplayFast.packedGroup 6 0x904663423780760f6c3a0873f06fe08dc28f85da846f16fc01e85b506fe118c2fa85cf046e19543178bc4846f01042e783b1073616fc01e85b506fe118c0ff803b0bea0f6c90787410e7e135c63f8693073600f4907871b0dc637c45a681a5046d1a4e7188cef193e2e545a185f307450ec601d84d70bea00f472a83b10b9e393432a869300810ec601e83db1bc60dfc7118397034a17d490787410e7e176c72985c90c32204c1f48a1d0c6a0e8a1bfc03b07b600f490787410e7e17442ea837f0762378c7268e53034a135c72a86c5148a2ebc43091ed080a228468a8e0287630dfc02085d500760ec445dce710e36135c73743b187b617d401d81ff0ba217541bf92b1073600f490786ff1bf206948e091fb117a2064940801d04a600cc0f78e1703f6309426b8e7486ff17542e885f50caa4ac211bd1e5085107fe11b846f007600cc0ff802307c60ec400441ff846e17440ff847b08de00ec4658d4884831cf439f874119ba396c3368b83183908de01e87410e7a16fc2da846306fe090411b864319410dfe2df85b503fe11ec01d85f50b7616b41c8838d070e0dfc2218447184e340c391c02318dd08de2fa85bf007a16d423188bb07b61c8c0ff847b07362db4237803b241e00cc3a08391071a0e1c1bf8b9517c627dc65583e307d22ca411b92a71bb908de2df803d0b6a118c3a085bb0b5a07ec5a183a3046e309a5a1c9f725492ca62df803d0b6a118c3a089f7254e3892391c03b0e821cfc28fc40f0c31112693d8806846f09946fe41ff96da11bc01d85f507b600f401987410e7a33946f1823700862ca43218581195629245d883e307d2101471181ff1c9a173c7298449198e13646b94449807a0f6c6f18e23034a483c69441ff8e821cf42df803d0b6a118c650844908961cfc66e82f1241e17ac0ff85db0a3e133c34383a5183a203c0d586c7907e18e228fc6670e7a1cfc3a08cdd1492010c3988cc70d1a147c15088550b4a22c4363872304f208e424a4237807a11bc01d82370ba23934465c40500660f8c65588ca846f17d401e85bf0b6a118c11b88bb8c86318a11bc03d07b6378c71181a50bea483c3a0873f1176394c2ed861907d208dc31a8a1d872e06945f391fb0f7e477c0d9866f074922ee01e83db1bc6388c1cb85bf0b6a118c0d2846f0bea483c3a0873f0b9e393445d8635172a327c2f992a6917700f471183db1bc600ec9078397034a00cc39f873d23f609e48ef82a10d1a133c00e8b43074917d62fa803a83b7076c37645f59cd60f6c2fa8de909ae399c01e8e510736069434f83b906120e341c384c9053a1a1c15d469f8a7e13322fac3db1bd2069426b8e67007a483c728839b10c2228438d84ed0d4a0af42fa8543253e37122face67007a483c728839b10c2228438d84ed0d4a0af41dc8309053d11c6642869e87b717642eb84711c52398c1ed84d91af50f6e2ec85d70b7616d427585d90bae11c42e98e59007a0f6c2fa88bb1ca20e6c714873f0e76332c50e8ba70c7e17c440983a4917722ec73145f588e2175c731803d0bb2174c1ed8e590bea22ee3628ce28beb11c42ec8e29007a394490785bf0b6a49842eb8e630ba639645e184451a2200441ed839b0e821cfc2d68a4323f620642fa83e919be125c00e88ba87b7396472885bf0b7616b4248841f17320f6a238c03d0ba6175c2ec84711c9a19545ff8e4d1ca61d0439f873d0b7e16ec66e8bd30d8a107c26b8e5497ff00f42eb8e530dfe395a5e1c3970e821cfc5e18c9f172a27dc33485f317fd11c62df803d0b6a49842e985d908e22fce7128443178b090401d84d718fd11c62eb85d9007a1d0439f873d0caa11c42218e2b0076156466e86c509ae2d322acc38d07220dfc22185d9070e111c68185d71c5600f43a0873f0c6a135c5a686c504922f12238c65500820e6c2df803d0b6a49842e985d70bb2483c01987410e7e1cec39885bb1786327c5ca89f705e217cc635841f17e633a46188c950a3e156462a8e6f0d8e1ae445891ad191e1604238885498ab0bc438d872318660cc413a8bfa986338ac2678bffa54a0e825f9c74113ee1cfc64f86c50cd247ec26b91df074238b25e1c7410e7e1cf46508b970bde32925dac5f1035d2da621e8b67845e10e4184853f0df12ca602187410e7a2ffc5f94a9384a608b24acc83f0c75222630e91fb186621b472e863d0b9e1bfc73743fd82da016c09c926f01e507160d39215242505f618e81488103480c0d9403d82fa11bc01e87410e7e16b41bf803b09ae122c0c88bb5010222247358da91cea374430e805b02da07141fe895112a62d9c34c8697237a03ca1fece6b0c3a191432a80a71cc21bcc1fe85d31c620e5c65841c58076135c0be848b176a00f44448da9010237440b68e6b0b5a0dfc0c8873b0082010c5e1863104822ca421981c4911305f401d848b0102135c5da803d0b5a0dfc0c8873b0c4622247338d9f1b8a1c6c02d816d12ba257c3a9488982fa00ec245808109ae2ed401e85ad06fe064439d88890e360104021862f0c621bfc54982411b463724219816d038a2ca2444c17d0076122c04084d7176a00f42d6837f032211bc3a0873d1b4a373402d816d111239bc37f804312b22da44ad86450c7e2f2e37980a6911300ec26b817d09162ed401e8da5010237340b685ad06fe06443a0873d0b9e))))) (q (q (q (ReplayFast.packedGroup 6 0x2da46c6816d002e34ca5b4c00724392d360d281a71baa006c00481a5169636ac6b381a71baa0e2c0ce819f070a0e3c1be8007168634b401d8d8702da24340a6800b19ed00ee0ce81a100752d2e0ce819f063a05025a4c20f00912d0e0d1819d1653099405948298bc620a2471c06511c52c9e21e83a6964b0a1c3324aff8bce0f8a57bc4bd0cbd2b9e2c8818a957b03cc1e787918f22208255cc529155316342e14a8586c2162c09f818c9507189c2a1843094870a2c6624a1d873647c24f7c2b7053127ae04489b986864a22465c6af170122ee29686dc8b47166c2d085a30dca0d3c5fd48af8a1e1322404c30510111ad62c783690d6a1caa453c231045a0cdc145825091130d1438b48718a76047a414c0270a220f9a3ebc53b0dbd1d062e981c88e7f08b41af822e8e7b159439dc56b099500ce0198be08e6300cc55c469380661f5a32cc03324fd193e01988288b8700cc2e1439580660e522fdc6390c6e08cc5b445f780862d8a2facc191552036457345bf824a2bda2ddc0550ea116d65ec8bdb0dc62f5a2d6c011011d020615080808ab30e9495981b08a8317e45f4863a8a3f116c4424519872e1d4a1edc23304590ec6234801308c50e4e2c1835b250d0e462c1835b0d3507fe0ff83a6871b49244198b16870f2bfc5a481231895090655e8b2702562c9211bd20d08c507fe0d292a4837f069c60041bd8dc630aa0dcd2530df105ee2218871085d03e61f48472816346e4909403380662a0a021cc6102462c4a020c05b196500fe28684cc807b0c74117403b85ae040a019c043006600fc3bb4033808607d401e80411ca2187401982330372378c0d2803b1c460e5c327403b808600cc0dc8387072200ec00e81fe8067010c01e85bf0b6a0e441c6803308c649842e880f9044900ce01d803d0082394430e804303ea00cc0bd8d09037a378c11d81af240606fc00e80b107c506fe01e8391071a380c0d382250ba2388c1cb91fa837b00f472885d90bae174c0de8e231ca639342268655048105ee01d803d006616fc2d6822d19560f8c24b800b072501061d880410ba200f4907839b008607d401985bf0b5a00ec00e83e3092e024c28c822d04a60994055817b16ca37f20bdc22d04a6173c0bd8bd51c1d05ee2df803d0b6a17442318443045a094c01d83c50ba617ac1cd873d07b6195c0df817b17aa37620bdc237178231b4542823b0a4603040bd83fa8a3301042e9803b003a0e1c1c884d798de09421edc5bf007a16d42e884630ba6173c1c68387057609021d8c0410ba600f4907839b008607d46f481a5076208cc32743b1808616fc01e920f03ea00cc2d6803b003a0f8c24b822d04a609945ea8e0a86ff480c0d842378cd619a4048404180860e441c680410bae089407c92550085010601e85bf0b6a08dc2ec926100822fcc72c41bf8e7e1cf46528631177d01060208043046e06f42df803d0b6a49840df81b90bb2483c1cd81f50e7e0dfc71483db07620fbc2f684d71c8234445fe8059088a27ec59643b1873600cc39f873d0e7614643628e670d7213b428f85c9248a2a3c1d8451f937219ac4f745198bf627ac69244d78b7e16b41f78e4119e60e4c24b43db8e821cfc1ed8a431a4a17da1edc3db1c521d04362866b1cce30341f783b087b738a43a0873f0e7a337464386c507de399c1d8c4d71c810dfe0208043046e06f42df803d0b6a49842ec87410e7e1cf42dd8655007609042ac8c1d19ba19b42758cc684831d0439f873d1942327c3358c128083398c32a8041117600ea11bc04307220e34112801b0bb60e1c07c81ffa41a094207cc03d007633cc058ccf90459010e01e87410e7e483c1ed85f5048219540218633016218646f28e4d034a0e6c22180f91c4902c62fa8241008618cc32a803b07b600f490780b10736110c2078de51c4a069407cc5d501f2396a058c5f50482010c319865507b600f49078de31c9a06942e885cf1c46394c1cb8be70f7e1f0c6b94043846e09042fa865507b600f490787410e7e1cf42df85b50086378c72681a50ba218642318e2307d227fc9534043846e010c12086450bea195432c81ff00760f6c01e80330e7e1cf439d87310b7e16b41cd837f076232445f28b97194a27f424b83d101620bc435c8c9916961a5c28c857d032a0d6c6f886c9114e22cc93884950e4a08e444443b1807a16fc2da83ab08c50dfe11b8043048219140ff803b007a1cfc39e85bf0b6a16b41bf8cc1194a300c24b8463076e32ac055804c86ff1d0439f8619046e09042fa865507b600f439e85bf0b6a0dfc6368463076e0ecc2ea8c3518f62e0c3368c0e86ff17d4120865507b637940d28ce7073608dc021865703fe00ec1e2803d241e1cc429183fb104e47044188e6108521c742a0880a848308dc0ff803b078a17d41ed803d00661d0439f873d0e7616fc2da8cdd197a2ec4178837f0d2a1ae41e88619190e2f4c2918e4d0d9222bc41383b11942118c2ea82408763129422183f486ff16fc01e85ad0e7a1d0411b81ff197a125c021803b0bea0f6c2da837f0baa118c6508b4d0e3633ba1bfc03d0e821cf41c88387048232841d8837f00c2111c1288de304762f1a1d8c73d0e7e1d0466e8043007a176c5a686190d2e0f44668437f880a17440118bd3241a3432120c03d0e821cf42df85b508c60eac1d985d117a6) (ReplayFast.packedGroup 6 0x6741c78cd51b0201540938aeb1652181a6a1c1a3033a08dc0318a7519aa04046c08055024e2ca4575838b071e181e00b86071101335608082370716068c0ce838f0342016c02b8ced15d62ca46828cfd10fe11bc00b80b304a622040fa822503ae00343e4804b248a03e2440c5bd034617040d0804900a2003c20f487f834606749214063820208dc2d781a3033a0df4031805b00ae33b45758b291a361cac67e8d051a2e16f42d7838b06fa1c6c43f801f19e20b7c28982c3258521fe0d1819d0342000c05980b504a611bc376887f110249143ab81e3236a33c4617c2bd0205018e0808237034606740d08d8100aa049c5758b290a9e36d46d78063003e1e5408180b504a6335408240639b5e36d46e585bd0b5e0e2c0d1819f06fa0b7c2898d850586018a575c1a3033a29f6011848b0169018e27a8a7d00c62baa093c54f1a4d040611b85bd0b5e0e2c0d1819d033e0df412c87ad1a86002c0448087087a10cc119854f243a002400d801d1b16363c0938d271b86373c6c28daf0c3e35ec6e38a751b96144c16f84f5058604046174127846e068c0cf82590f5a002c0048d8f1a86021c1198089087a16bc1be853f00b635346ae861f1af6354c53a872b024e355a6c7c01d0b7a068c2e081a1083e35cc028412d8dfe13641528676824f06740cf800100061c6c1dc812d024e2b526c5c2371a7a016c2a78db49a8708dc6a18d9f010647426c0c54f19e9350e0d1819d033e021c0468007086602d211bc2371b02350c02d8d8a9b0308dc02f805d1696349a11bc2370b5e068c0ce819f0b82360424880b5000e02246cd8d8e9b0308dc0118b431b02016402f8d951b3f068c0cf800b011108de0d1819d002e02d42d785c1168612446c08d9b0b8216dc11b4d9b80be01646cacb4b19e936066c08d8f9a0e015c6c5cb4b1b7536061c581a3033e0e3c0d087ad00160124025840f04492b660ce81a115b118061c581a3071e06840058049009618041124d7d8d9a1a2a6bdc001000635d637f8b529ae70e2c1c7801b044935c63b1875a9ad30a8414e4d658b9e1b3430b4d61846606ca65accb5102d32f625a8cbc823b085c08e80509ab30bf417a81f09aab0c541ca4c21830a30840a0856902d133ae2078cea9aa3012402784bf0fb5352602780490a5612fc2e14d4788fe0fbc2394c1f8c4a307a69fc2f30a4e045495c80c29a53165c0c84d25a492226c3524d19872e0e6c8a94d159a2a0a7c688d25f06c2063c2848d109a2b0d9c5e9818f1a23162c2664d0d8a6214a41f24d098bce00a42a885870a0a0f9a127c5a70b66125a126c24d049e0e52342c3410d09340e245843699f314b436c47858f0a2052679c439096a33be2c3849899d312e461f4ce78aea4a225d4c20f001a006c2e985e11752073466c81f106ca0bd40194ce58bb207325e5cbcb10fd338e124822e99bf15c438b4cdd86de165c0c74c8f8ace1c5a4d5c3690e5926764d5809512a1236e46d8947191e235246dc99d11b60284472499d812a323c4ce4cd18e2e1a42665c22f0462091c1218263072931ee1248c7a998f12cc32f4cc590ee21ba660ccb30e5931ee116822f0e7e31ea529c57114a532f614280ab01a9292e37286f1147528365258cbd135619245064cbd8c8a190c4ce4cb386da0d8c1184a4b942e292c32389b49963285c4ae809711e532ae29b85330f952e561b28b94995300542ec8c7e94a722245298716994b10dc432c0150bb2219421c8c410a62161c2b184b10b85328621b843b07c60f9c5f1c58517c5327e32a863a993311141d14c958b2230e2647c099012e24e2643c73f04d131ee00882491a3231ec64381ce9917322c3854c7f845e08b40e581cf18fe0cd46474b9b8bbe003400e8b9a990f0cd464345418caa1502466c0010b8e111446683a6992308bc1168c8f86be321e1418394990b15bc0b44c7f839e0bf40e54c7b8492004468c82fd039d236646c88ef0c6223aa57fc02915fd31b6006820f18a931ae37f898b125e01944774c638ad6170a62ac1cb067a073261ec511021130d610885e10396001c0f84c3180520f9a615c247045d294e19d822e945b0cd41174a1399b2083c2e581f093ef12bc24b446b92f628343188a1288cf11ac2d98466930b26144fb89770c6227f24c2c9850c6618bc4c54985930a18d452349d18a161b0234ec9d1145a1a745294c27812a23ca60ec01b042e07aa60cc5e71879304e2c38b978b1a13320f0c1e1045a30345cb828b0729303e2f08b14981b08c419b822c8b27164c3964c03862e0504600c343045d1e463c880f097ff06940d382ef0dd71bac1004bfd843631c25fdc4c117e70a4c3314be982da03cc053925b0f152f9638d86a497c714ac3984be188f610c25edc71b147d04f619c813d25112f562f3802917a92f66116835d17af0bdc5d74bd583de0bdc118835d17632ec41184bd386ce03fc5e3c59103212f160b2802906ce16540b284970322179c25880ff07c92f0e00085c708f61dae218876b014d2f061318228977f092c1174bb1845a2ebe144833707292e9e2a186fa973313641d24b9783d62e561ae82309707090c1164b2980422ca25b6c3d109252d366c38b498346068400d8b48921b068c0cf8b4b169a1eb448682ac96d336bc0a68d68969300345a4490d833a067c0d3801b1b5e35a467e814d121a)) (q (ReplayFast.packedGroup 6 0xd6c1a982ab0d56308a2bec19f022e2bc40ce8b3b070a16dc19583331816223402144f383422ab40cf8af103462a040ce8b3b0b7a064c1ba928318524ad41c38c4510120dc462c855b0a42036434d817102250e1e61481570a4a2a621b8c6670cf6010c2b0870a8483068c540827b04fe2e1c2da8c5c822f0b240d1819d0326067c2fb838702460c9453781170b3216842cd85210a3614942938b5916b62d1c5b0824106920aac1b884f3092a09ec13f8b210c1a2d7a279c5bd033a0bbc1758b2116661a0c40443718b7a0e2c0ce88d111921c9434a86db0cce19ec54e43498b5e0df4354872a848306740cf8349069e2cdc35582aa822f06741c38123034629bc19285f70716064c0cf838506e22c8413d82ef0afa0aac5458b5f0e7212b43058349166e1aac5b085ef022e4b0406280d70ee62ccc93d86e70d96167433384f2822f0bbc13d819d033e0e141c7806100ca0534120811704a21e5c0d487d30b39182e177827b06ea21140ab8a668afb17dc17781a3033a048c537827b064a064c2e0838f0e660d3c4228375029a055c06284ad153d0dc60ce83870246068c53785f70592064c0cf83850b6e22cc54d837105ca0bcc1758b3716c22ccc2da8b5f095a1aac15587210d2a1abc5ad857d0e4a233c42a860b111b19f438a4721833a067c09186ab0556068c53784ad064a16f40c9888d1702182c5b186671ce61c2c463872110a91aae2d7837d0d561caa54dc19d033e2a6c1a782ab159b16bc1be872c95370e1c09181a3033a29bc2e0838f153609fc54fc66316bd2a763858b6295370e1c091819311660c9424d9259070e0c9416483108c1b17041c7860d0cc92a66255811714cf053406248b3833a1ce439b8b5f0b6a2d82422c27b1ae2045a1c3c19f070e2c4c403c5b7070a1c5a1c3c19d033e2b341a685f7064e0e1c58882f30a4e067c0ce82c90b5e17041c7837d1cd2211439582ab116617ac3328806916706740cf8acd0b061cd40d18a6703262a2c587827f095a125434d88b30e0e1b2a545c5c1071e198a422c735033e068c53381930b821a5442285eb0d9222cc24a827704fe2b7c5e68b0e908b0b24734819f0b820e3c4224387833e0b242e0838f1cd20e1c422c6651cbe201e32a8b0e870f0b24734819f033a2b344038b0f0c5e18c41c38adf0c1f068c2e085b703422114545860f08322e240244a8b83460e141c781a100a2012c10f861a908b005c00c8d5d02da369a403c1a3034216d43048050859316bc1be872d059113ee403884509f5277e0ce819f167e049457a45bf833a067c2df475d833a067c0d08a99024a2a72370c0c1029a044a305c1230ac22d8a2fbc19d033e068454f8123153516d62e0838f0c161992164c5b7070a1c5c0ce819f055617dc5a08af118c2158459d858303422ab40d18a810e6616bc0c985c1071e198c62e864504fe12b432185b518a20b24248849701261b84405875d01851b8628d852518b60f4462242c98b6e0e1438b85f7168217041c7866318ba190c0d18a8104fe191438d819d1676067c5788c610ac20ccc370858306b60684556873303260df4644866713be09a40e88a8b170e077461180e505ca126c3f782c8951709fc1778495040e232432a870e93bf068c54085c1071e198c62e827f033e2bc419981a1155a067459d89df121a064c0498aeb04ca2a2c6118e090caa2f9c3ab91b51c0a29d47084c898b6e0e1438b85f7168231440d18a810b820e3c3318c5d04fe067459d819f15e2318419986e10b060d6c0d08aad13be1ccc48685af0326385c24c809304ca2a2c6118e090dfe2f9c6448e0c9c1338fc7328e091972039c16d8d9c951703941728a8b0305385e0ce838f06fa068424582691c3e1bfc7328d4d02da385c6ce4e1f833a06847368d5302da368470bc51105ba041a2fbc19d033e1bc437285f6968306740cf86e30b7f16fc5a04e138346067c1c2838f04a2004c0444e0f9b7633d42238dc29c170bd416f4e079bba20842394e039a1a170a700c28104a137f62b49288937315a44dc4df9a12a05b47b74df1862608ba6f6c7a102691f3e1cc83ef0f9d37a613281ee827704ec6f2c56902cd03fe07f85910319378e18086830dbd378602d80049bbb069c0024db18c4a01746d8476b88f6095c3b54dd987ca12c41f34dd18c5619da6e6c439095e10ea6e4c715067630aa6e2c00f07792006400852f01ee0de408f4dc18aca11a26dbc405191936c61cd847b23e136a62cb872a9b4b0adc3484da384ce097c1ca489f8026227a5ebc29d05ea0a7a432c43310c92e4e1ae81cf17ae2e4a6cdc05f08ea2a548f18a82957312bc39e84cd1572132a6cac4e124d1362e30e91fa9b03002c8e841ff872e07fa6bdc5dd14d5350e8e088bd2501344e2ef84030ba2185207cc0f9077d335611d81ae9877068c0ce8b2896bb2d7402a805b19e92d7667680571a4d2ade30e8c328c0f06740d08c3b16ba039455b4237803e02d2093cb4b1b6504060fa861680c708dc080887f0866018a080c2370202015c02a81268203040411b8ced00b63602031c0630c0e17746a18101046e0e141c78001000635ec02b8d131a36173431185d32382343c1288cd49af7181c03185dd1a86040411b8385071e0004001854f1b9e371c2e686230ba647041288dc319ab494c37f8b668c0f040411b838b0346) (q (ReplayFast.packedGroup 6 0x21845f381ff109a1efc33b8635036523463b98be691973d947b58f6f034e232a467c84d0f75232e1cb862108864aba464c8c70c4e187c7d148c79f5218847db48b39f3e187c7cc48719f3e3e6437f887091533cec30f8f34911f1b3c30c488d89b23ca2444c4d91e5521c633b88951122225c409883f24a61efc1d385fb0c6606ca22ec45d0b85216e26c82a5072e21845f381ff0f021efc21e80e10f86052c4544853874e320c1e7484580ba216a1c8c7330721202630e8d4283c3068c0f044718c4611c2403c3971669149601285248ed718943b547ed86ba35523f1c05d111d1f5e0cd8bfe871b18741c6479b8c4229c203cc19900f11e5e39b87ec8f27175c5c94779834a1d420aec33302b902461cb80908ee70e646ee475d80164872397cbd518311c9612e8b8283c70e640f141718bba05c2390c0211bd11c362eb8da48e1710546ca46f18036284a370c5d318691ace02f8a8282b300740ac4373804a0dca358c363041103fe1b380fe8d5714cc6f146a9804e2b6233ec5e7186119ee2ef8cea86df0dbc6d4463f86de34a2307c5e71a3918361cc8d188c172d245d446098a6e2022301c3070fad180629688ca8bef0c1c43845bf86c61cba2dac5711111168e2ec8c4085a3009416845a18aea1f8a2cec43d086d166e38d8397053a0a6c18482bd07722dc4692459986260acc14c457d8606047a2bbc4b501a915862f385cc8573175c15c81c88a4b0b5c292855b9ab20a6a292c2d70a370a6c14f84f3866a0aea1c9c47f04ae32e21c3c3131b450dd627a83cc86e7179416e81f286e30b6c14d434f8a4617b436443498ace1c52172c19905d64a0a164c5cb08aa0efc120c4b1086d08262c4872c836f49cc3c9419383a206740cf838f06fa024c12b8269157d05de903877b0e8505d640f867682e706740d080070209053e2f285cc828b068c0cf8a7300ce2b7a098c50b0999045e25680c2808706dc0ce819f028a010c6e7819d033e05140218131022e370c6dd8621073624345a9814f033a067c0a280430262045c2d7837d0e5a2ee437186e5189505c62e786cd0c2505560fa805082a721dc326414f8b6e04c42e08463033e11a400981a3010e08cc0ce81450086370c3d68dab1b7618841cd890d23f6480c429829c826306740cf814500860e142db843b045e10e4119843d02621c546e3819d033e05140218dc306fa373c2c986ff029e28f452b86f113c5053e486812a8263370c30e843d045e08cc118825308de16bc2e081311b5e099424c85e70b9a173c6df86552502331431d41318b820e3c118825308de08bc2db837d03a209a457580af1b6a04c45d6814f07d213a43e5414f97660af44f7413183a20e141c7860104a104ae30f8d74822f36ec6e181a3033e10f47078443011a1eb47098db2808706740cf8043022e04c40958a8b159e068454b85af06fa054c0aa814f0e561ac453a86b3020e2b2c56180e91b3a19546cc414f82aa199c0a9814f033e010c08b8131034606740958a5d15162b3c256827f0e72068454b890f059224340c983850b6e0aac1a787171cd22b4c32a8557064e1c2c72f88c7119217842ef8855092a3854724851b0a4a0bbc172877882ab054c0a7819f0086045c09881a3033a04ac52e8a8b159e12b413f873903422a5c16485bd07160e142db8715159a2b4c1558557064e39a41a7865502aa397c29385dd0db62b420a9c14f033e010c08b8131034606740958a5d15162b3c256827f0e72068454b82c9070a16dc0a9871515a6155c1938acd05560d3c73486551cbe05542928527158e2b4430185cc82ab06740d0819f152e16f40c988030d3649c417282f30e4a2b0c56886951701054e0a7819f0086045c09881a3033a04ac52e8a8b159e12b413f873903422a5c16481930cce201c5698557064e1c2c46388550a42146c2938ac915962b44341834915820aac17585a2829f010c0cf819d0b5e0df42bb872d0555045e2e0838f0cc6010c0ce819f022e2b1456682ab025225044868b3d0ea218fa08bc5b7070a1c5c0d1819f008604945308a8b15e612b413f819d159a0aac39981170af21d7416481930b7e155c73486310c5e195456d8aef1cbe183c4ef82f30a4e1a6c42a870911621b2a08bc1a3033e010c0928a610eba06741b9835b02e605bc1a982ab15d22a2c3558af313be12b469f4043822e17041c782410342045c556804318be149c1798371033e2bc40d18a81033a2cec0c9827f095a05c40aa814f02a64b020b8c1a1155a068c540819d167605cc0b78d3e82ab05c4256827f0d360dd40a8815502ae30a4060816d022505c613f817702ea05c41ba815718521b82021c371022e0684556819f15e2068c540819d16760b242de838b03260e142db857d04120bbc17282eb170e308c60585b50d56317415584ad0b060e1c38a86db1012010c34a8c450ac214941c9438783422ab40cf8af1033a2cec0c986670d0619f462c80430ab614846454371822e17041c787390483198c62e4209822e16642be824103422ab40cf8af103462a040ce8b3b059216f41c58193070a16dc1c7837525061d6c0ab8c29070e4ad43738c4509e62e1c3cd8c5906e21c5436f80430bd618242b0870d041231740d484ad0c6203145dd806104a113ce08b85990afa09040d18a81059216d427984ad18b916660ce8b3b033e) (ReplayFast.packedGroup 6 0x35640038af510b517ee29484ea84330e742ed82a11ee234b47b78f750dfe187c33b88951122204c41f9253074a11241f485fb04320c04516c6530c311126224822f053e08c4169803293bf0b640f648cb83ea06c2459c22f067a0aea454c33d1459112618c8ace84730b2c14f42078546112455f820705420e5c53981a704723dc47d28ab923f617247d9920323be47bc5bd81b300be08cc01e8f5e847329cc103823889ab0fc41e64239847222321c8c195072108e626a84d109b2069c26784cb0a7e132427682a1072e23248fd886117ce172490188bf0eae49140d981b1079a08cc0fb81f907d60f3c464823890e31bfc37c444b836618f4186c83f0f71081e26784cb0a7e0a841cb888d040e3e6c7cf81a51f3222cc37f91fb10c2480c45f81b305ce1be2103c88d034a133c26584c90b0a13b4150839d072e176c1038f811aa63ecc7dd861f23f62f9c2e492030eae49140d983cf046611bc21b822d0eba11741298f4b09fe2a347dc4207899e136426884d511520a8426484cb0a7e153c2f58207034a13b41cb91fb10c22f9c2e49203117e1d5c92281b303620f3c1e6823304ea07e41f58239845e08b41848253236a3cec37d86f90dfe1ccc2c083550e06352c34d4207834a0e5c6988d351efe3d4c7c2861f0dfe47ec4309203103e22fc0d981b10ce61be411c823505e20c341034449854611247b48f9b10e2112c7b44871854222cc43844498546112446582a114ce1b2646486c890a70d9414f46c98c520694005885b1e6913c61f7839717e9112615182a115be06941cb89df089213be7d98fbb0c3e07fc8fd8861240621b445f81b30c6618d42fd444985460a841ce85db0bd618a46a78d4b0eba3d2457a81a5072e07fc8fd85c92406477c40f885303620e9433a867709ea13bc27881f907d61b242ae844893bf3e047bf89df1f092b7e7b78f65034e3dc41cb8b8915be47ea5c4c81f170f19dc37f8f7496c732bc1d34b6181a2022a5afc8210799117622b845c96b710240254b1386ba2c4a5acc5cb16b12c4e1af8c188a4b0ce494442a38a4a2c4c1514b5989fa34342644b4786761c525a0c4f51ee52aa621d8dcd1551149629282a2967f169c2d484ea967b16cc2dc84ea9677006c0f84b37902a0e9259acf5908ea3d5a577c2f9023d277e30f89de8a4b14941ce829d05360b2c590835d0b7a2b3a292c5250b7a0a7414d82cb06ba2b3a292c39d0a492ab61b581908a4b172c29288cf155a2bba579c3d115e60f44599cb1f0c312c8626484cd0ac613aa589c02918dd2c4640a83a6961f0db43964af3850e1862578c5670e212bbe26684cb0a5213ac2d38512959f0c4c567825d07292b3e189822d048a0e52561c6250b912a7e90191df103e06c41d285f30ce9233e16c829a91130b6435f459b860a1b7a1cfc2d705350a8e1cb82a3099e166c44681a511123e047d2862510c21724450924523de0e7c5788f9a873f18942678475152a11cc276839f159e1312444c4d9119e22224d5c28504d1222644489ab09b20694267839710c2228426484ed0a1614345618a9e9357136446784d9034a133c1cb85c9248a13242768f2f152a3cc22cdc88d14e6166c4d581a5099e0e5c577886111422bc626484ed0a1614347dc8f4b05862f947dd4aef834a133c1cb84d910c2228426484ed0a16143479c8ac39e4a0b0c5f28f3a8b3729cc2cd89ab915213643118fba8b37069426783970b363eec43085c9114249142648f9b158613b41e7846f087610dc2a3854b08ae1d742e18f4b09fe2a7c1618be48b37133c2648397034a1724922859b09da11bc2c68499079e37347cc853f15e5166e26c8ac3087610dc2a3854b08ae170c27f8f3b0b362a7a446c88d1ee10a8e65f89ab119226ac4658aef073a176c2f5844b14ce0a8c578444b9f2a278c7cc42a3872e06942e48813074a3204929883107da0a8c7d184750d66284c7ae42a383fe0e5c0d285c910260e942528861109a278c4ef844b0dfe35146a082a30ce20a742cd83090d921bdc458871d10a92bc67d489e31f6d2bbe5638f7a93d71c6c35049ab95e22bd44f581a5072e172c2e481ff102610f41d28439086e0fa42a3854b090626ac6a985c309fa32324d5c9eb03fe10f421c853f034a0e742ed8aef1a9a3edc4d5859b1f692bbe1cb81a513be0a945778f3a93d727ac57ac61d0c463eda4f5c1ff087a10e421b8afb0a8e152c24c84b5001627ac0454af395de3e7a4d5c50b0b9610e421b85470a96120c2e186cf0d7226ac35f4af1872e3d947b88adf034e172440983a7087a3dbc21c853f1eea2bbe5ef83090539140e013840b0a060f92574c7bd03612b7e30e8f6e95b7158c2b5843895b30a1c1344ad1888610a2562c1fb15892b3e29f84289597017c0024ac793c63dfa562c2c303b22ef43a54ac39aa6136468f4ac189fa132255fcf9b09b23cba55cc6211f65233e4678f30955b16142894a9f9f72136479c4a9d98ce0e9254dd1b9045a094c0eb4a99874a2a5e96683cc951708cc5494a8388de19ea540cab90875214e922881310a529ce4448f8094e3158c2e14a6f97560a6a533cfa513c63eca530c01d081e0f9252ec835085d284e18e829c93c7188422181fe919f188479a462d86260e52314c9df0c520e9c40a88110f7e21346e881b28c5318b431481b3119e19da4efc1a5072e)))) (q (q (ReplayFast.packedGroup 6 0x5a40a3521b863a08a290bc29301a9485600382b705361e4e3c9829ca423132400385d523e9483e1b282870729482e29b86d889e306942784a81950210e2904c56b240b14a455451fd8ac614a42c285c2a3eb47d41e051f980b2111421751f785ea0bec34551f587862f8c26551f38b0e170a631c3c1077e14a463151f1847606ca73ac1a700aa39d28f6c7c9242507a637f817483c307a40f0489187362242561c39b15851dbe0d3876ea3d30e643a84acb87362b2a703c3991c0d1dae02e876a8faf09ec3eb51e5884239925a4c01b169139662ef8e5896b700745ad415d8e6a05726bec5cf1af9469e2e791a690b3003c42c45038bbe140a530c5df14c100ee012803a818f002c063801700992dee3108b7aa3bb0dac13451dba01a29d48074b938bca2e4a8e7c1fb18ed31ee0088c7a897b12f45e651cd88de10d26f4c0571bd106ee01081baa397320c1d14a678bc2299a5a1c02916852cee2f0821b1675472610f800d0399468e53a91a29b33008c6cc51c7a48a308a465c2a11195470e2f485cca37f0fbc0fd83caa37b1b0c30b51bb8a521afa8dbc44d1dd146ce25c91a8a3631ccc39a86f6a35b163c58751a98522198a735c61d1cd51c3e95a870e98cf0e5c63351a78d9a1a22438c61f10e1466e311861d204d45be2f0821b0e4145a68dc920317b1446638d86f4a207069c0d290eca0f3069c0d2908aa0ef163c3934c4b872e312a779c28f044938e62678e38999b188c6664e558c463952058c0b1101939d68e592129ce708440e54e718c46452a737c623222139b60b681389cd71894311919e9ccf188c7654e658c4a398e31190ce9cc3432c02e8f5e9cbf1e8409b4e5d888a3ac2186c6230c4a41d20d7c30d035d396e2c7872c89a7188440a883509a5395e02d816d1cae1d3a72cc40b0daa18426d4c05b02da36a43a74c29854230a22a0c61d0a81395e3c680f29cab2184602c8a117c92d265a48c049ca7017402c8e7c9ca31b343474e4d8d9a1ae2725c543085d391e0b68c6d8e362572602cc6d180a083c66c81f1039a0a041b28d590729134e221805f09a5390e6ac80329c830d8c3954c7b98f609243644b43968609943974e3b8d221a2418088ba9863069c61844c595b6131271cc2a10d2138c611982289c5b19841218287045936566ca85d70ba64612715c2a5115938160d281fb1c0938a60a68c9a9c4b41dc2e9904a8a23172c28886be98670e5c6194d218c3a095c9404a7f87d234821fdca7f07f5388e15284d90f0b11143c24e1f8886385e310885c9c273eac2e78fb29c1f031c55f4e0d8a160f9a580c14d160138268c185cf231138168e58c9c890f123c24385c290bb204c8f784d390ba0e8a1f9c3f309a60e926f4c2071d112bce57983a68a33069428c4bd983f62f620edc62303b5378e02b8e8295c308ec02b844d029a2b841d34ddd872e113402a92269ba3069c0d290e69797095c5e54b89a3be0e8c436920317112f2e30e8bcb2501299e5338a609b8f0e5c9134da98f4604e26d2d00d0b9e402210cc43b043210e26ccc48b15d63282619c44d047630ca6cad0ff0b9e440a6bac43315fe2f8c33e4d7188fe3daa6aec2fb0dbd35561b0818c907313b44284825904a20e25eacbd50baa17448d34841904e21026a9cd530ba6175c83c4d53a092173c8264d4d9aa6174c6a64d53a126173c84b4d4d8bae434a6a5cd4d1a9535166a290769a9f450c2e791469a9b174c2eb91a69a9744642e791129a8b173c83f4bb9977240926a1d1930b9e466a6a0c835183d31961cc8c648f0b1e149034d3fa02e173c8094d319dae176477a4d298bae17548464c89991217547674b87970e02da490c14d09b2248254fc4d9153d2b8657080709a4b175477a4d1d8b2a063268ccd191de6175478a4d198b9e174477b4ceb8b9e46a2662d0d10b9e4362657c7671937113411d8070991b01547a84c8b9d7a176475c4c899dee176476c417780ae0694152817698eb1dec9034c6780ae0012630c23b0f85317e0b08339867230023e8c0490fa2013a62ec5d71dad316e146866498b3175c2e78ed498a311345bf4c4b80ae1d423b7c3990edd31163e491b4988718743a94c4189b20a943144c3598ea06c2618c05b0ea530a637e844a984710f4621847298170e6464d4bff83f606c25fac1fb0f7a1f245ecc1af151633825ead1690b9e45ba5ddc3991bc106ee5a185cb04ca06ec3908bd90b3d2ee62e7901c976b1874311911c976707ec66b430d861a18ea1bfc37f102d2ba63bc8ae897571efc66b4ba9a38a2a522bec57d00991e163c283a695bf2b7c024495992b2203a5d2c6bf0d720b542c94b9385b206ea5c4cbb50c752e1e05a836b03192bce5d2880e90330fbc90191df103206bc5bf86330bf12b7e08f853900992b3e1258df0957f021c045857325112ae6122822e94e7161c6234a67805219ec10d8c7103e218045794207997e081a448c62517cd22361c2838b05750a8e18c829f06ca08c210cc48908b9081e1518219040d216e18086de8433086415083970b9622340d28af523f6480c0d981b1046607d4117829516751b260cf81a3010d086610c86c914ce3dc2364c21910b60a84364485b85423dac7b78443074e20444268b8689df0cd414f4449909a19da10cc219034a0a841cb84ef054218a479a82a10c5235340d285cb0892) (q (ReplayFast.packedGroup 6 0xac417e8981120225a405f82750fde126c198832f147609dc492427d863208c213dc08704f60bf4486823106322ec213dc9cf134e0d4404981a5034e25a413782e304b61f9c3738200840b00840f5416f939e021c049890d034a069c14d82b3055e368c4d3835102de096c3f386e7040a25a4171820081d303a44a64205810e243415982af1b4606d4116416f84de09b44b481b5130103a61b78a3e818b0c641aa8353147e25342cb872c817f0c6418e81a7064e0b144a680e301d206342c88a26810f031405f8599017e0a7c043890d06320e5406280bf01830abc14d40bf818a0304043890d06ca059c1ca82af05ee02fc4ee8123844e00340e340bf810e03041b2890d018a059c1ca82fb14721cdc166816f129a0abc17c8901138202fc190834d05ca048c3fc830e82cf0c4c6154123929a06540608365018a02fc043890d072a0b8415782fb05ee270451c82a71476048c11381c90bae1c4a091c94d02fa27746718123124a15d40b3416f86ca06440c485a7063a051c1178ce3163903160d281a7018a3d940b7827d17a613320b7c1a5034e03147b28205010e24340b78f3f05ae009414f810306260e54101c2ff053505be06281a502fa3d444a68d2f034e3d946958205017e0304043890d02de09ec1ca82e10596273c0728901060e0bfc1818a39138225a41018321065227741138980840706940d3875525061d6c3e9926d0fe6080c15486c5058d0a9e0d2832d0cd631a4941427b818a06940be8f51129a0c4c4ee812306722492062c205010e243413d82a705960e544548087040a243413d82a705960e5418980c103ba25a416c82d7017e270417480c5031230040a340c58626277418f81a502fa25340ca834d05a24a0c3fc80c5062224941a38729149628fa168cdad02da3622153c27b040a02fc0608087121a06944e7827d02fa25340ca8353053e0c4c113839513020b8419387f50fe21fbc3e987dd24da0b444e08329093608f41538dad00c2053417742d185c206940d382fd0b2509f614f82050182021c486831d0626497c61c8cdd072a0b442d58595147e19949108a0884f70814060808704d109de2ba8714840b03040c0c31910a502fe0608087034a069c0c088e904fe28d410280bf06d6098c4a68f65012e2c7c50440bf830223a413d8969018209dc4c08227040a09f4043890d034a069c327839504960a5c0ee8f65017e3b3213ec2fd05ee0a5a138c56f25110816060818111d209ec4b48087040a0de41068268840b06044748277130209ec4b481b5048e0304113827f146a243490782988303081451a827d12d200ac1d640c1934e03041398271146a081447440c1934e0c94043890d034a069c0c088e90956253404a825b0fce1b9c3f980c106260c641ca82e1064e273c17b8593840225a2193c2e1034e0b1416380eb01ca1a545138901060e28e434c8a3f0b1e3902060c9a7034e0c940c088e90956253404a825b0fca1fe4374819b010e24344ee80c5124a0d0c2d08a3b0e6a0c9c24d82e101820e521a1c3430455030614f89dd134e060447484ab129a02540be81a706d20b4c51f8f531f0a048c0608a4a8957269c0c088e904620c94043890d034e0c74189831924be0e540c780e305c20b342ca89cf14120b1404c87f50fd2096a192c35906960d5c51f89dd129a0c7466e4205810e08120c0c087134e060451a82058982198a0c0c6450c8e28fc5048cb30b2503160918325061d03062d08924810f03044748293146a021c4d3837b0c8a191c51f85931411030604389a7070609ac0d380c512d20a241488981243628d40c0894d012a0d5c12d87eb02ae0304030806500d224944fa81698ae6059a062c37b018a05a40c8863f244628fa0b4c38903ea021c4d3826b034a069c4a6809506ae096c3f587e702ae1b9c0b48f65018608141008c71095617ac17885e513ce1fdc51c4169810e269c0d3826b129a02541ab825b0dd205f40cd8383048626043928d350dd6273c171816909351bae4c08087134e069c135894d012a0d5c12d86e9033634d4375829513820ca439cc2e909351bae0438228818b07d404389a7070609ac0d281a70bee1bac7b282431302486c0c0894d1a6a0312375c087134e02544a6817f030117de01282d703d503160b480c48303021c4d3837b19ba063c51f85950c922822062c0e30336069c04a835704b603143f586e912021ec424d818305c615fc4e780fb144d021e1bd808703021cb451f4323a1e21c6c87942ef82c224920c0c37b010e0a0414288e9050625a41438a350e7200f40c7894d06b626040c080e30bee240407287d7139e0ca419182ef138117de140828511d20a0c4b48287146a1ce401e819b13020e0c13581690dd60bc42fb8a388dd706940d386ea83030d6c474819b13020e0c13581a5034e05a40c089c105d21baa0c0c383130209ac4748169030224940b0800b157d06062c1835b03360694032823d0fb249e43d5928303020b8c09189cf05df0a544ee416986620cbc51d8ce7124903160d281a705de1f5c100832906461f344e089dd0fde0a5416289ce810f169c0b485a7050a23a41438a35095a0a041c180c52512002c04340c58b4e26041c1826b034a059c4928065065e08f43ef8157018905a618e8ab902d1488e2ca8a090c92269c14392218c8628d20b4c383063a) (ReplayFast.packedGroup 6 0x43cc184831d20f200040b581390f4a230418c8313121a08b409d8395056243bc43890ec8277069c0d28199020e43cc18485c7063a41e4000816b02721e9446086fb010e0c4c146824502763b347ef814d1226191449341178632243417e83871761041e074819906320c74043890d020e2a140c782d704ca0814116864f073d041e08b819906320c4c486810704ca2ca417482cb03c20e54147872085d3045c0838b2904ca066418c8313121a08141478395023b0bf414d411783321ac4043410783320c64189890d020e09741ca82cb022e1e64014855a822f066418c8313121a041c12e839505520b2c11380e9063a021c08b811d0aa20a6c18082b1235e0d2417484370976325c06a42a98596009413d829a823b066418c8313121a041c12e83950596089c074831d010e045c2a8829b05fe0bf418082b1069246bc15484c905d210dc18785c30a620472187c45516790ba60d284990ffa12cc4c282e922390aa607485130b721264043890d086e2f8c0284117859616c42b184c90536144c18091ae820f243408b872f020d045e0cc83190626243416b8025020617dc1818338820f045c08380e903320c64189890d0a260b6446785e50d7607b4180864f1921045e07485b909320d0c116410781d2066418e8309121a0694328832d020e11bc0bc84b3096a12c430782a9022e3dcc8279099109e05b44ae82c78c8a2542154ca31134619145144117834a0aa479f811720a10aa60d284f5211e441c7238f6882f31cbc24c4107865a19440d2867d055103a60cc831906260c74043890d034a169c2c385890b1616142a5834701d20a6c08381791a12194419682cb072a0974154c329141a2fec46d8f6916823cfa083c1070332021c2c385890b1616141a38319063a0c244869079045a0aa41c383248553066404385870b12162c2c2834701d20a6c0d281a7059a0b3c17c904104ee0b1a083c199010e161c2c4834481d3066404385870b1216142a583470b5216ac18c8313121a0a5408382270c9e0aa40f685e10cbe03a2154c90d034a069c8748a0d051a0e5418082b10d7a43bc1548b20820f041c11642a9a1e21a7436290eb14d6177c13b8dd108ea285a083c5a9010e16140cc8295069a0ac4590831d0b160bfc083858906021af41c484c90d0a161c2a583470b56094c1548179061e198c1748985076a2a42154c29506021af41c4831904d209dc154434d8332021c2c385890b1616141a3831906260c74184890d072a08b41c3825d064a41e21a3c5a906320c4c4868347055e0adc1ca8b2104860d2e00a85d90696072a1a3c5a906320c4c486829b068a0d1c17b839506970a0c1488a0c868f07242eb85d916410d162d5822706872f345064339975e32420b7c31906262434392839505962434189831905360abc0b7432d85b217943604329940a28c432489a2864b06940d38f6504a609a414382850646410413a8325142e09dc193c2db110d0c960d281a708fe025c87388f3105209da13ac95d04ea251a191c16d109e257413ac64312a1092e14f8e0b053908e641788770dd906661188853046209d40cc8231121a098c12e824b04720e52190c1a514aa274c4828a4f01ca1a648274311834a0b941718a54861f06947ba909b20a244440b68bc2860f0d146f842ef834a0b9417486ff1ee24134723911e85d30694825911b1bf231b2172d0950dfe425a171c71b21310b4615782cb053109d613a8230858f257448480e714610b16133820905532574132890d034a069c4548da305ea0bfc4eb890901ca410400f827b859a0bfc0814277834a069c1914275921a092c5eb8da2849722a414e4201848608ba0ccc269050208ba08bc71b136a309c4ae40e98b0e162450640c586ce0a7a05fd12f0dfe44a2043c0bf0462021c06280bf185624346d182af053902fe06280bf010e045c074416f8e4a0e5208bc31906262434167811682af02cc68e80b681d30c6418980c5010e243407481179b462e0c1ca40e9822e269c0ab835906ae03a20abc0bf05ee25a408b89a704de0be4480819905f628e439b82e1052a27040438093034e096c15386e91476126c2d0832b1249045e05f82fb14720be4480852705ee25a4170829513820c4c18e80c5044e26043a081c7039200442eb8e2d02c21c4c51a8925147608042f7866b1095031605f8087121a06940d38275018a0c6408b838702de0b3c8784117817e031414a89c106320c4c0438093121a045c167839502ae08b2100c6310c6628ec66f89f482af09ac48681a5034e2ebc145828d12d223a451a82e9095a080406181570fa9045e062831904ea06940d3816f21e1031613a80bf034a069c08b836905aa031208bc29d022e02fc48682f5006608ba08bc9dd010e06940d382751bae374c05f8093121a269c114834b02de43c4167824b12d209bc12d87eb0dd2055c13b89c1067a0e54145828d11d2045c51a427786421ce2125c0bf04ea069c0d2816f21e20b3c114890d0c9e0a24509839520f23f7c1a1824b124a05347664275810e099411880bf05a60b2c4868313072a0c740438b9304ca1ca451f89a705ae19243228a09146a0a4c68e8b2882df1a540d381a521e61ca45ed40bf817e0a6a062d0f117b643ca05fc16f139e021c0d281a704f609946e98dd7053e021c4868313018a0e1c11382e105fe))) (q (ReplayFast.packedGroup 6 0x4a243d68467002a17644868c7e8277048c0ad9289010e069c2d6813b229645047768985088e1304193415b810e14fc0d384cb0e7a15bc27285ad02763bb48a590ab1fee44bc226814d123104ee0d3815b0a86429409d8eba82b7069c89d8ee302771bfc1394123810e14fc48684391b9a08bc654822d06320e5414282c708da041e56d84ca81d3021c29f890d034e453c8538543150244f205fcadb2409021e48681a7010e066418e8313063203a408381230392056c6f2813b017e09bc12d839504860ca41958ee9228e44ac226898505260c9a195c10703320c64189890d04b60a9e1ca8243054d0ca6083819906320c4c486825b072a090c0438349054f32440ae425b83320c4c0438c8f020e0abc486808703320c74074812304de04ec05f831302b637940e481a704b60a6c11382f702ba0ca48a3426f83922194623886284b70abc17081a7061e0a6c2df82f705f60b3454281971562451c8db912a832f27f448c89bb133228044b389fb12861cd40cb835b04de0a9a09dc10702de066205fc1990626021c3338349063a056c6f280e9024607240d3825b027602fc13986ff21560ce419589188673021c0cc831d01d2048c0e48107121a069c223844d228232948974273925e27f4035898a817f096c09d8107010e066418e80e90246072418986670692056c6f28319121a090c1ca82af04e6311c431829b017e0bec4e28a1f0cda293a139c10703320c4c486824304b604ec043831d01d2048c0e486670692056c6f28ca5017e09cc2298576817f069c37f80bf089a2464855832b829a3fda139c92f13fa019c477425b820e021c0cc831d02460c4c333834902b6379418c8309121a00040d385c719f633fc75d8eed1dce21c437f88c1116a24bc3d2886d02720ca41198227048618e44d8839506ae09cc17082af138a0cac3aa87e904b6024c04a857711dd0ca60438199063a03a409181c9130a08b4191c4b3187d056e0438199063a03a409181c9020e0c4c12480111bfa023a09dc10703320c4c18c890d02760e54121822d020e066418c8313121a0e54121831d010e01846f281a701d2048c0e490a522960c241298cbd1b460a1c193818f1efe1ac40ad83230e3641541749148827704ec08382af064b0bec14d413b83320c74189808700c237940d3810701d2048c0e48667069242942378309121a04ec1928ca522523fc426c814d0f3a19ac497432792ee238c48c4325834e311c89d886322522334222866913f907262b284330aa104ee0cc831d0626021c0308de51256069c852814d1fe1048e083819906320c4c486813b072a0abc14d82f70246066418c8313121a04ec1ca8087020e0abc14d82f7039216fc19281cd0ba638b45064325801a041a09dc32703320c6418e80e9064a063c08387250486021c0e485bf06260a0c143828502ba09d409d82c780222afa09dc349034e379419482c7027625ec472846b123a01947734329834e3e147c08f7f18d639f2193cb83020d0c96083824304be08b20e4c199020e0c64189890d061e0e5412181c9070e08b20e4c10703320c64189890d061e0e5412181c8861f0abc167829a8393066418e831901d2063c17481c9045909de2b285508393021c0cc86b106320c74074818f020e0c4c0d3822702de09a41418287050a09d40ae8349039209dc23588d9012e3e147c086ff14aa190c52342779efe05b482a41c9834e3d4c85282c7027611aa0aec2b70bae072209dc0970c8623aa083c0e903320c6418e8087034a069c083907902763d940c7815d0d620b1c13b82e9208205b44a382750c922b6449c42c792ba285c65880a1135626d20aec107034a069c163904103320c74074813b0632063c0ae82e98a1e0c9a163c19906120c740748107027611bc18c818f034a069c7b290f320f200042e3816d109e04e43d288c10df60ba425982c685d30664184831d01d2041c09d8319031e06940d38f6520f205b487985c7000204e43d288c108de213c37d879f246a028c129822d0c8a2f344ce415d820e069c0d290f1010e06642df846f06320c74074813b031e3d9487990790612171c13b895d0df605b445c904110ee1bb4129809511e612d411684990fb6009c03a80088277069c0d28199020e43cc18485c705d2094c09d846f02ba43c413b86ed058b1bec45f887a82bb0664189890d05d2368c167813b010e1ac4074815d0536151c24283010b8613fc35e413b810e066417486b1062624346d1831d020e41e407481a5034e057421b854702760b3c14d830105621af48778fdf251213fc261845d0b863b3422a892121c904ee0d281a7020e0ba404381990d620c4c4868da3027643cc18485c721e209dc4ae82c50df60a6c45c82bd059a0be444d90411212039c5f2415d834a069c08382e9010e06643588227027643cc18e907901d2311c2a890e9099215a42b3856509da366c873850b04ee0b14500893314aa288c4c789c90c6a01ac33780dd02b90ba600b822d046604ec0cc831d020e41e418481a50002069c0598009017a01d47668fdf029a487c8ff806c8277069c0d28199020e43cc18e90790612021c00085c702d62a1409c87a511821bec09d82db04ed04ee0d381a50332041c8798309063a41e4000816b02721e944608313121a0a6c09d8da3056243bc43891028277069c0d28199020e) (q (ReplayFast.packedGroup 6 0x18fe0008db08c5b00046c5461b80022022304c001143907f600081fc8bf7000469b438d80020e320edc00103b511c600084708b9300043a645c780022ada1dcc001077116fe0008b2c8b5b00043cd45a1800222aa2cfc0010e8d166600087428b2f00048f3459580021d3a2c9c00117cd15de00088608aeb00048fd456d80024702277c0010b9112ae0009248800b000400240538002014a251c0010ddd126e0008bde88d70004251445180021d221aac47f079d020e04183550b99020e000839d0b8216dc5d68397046610f41c2838f04a2379c04180091b1e173c6f5812b1be90d561aa839d0b8216dc5d6838b071e11442ee85e31b1e0896112888088a30e742e085b7175a0d2c219887f1a5a0d546ea8385071e37bc12880830012006400e8d871bbe0d9e16184f507250d561ce85c10b6e2eb41c2838f0c362a421a9c00117e10d460008ca2846f068c0ce8236869b00046d4434b873a17042db84628693170424c43478bc617321a2c001100d0d0e0008750867300046e3432b8a7e0c240214329804e30f2193c5d323910c8665586090806216c0ad43118e36192a181c30301090bbe2f286be85db10bc418877e82f3176400a821d02f20142170c3ef153103161b080c485a3314c08f42c7802a056c5d781ce858b0b6427788ce8557162426642a78bca277a14bc58509950a4e36e88bb052314cc264427d87060aea13ac1f1050607ca139c713191e058438b426fa4a62272135d1af065a096e296885a848f3dec23a8f78847f174c950423d8a5215b42e1418b86ce04240c54205831a063c00f81088403006408141698bba185a03dc07b02d1078625d807b0ae611a20e4c4c1242d069e121821d0395069614a822e83330adc3c941798516072a0b0c4e709950576228883b0fc208fa09dc6ed0e360b12091c5df0b99045e2e884110c29041e2b185890b8503a6069822108360142043c05b1cd90006486813b00020a6c14f831902f205840bc81170002021c074810702460a7c18c83130a7e132c14d8685099a14a40cc813b121a09741ca82a91ab20bfc18082b10052059472d91af02ba144c2d5866282bb46bc0ae4179822e000404380e9020e048c14f8319062614fc265829b0d0a066409d890d0bc217942f387290d5605940bc825d072a0aa417f82b10cc205760ae827505de0c820bcc0e9020e048c043853f099a13b408b813b0bce05e40b28001053e0c642f28729033228345fd88da82f306947a88f751ed6366c7b4411780020a7c14d8117027500060cc813b059600041328021165200240f080370e4100060d28107024603a400090911ea2426c0d380870a7e133435a813b05b2066448682e308f625744da8a17012a16340bc84b511e500060d2808701d2048c29f84cd0d6a04ec16c82d7033200042a190471ed605b40e4895c8003069c0d2808701d2048c29f84cd0d6a04ec16c82d705a60b2c15e84ed033224340008df31bee448488890511eea05b4079895d12721e2c3c6878f06b21e8440e88a310a21a8c88385e7005207bc100830906260a545d78133072a24f449b832f04d60a3c176928311aa49e4032823c8403243414e864f0451069e09d82d905ae0b4c16582bd034a021c07481230a7e13342768199121a0004129825d072a1ca4189829d067e069c15581c9222241447ba847b17d107262a1871b221d069e09d82d30596243412e83950626069404380e9020e0a7415a853f09961a1416c87290622426a0ccc13b020e06640d382d305ae06220d3c107027606640d385910392098c12e8189004a0424486839f053e0bfc31641c9820e04ec0cc81a70b56048c0e48cdd141a09f40c480250bee07cc14885e10cc9069e0c781a706320a7a0e4c165178a165461c8c18833304ec0838b9306de06642ca81a70b3e045c14d41a785a60b5c0c64199804209945068bfb016d065e1658c1c8247021c29f8123099905f670184988247021c29f8439121a048a0aec1a52242426c8288f7502da05720b7c31924cd045e1328117040905860f6864f0459057649f89550d32257209dc10701d2021c29f890d034a069c83c90f30a862a048744123a412132a083c0870a7e24340be8a13020e05741b3817f006600f2074c12301d2041e18e8bd681d3048c157813b01d20c9455840e982460abc074815b05ee0a6a074c123020e03a4043853f099a17ec265415b802a3392083c16f05a103a609d8123055e0b841c080870a7e069c074810704921334265829d05361cf430086b502c2139411382f701fe10e40cb815b17a242942a1914a82b744ec892844d1dc5041e09d80870a7e041c0ad413b82460e040cc4123824604ec18981998e2e021c29f856d099504ee091813b18561c4a091c0870a7e2434091831d02fa30ac0ae836704020e520aec0870a7e05f418e890d052e05fc117836b0065048e0e48123121a332a091c1c902ba048c2d580870a7e133414f858d0b1e06641b28343045507260ae8123010e14fc2658319121a0c4c1ca82430b52169c266858d0b1e0d2c2754199899a142428382de82bb243409d831306320a9a09dc231056e0a7409d890d0626089c1ca828302b904ee18c836513dd048e48681230486091c15183948247059c091890d0e4a0e5418c8bc08247021c29f890d01d2048c26684cb02b614a42e1813b0976) (ReplayFast.packedGroup 6 0x16f40d185b70342150426784eb10b21f866c9839916961c5601d88531ac51506333838b00da0e1415d800d00aa068c0d0871510b22a8401d8d93071e0df41c5803b070a30241cc866700da0aec431843d0f960fa42ec800510d621d42a08d9c8e2b00ec6b18055033e36441cb84d90e2a001440a83a700ce01a456e47158076358c26c83970cce0e2c03683850576068c0d081b500a20fa43f045f580161b22036c715007601b433385bd0b8216dc2fa80611ac613ac44188ab08ca21ec44848ab833e06846088afd01ae2aba448c03b00da36442fa88831ac6361402b879a910700ec0368d910bea1d8e2268d9c8e2b00ec0368d9109b2358a2fac03b19e2358c3b18d87054a17d2041c0830d9117d601d806d0cce358c2de85b709d6067c1c281a11b4e1c542fa86ff1b3901b601d81a3033e358c0368cf104b2004c3b18d9701121b246c3843d04660a946ce86211b4e1bfc225406d807601b43f2c05900ae365c293c87b1b0901b65a5803b0fca358c0368d2303aa149c267885390a6361243dc54f0ff11f9601d806d1a46358c1528d870f5f00548e841d580760e641cd8d9315d6365a036c03b1ac6068c0d080930f5e1f941528d87053a0a6c0ad85d9002a073c3b18309057a07d41198cf116963614036839910b2364a036c14d00760d0c2cc846b0f921d940368095169a07546c647e581261ebc29384cf0076358c0cf87e519e22d2c6c29207029a1e0448b85948fcb00ec3b18d870076067c0d182591b2e0e6c00980930f5e1d0c11986c88ec7067c0d187ac8a4f00ec6b187630a4d1ebe01d8d230346067c02a884b04b233c23b1c667033e0a6c26486010ec61ebc33680dd0cde2c6a3d7c19f034217d433487e48ec70e142db87148cd7036447e45278cd60684552819d166221ec333829b09921ad43008c1b182e160c1ad82f30a4e060c3d78763022922062ec85cc8cd700ec6b18667033e16dc0d082a51b0e0a6c26486011b92220406b8ab30cd62ad2440cb070cd62c2243dc03b10f6365c265853f0c7d21ee01d8d63034606740cf825919e221ec0a68d850a9e050a43dc03b0342068c6b1887b10b2364c02a819d033e2b2404b84a309da13223cfc46f0f3d21ee0d1819f034229ec53280d714b5215e0d1819f070a0e3c12c8250909700ec691805d1b2d1aa601d8db31a720d346c844d780aa11341a24237a37212aa100c39b00b20d0c5fa417380b2188442b41558076361427a8dca80770674174803b046e0fa41cc839709ae003c3548e1a807708dc1f4803b02e6135a01dc01909da00ec11b83e91696068c0ce81a102060af40aa8dcb09ae014400581f50402345a3e6d20319ad05560ce81a102060af411b83e9169605543e388a117ca135c00587cd1a3505560ce81a102060af401d823707d2068c0aa81d88f9b1f243e388a117ca373c3d5c057068508060ec8057109500ee11b83e900762d2c0ce81a11b5e006410084d70f56041415e800b001e38442768cfd1bf6015c1cb834311462f9470a43cb86861ef43e481ad83b2075c15e8253045a08cc66181ac8697068c0cf8399072e0d2c12c8e1a846f1aa400c922d046e0f2a3cac53f10510f2e70d839700321eac0d0819d020a13b47228201057a1e4c7244237833a068411b82bd040108de440887b073200ec0d1819d0342006408284ed0796002c3e68d331c2208dc3ca846f04a6076c70a47cd96961f345ae87e2879706840ce8019020a13b401d91d1079634ca440c19d034222042768019020922061e688210dde00ec5a5819d034236bc00c8201020a0af427687cd0726349a3e6c19d0342007c61787cc90f7067417443c988de0f22432c0a5151601b20c9c19310c336d46b7814d1a09216e40e88a10e95214e903877b0b31212e1a187c890930d0c62247cd803e068c0ce87950f9a02d241dd1c5095520a690f87a10b2d202627683e90fc5135e0d181a109ad201e2e98e728ff306740cf81428fef13b43f1c3990fc51fd623f84a28fe70ed426547f18c4a18223f7c30910e11fae31284751091064e6ff85af0346067c2e0838f06fa34f424c826904ae064c52f809715c51fa61a191ec8fcf100c93441018ba204023f2cae501b22a9a1e5c1a30342012402581f507d20f2a3f1c00516bd1f860028b368fbf0e5c1cd8e208faf001452e47ab833a06843eb442d8f5610b23eec7ab08611f6627a84a283db08442f081ec8faf0b6c08147d583ea06d453747d38e961f3e45085768f9b094c66947b188e6001441047ab9062165a3cfc3e91c0d135e00c804a86970e641cd8e3481070d2c1ce85c10b6e2eb4119843d033a067c1c2838f0106010c21d8143044e1e7c00c84d68f3f0c241cb81a3033a1e7c003800b01662d742dd8b5d07160e141c7837d1a5a36ac6c38d6719ee05b40a6846a8f3f16bc2e0800923a2007424c479b872e13643754083846610f403180830b770e5c0d181a1068a16641f4920311060142000c0010b751dd600087748f3300046334793800239523c5c00118951dfe00088d08eb7000444847558002395a3a9c00118851d460008ddc8e9f0004561474d800230ca3a4c0011bc11d1e0008c648e8700048eb47398002302a377c00117751bae00092268dd300048f446e780022b2a34ec0010f9d04ae000812a8d3300045a9466580021d4a32fc0010fc5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xff46da423f80da36bc4278d32826716bc2db8551025f010c2ec85d10252001c26583af01d504a69168042824f16bc1be872d0d7903ae0d181a100a235cc0254083801a08fa035c71b0c0d010e02180830b6e1704236806a8087010c09380eb033a067c1c285b7025e04a45668ad50e2e38bc3718ad2808716dc2e0806b08da04cc710835100da0d2c575887b1a7236cc0b685f5033a17041c7866312a603ac29f80430b5e0df4113893b0c8a11921a8c3431c4e051630e84ee826701ac2e085b70842118a075c1331a7203ac6c08d00826703ac6808133028a1b24036887b1b6605b403585af034606740cf83850b6e0df43d68ddb06a2253c46b8433129238bc38b809912b624ec11389410dca1196396895e86a303ac6808133028a1b24119887b1b66016c04986a90e860cae1848d68828b03ac0058d00826718fc71040eb828a386c03685b70b8201ac030846510f636cc5758d3902da06740cf813301d6243a099c5b70b8201ac030846510f636cc57581331a7105161cc81451c5d077630f84ee8267016c05780eb829a35b2057c06d0b2a1e8c0b68133065616ea035c0af00d603ac0ee835101060e5c03681a3033a346c6838543069a33b437388350d6611bc05a802308ea34121a8c35100d603ac0ee806d086e11bc21c80630a7e0e5c05781a3033a06841a68ced15d62ca46828cfd0946381c1f784f509da0fa46858d1700a2177426f860517490d46041806a83bb03ac0358b4b010633d2075c0eb1696077402c80571b7507760758b4b00d616bc2db855103ba11142268e4e8693150c3eb4225872e00120eec4cb099e0ce2075cb4b03ba30ec0ee80af00d60df42d7872d0692015c1cb85970f4210e429f813716d210dc237806b0f161f240ee822500d60e5c02b806d0b2e1e840ee8aeb015e10e429f813901d6128c1a88e4886932bac1cb806d1b6a36bc21c843700c611bc1a187c9044a0af41618dcb1c0e128c1f784ed1b7e17743604225834606748da8253002e02ca0eec06b072e02bc2d7837d03ba349c6e784390a7e089439683491b5e39d403682bd0586372c2f189d0869321d41dc8dca844b16bc1a4843683bb01b40308b5d00d60e5c05784390a7e0d34112406b815e01b40d1819d033e38bc5a58db31b3e3404035814503ba2bac69c816d128a243c03388d6828b2d2c6d9805706a101ae6d980571c5e16bc0d1819d0b6e1f7c71085510a86189c02186a9000a165c41a87a1086210bc09b846f00d602e41138144844b20a468f41dd87320e5c70d40af8b5e16dc1848043033a067c0a08551053a00ec1c58385071e0df421b822f04620774125856104d202bc00481c1057629d41124561871e0df4575826883bb08c40ce829f053a16f42d781a30b82068459481dd093215841e880508ac3132459086870ac116ee0b68ded0b2d150623787dc885b133c579406d8a8200ec0368da10baa10b421e84e9001e0f0a2a0c03b0a8233c421687631b211506216843d1b3d10b601d854119e21f9401d87151a4615042168d9700da36842d785c10b6e16ec6c9849908fe128c21b84ed16a211b22ddc5bb169d1c560d1819d165200ec2168d9715d6364c2dd803b1b1a068c0d0801710fe1e7c02545bb807600346c3800f1b220ce42678715061208bc11985ba8e2b00ec6b1854119e22d2c6c2800f1b220e5c3ca84ca8a8300ec2168d970346067c12c80831b21149e2e781228107002c0418d9e885b189401d85271a4610b46c98477252e20d4210884b07360012216c03b0a8210b46d345418842149c425803b1a463674312838b070a0e3c1be842f105e20b443b85410b9a158423d85df1b1a3484604454180763674312842100da36841c581a3033e0e142e085b7071e0df42e785d70baa30246c38d9108c62e24119823b011a33c2293c03b1b4e10b40d1819d16523634312839b0a4e018c3eb45278c4a0e6c01d87f91b0a017c900442d807614fc2a187f91b090296312839b08f610b2036c03b0716068c0cf83850cce01b40528cf10f5a0aea0eac7bf0b25029601d80a51a46075403682a10cce0e2c1c282bb1ac6149c2a0887b0076361402b87148a8300ec26c87af1b21149e01d8d6300da0a846cb85271b2213643c288528a4f00ec6cb8b4b00b201b40528d2303aa0a84293853f0996133c38a45278076365c5a58d8500b2358c333838b00da0e1415d8061054217042db8d9d08d2111c3108863085e133c63a882c814b150402a806d0cce00ec1c581a3033e0e1415d8d630fc2133c26c8d91014a218c6c2843d029a234c293806e8fc301b42a082a1169601543f040a5814a00ec43d847b1b2d1f8601d8d630346067c6c287150927053446940a580da0a842a08493099e21ac33385b70b7a13ac2ec80a5007601542b087e090eb142c19640a58076015404981a3071e0df46c6826904ae2374052925b0b2d21ae03686671119124e036866707160e1424982ba8a4f1d9c2cb44938a8200ec0d1819f0342358c2498a6314b2036454444938076124c6b18527029a214e5a58d848a4f15040d1819f14ca00ec6b184d91b2213241e887ca89271504049803b0346067c429849314ca358c26c8d9109961ff443144938b82024c2d784930076358c0a6852690a7150401d81a3033e06845318a59151203646b145418076015403682a10cce) (ReplayFast.packedGroup 6 0x24862e883e507c61a4c48ec5d1039d1fce2ea84e907761fcc1e048ab8c4615da444c501023604223eec54d0fb917ee22385fa8f2b16142a8472d87de1e52394c44311550bbe16c82ee86db0b0c354429986da0a642f2872885330a641b680c10e5a396c39485a905b222243708ba30dbd0a661b680c1044e00cc14c82d90e51030616580c092330174374491380ba18945f0490d8b1630e2484c057073220a2482c5e30a16240626688fd89920f9e1f38dd90b0e158c68681a091ef188c27748f38a162c82477c803108613e2475c5370db5073e2c685c0839b0d740e781cd05ee0df2474c5d91691239629991ba8e631774726426184c207aa2e1c2d10a6a2bbc101428f853a0a3c14f44bf899613242a384ff0341107e23d8625088a4a5a147c2f504621cc411741e78c4e150c2e441e583ca079c2e140d5851e0352024c04f009212fc20f48e384662d9a46dc4431cb906460a18191028d23662768beb074910b6264853f085906f60de8c2c91ab1884221874691a311d4656874e919b491440988bba39611ca43dc54f10f613320aac50f02aa22ba45ac6ff17b921ae286886a915711dc2fd48938cea224640f85748327064c266488d910641cc286917e9107142c287906890ff189c34e487b8a9e1b2243ac3ef152e3142435c4cd004e064a430c4c90a8e08fa364c0bf09950ba63648d1505d1215e14e8bd7006503f607e889290a7007453484051721212e2c38496860f0c1c38947f986da1caa3fbc05f00ae3a5a3f6c05f0a86189c30447e789ca132a182c5d10fce48646898007060a29b453b47e58a5606821fdc35d06f900ee01d8ba2869f17b41fd834e89030f1c240419186c206423f0c56b0fbf12dc0d040c3895a030a3eec50709991f5e19a835f033d06be312823b088e19540d745c386ca170a3eac243070a071a3dac2c90f5f13840d041b5886e06d421c45af89d216ba3d6c05719191e7e65385768f2b20ec2394785880e06823b3c39b0cc9062e0c5818e8ec7136474d46cb9d9e110c769427f85e207ec36540c384fe030a398c36500651cbe2f3867d1bb2161c0d04715852a221a364c2e90a1e04bc09f84cc8a07177c01387b5007e143428185870cb237642a481a08d6f162c2c884cc8d5346d466d80f2838b188c0e242398c4611ec11c843082a719540a984aa842f084c10b819e8d2712bc33fc411077d19662648a730999193e27485f48c570fbc1d045f58bea1322303c1d7245e0f3a0ccc29f05362c4c19a819e807700ec0cc4605807648522fac03b23e9170e01d8e428b8300ec631423d807608f22dec03b241d02fe01d80be8b6f00ec55445af807648422b0c03b1501041e01d81068a8300ec8fe42c780760b1a0bec03b02f9121e01d8d7488cb00ec24342198076086222ec03b08b90e1e01d8386849b00ec12643d380761fb21d5c03b1a910e5601d8da2871f00ec5f1438b80762ec21c2c03b19210df601d8bae86a700ec650435180761cba1a5c03b194900ce01d803285bb00ec398423f80761a4a0dac03b0cb1068e01d864e834300ec2e1419f80760e520cec05d0009064e01d85cb07ce161c6ec84c916b229c20aac5cb004a0b740f886bf0c0a0c1433f85330dbd04ce22a8436825f0b6c14f40eb872e02be1d391df0ae901c601d85e30ac6142c6ec91f307cd01b601d800f080a14341f083e50b96018c1e0803f0e7a12bc27091f280d711dc94b40638b960f4c1df403b969600ea021c39b0a8100ee01d85bd0b5e16dc075812f0a26010c2a884cc808703ac021819f034609640318d171b9635fc0a68057025e39141cc80af0b2e1e842de803b0b5e144c1c5819d06fa2ca416f84cd053e14fc184813680c7010c0cf81a304b2018c03580eb0b7a00ec2d7812f0a2601b40ce819f0342218447b890f01ce248a035c06b025e010c0cf81a304b2018c6828057068604bc0318e4903ba38fa031c06d00d613d403184a308de0e641a18043033e068c12c843b086e14fc21e81330b6e0e1438b85970ece0d0c07585bd007616bc0978513033e05546c18e69029a01c4585862b09dd05562db83850e2e0d0c0aa81dd1af105562d7837d01d61cac2de803b025e144c0cf814d10522c343728b0a8267346c0ee8d0e80c703ac2de803b0b5e04bc2898063099901ae021819f034609642d7837d01d61cac2de803b025e144c036838b033a373c6da815502662d7459482df00d504ce0978db50732373c1a181dd1b8502be68b8d571afe0534057412f808606840d188588253177c535412788ea1aca075c0eb008616bc1c581a3033e0e142e081270996133426784e909da142c0a785cd0d6e0a6c15082bb0f5a00548e8849916ba064c21d83990946165423f8b350f0233b49038d1e824f03ac0a780eb0b5e16dc2a881290342010c0d18859001e47440cf825900c616f41c58385071e0df426f8269032608c4116829504a206d415b80510dbe0fa43fb81268253068402181a310b2003c2d785b70aa247440cf825900c603ac1c583850b820e3c1be829b0b9a1adc1348499099208b421b83a90466094421e805103260e641a187c90faa36bc67e83531ad503ae021806d0716068c1c281a10baa17642e88129000e04cc42b812f057614fc14e829b119e0c2415e822d04a62164075801707560ebc21b84c908de13b411f8cb91a7a)) (q (ReplayFast.packedGroup 6 0x3b677381bb1d0d02f626883ed074901be544806f1a8602f470980ed1c1211dc5ea839700ba001441a86b319d646aa076c0ed197e2a12076c06f1a862f5422280ef003a01bc6a18bd5088a02f4709805d072e172c0768e09068a0ce400283e9099e20d41f1846f17ee10aa076c06f1a862f5422280ec81df3824076c06f1a8602f47098bd500ba197c5f68338817b01bc6a18bd5072e3604542844500b2001419c8835099e132c29f862523f1028e66181b080df21ec5548bd5072e172c662806f1c12366400e8cbf1c260d4c5428bb908de05342cc859f0eca48d4432846b00a621ac6a2406f998a2aa454b882117aa0e5c0518e131b02005c5428bb9029a16542cc87a30eca01bc23783cf09da029c34f890880df10ec21b853f087a04d4037816b196d028e6628aaf01462ee2053c309051d028e5ea8a97102a208445d83e915520e5c1e585990b3e1d9491a91b901de0f3c27680a31a8a00643ae8a85029a219423591b5014e0af491540a38b3e48d42ca878d03ea05b402980a303a602f4076810d00a103be5ea8397155216643b285950f461e3454b881508de0f1c21d84370a7e10f41d38ab1150a1d746a2816d0b7603640774ab1829a2ac2557ccc515522f541cb8d4f15222ee40058a850b2a16640a687a30eca2abc237843b086e14fc21e8ab1826a025c0374aaf97aa0e5c5548d4f1772167c91a85990eca2a440058a85029a219423580530d5e3512235c253012a08c4184846a879310f42678437079213221e5caa91a962f541cb83ca955321ec662805b00ae384c6c08a84954f14fc4844a97952e384c6c08a85154e015c5444aa7844a2f52552c7570f7e06b254bcbd5072e001402d8a89933a3312542cf1b0b9e3c4a357c02505ae29e22b4c1630ad20582149c4c905361a3417d86af05250e86922881318460e82540c597000a20c453dc81516f529e62e5894c94e714bc4f74a71897627ba537c01f017501f603e8ba091df15ec1e3851711dd047617b811c94d3133c5934849842e31c217cc2f904051dce11581a30539027e88085d323050276184853f010d026e1cc809b0d5203cc55e878d013e165204dc399013620841e780a1013a212204dc7570ee6026c8da4a658b96298e16c855a8f9f1b143e786a08ab700a413ac2750ab6066252fc47f03c52976165819e94b711d40f14a5987de1ec2246c48d03412956110819e871b017c51f41f383e207cc0fa8253071921e67a9805f1ef51d6e31386648c370e6c3a941538c3a054a0cec19d0eb50e3630d88790719118623083bc949f2bdc66383e29497210c27b4a4788de094c30d476780be1d9a51fc39b14770d0c3a74a398736017c1a14a3580ba0d0a308c61723661842518c54703410da6361861884131b3439886bf06d20822514c531020d289e2578a1f039d288e2b287ff0aa1287e2c68b6c943b0f1c28b83f693930a041428abe8e5f158c686872e8d030a740e6829a8c570fbc3158bed0799096e340825a8f6b13943da47b187321ec22ddc05b0b7524be31289c882f718840bd483b873220ea290c399125d044e290811283cf017c0f3472980ba1ca23eac3890fa908e602e8238831f12a40c744818af61202135c2d904d5285e1cc8576923b0a2495546938d262472506c6232231282602f8e4a940b1884568472f80521cba500c39902890b1e2ec82c683070d6c0c1488980322222130c02104c123a600788e88d271744349406d803a01b20d3c00d034d27f62e78e5087f70bdc1fd433b8676323a3f0c5310fc127ee2b38b468eff17845fe464187321dfa2c1c399184a0f3c32085748a471b342e786890682394226ec5df09b90d3e1428c868307160c0c1418f8a460d3a09fc58b06c204fc0c749f586be00ca4f7c5650b0a068241dc47f0c4620ec1e749e78bc6142c1ef49df9632250a4eec93d13af15340d049d38c3a327a4e8c2db025e143c4e7c6b1138924fe46782d90bca24fa4e4c47514f22a524e2c29b099a132435e86c10bba1aaa2d8c5850a2616c42a84857863a05fc42b822e93830ac415a819e9377008c2f18e0c8277188c09d44c58bc6142c5d289b90a8e13124dcc4890906068429984be936b12e45e647458c3a18b432a874493632214550841901060c9c10f807d00a226ae17f8bce934f0e5c1f78747238e13ba4d1c19f049a087610e81c6933b0c741474921902a1efc40691b903591b3e66481b08c9f0fbc58b45bf80b211142df45a58052179c0f743058bbe100c2e886111cb21b3c299830489bb100c490436b87321992175c5d50c9d02b605681b786d62f1a089c0db05d613740db81128b031ccc2c085a493330e641cb90f4931f0dd492289429317439487583ef21cd261601282d7129926065bf92cd1185172602c85c892f70a9445681fb1756225a4bbc455034125a61f78b9892cf07ec61a495d8a661aac62b829a8d7b0a7c35886bc92ab001c2c3858b0175254612b861a929b0a6c49fc93f053d251e2a58560928b13a42654943873213ba099c4830265250635f86bb06c6396a49fc27503e635643eb46eb872e128c37584230cc924f626684cb1273141449bc4e50341224644888ac9053015c414492b80be022e2a1892b0861022604489b9011524ce65a88c28d1f172c347492f828a11fc597492b8dce20d2493c3ef11b2230a492c485086d) (q (ReplayFast.packedGroup 6 0x3a9c27a87928d97094c1ca8e7d08fe076a215c397133a3aec12982db059e3a9c1ca8e7d08fe014a0c4c29d04a60a6c15e806f0c3e10ac0c486d918fa094c15e86cb1ddd1b6614d82bd00de187c2e885d50bb246d43e091b9103e12ac1cc8f031da23bfc74a86ff054a2f720c4c29b053a10ac1298313133a0d7415e806f0c3e1b642e885d9001e48748e88189236a46e439782cf033e16f414186eb1da23aac75f8e811dfe19540b681fb16451bae037861f0dd51cbe78286eb873212aa36cc29b053a10ac1298313133a0af436c82db059e0e548da91b90dd63af473f8ea90ede3bba36cc06f0c3e3be4365c397189110ae4ce830903de172c00e8009001e10ac36583871b320b3c7648f0f0dce1b62365c01d04a6267415e91b50f9246e43ab87a50d961b6416d86eb0d5e3af473f80871d511bae037861f072e12aa36cc06f0b963be476484d31e1d1b2e15e8253236a46e4037861f0b960d4c2558397098a3be2215c35d0d2a10ac134838910d60b7a215c253133a01bc30f85cb070e366416680ef151a46e421584aa81df3a8c07781e71d590ca61cd8543093507be2e5801b14f20b4c19481ef10920c4c3b946bf80de1b2c0f38ed28653006c53c82d305960ca434e829c8d5f3bec75e85431de11a7612e8313033d0ca600d8a7905960b4c14a8033045d054e38d815281df3aa446d8eac80df01bc07783291a61180e014872e8bf3216c46144d589da0b82042c5cb003a10241f184b500a20be4042442b872e0e6c77841ad872e15d42c992030eae06b20e4c6270b25028e1ed91ce80e30a7414f824b05ea0ddc15d406f80de17ac03881a90b96219433385db133a3b14051839b10d23c2c0998d991d0e34540b681c91e3a1b144ab86d912ba2b020e4c1310a16035e2a585470f5e1322051cf1f0c46267476281c91e163c7c0f8828f0612028c743806f0bd62194333807109de1e941dc80871e3a3ac416d80d683e314fc2b041c981463a1c4ce8ec50c7e150c78f40a380e2172c6cc8f0b0c4a01c4011806f0bd606a443286670bb60e7403883c50856064c09a84ed1e3a2b143018ee680df01c445d839d00de199c0d485db03923c2c2e58d991d0e028c75888bb072e01bc3338a670cf63b9c237825710f6014c76241c9917613542fc40a39176038c35781c91dcd01c637580711e361afc0518f1c81db491440988d90799028e37580a31e021abc75884f5073a01c40d485db072e074459d877f04360af41658e9b05a2136454c83e900a232f40f880ed133a1d5473341f18a3207fc34e81f08dd7028c59c8ef48d7f028c288c01b127d11ae26183cb8d620cb2051cee71e020f2c05181df0f92491440989270796028c0ef87c1240607ec2358cd71d350f2e05183cb1dcd135602f851087973c04037839909aa3a6a0f8c43d0795028e15e80a31dce3c0478985d11dea07241618f1d1e26174477a806f0ec63c4c14d82a1053e01bc0f886bf1e3e172c35d86c3073219d442688aa8d7f1ac426541f183e213fc27686670ba23bd426184eb0e7a267476284391e16017c37543638da20aea0f8c5d11dea0724071829b053e0cd42e584c9099a1afc4e289ab11ca1b441b1810701d2067a051cee7057a07ec51a8a3b03e21edc0514a3b872e0a6c1508f070362480c311857483e346e40eb8833238a0fbc0f88472946b11ac15e829b053e07ec19a866703520aec0d4838904a23a6c66b8a9b0f6d24ce3118f1e92430e6c51a48bb9e26174477a4869873210aa432c46b00e23c6a359c00d15211a7602e80ec8c07172c2358ef50ba23c4c3e982bd0ab517e61cb8a3a8a23267476241c99d620ca407781a91e2601c478d839d0856006474d84d90a220af4444829f05362c8419a84ed05760e2417c822304f60c0454c825107d2014430c81c9015208b2288c0711e363a6c19480ef072e135678f8623084f12ac2c991b90f7e46d454587c286530ca478083ef00e23c6c21383cd102e477c4b48e9a884f0ca478083ef0bd613b426484cd0ac6109c00b8e87099e01c41ce8b3d153a11b423784770795109e038839d055a176a194c071073a17ac03985da83e3191c2fc40d78652180c288407183e23c0400e84d51dce01c426780d680e307c4780801d09aa3b9c03880d78cce01bc7808c5d0856064c211850b0542134478e40718cce01bc26a8ee718ba07ec0f88f01003a175c2e7839d072e2dac14d829d057a0d7474d80711e3a21ac215819305be076426884ed09860e0417b87c9190a1e3c409834301e20e9c21380d715ad01c60f88f010b9600746868071026113561cb81f11e02007453c82bd14ca3c740c984ed0f263c7a0f8c5cb03e21acc773801b130a24fc75884f51e3907c6333806f07de07c4267893283e307c415084238996173c14e833b052507c633386b31dce006c26484cb0b0a135403783ef078a31742e785cb036207d40f881ef057a1abc46189810d3a2074450893f05963c7428982d10d4616e429585ef164a01442118cbd18e51356333806f07de13523d1c92107491ace62e866700de16ee0fd8aa51242167e410892689a307ec1618c34884f10f429f842708723c2a235cd251e3510ae758886b1e01108e21e846f08460f2e21b8f0a878f188442f844310d10d1626684cb09da250c92280bf152a3c2209ac50b032503be78985d31dad) (ReplayFast.packedGroup 6 0x13942304861a2fa1c44430486587320e6c8bc917f22f6460467c917d0dfe1b141838a5090c31bfc42dc6c514a12126272889e8623171432a83108fab1c6c12145ed8bda29144f685f112d917b63ea89650bda25aa3eac5f30bde27a23d4c9570cd2256a375c3ff07820eec00386ea8ec70c04536472f87fe007455d8dc50b961bae2578aaa8d97104c0d046bf87320e6c85d90071dfa058c0a6890e8d5f19244d6468788b225da301c4370872120c13e420395de080c08f4275872e0e6c15e82c304ea4492300d013029a431a034c06900ca019c4bc4069923601a4488442d8fce0682120c2410775102e68185650f650ff626c81750ae90fee60f91e315290dee41a8a7a8693142c2168130868b179c2648603099907be2ef8dd903de0f92194c5e514c50a16226828485f70a7c19a829a850b25641d14283887609f62a58a3084cf27bc21d420d85860834546424385862fbc106cbbd0d49082e0d0846d0b0a10d20f7c40b03410756105820d033d069630082fb11d60f920c4c9fd1852469a09ac319033d03be60984910192218426540c995b614c40d040a38d6e3552042c0a3019201cc04291d104be099c454800f033e27042ed830105fa19ec2078b32810b01cc06481ef014604d415a8e01034a032403980a303de04d40c082b50562067c14182850d0e1754333801d133a0a7c184886b16b2064c1688505099613b40428051034214fc1f485470d5e075417c80ee82a7016c73e4135826a0a7c19a831904d20e2415d413586ca0bd413e82688193007415680a3019200744ce85cb02a606241c4822d03460a2c121813506a602dc17c8ec100b63a0a17cc05f00ba39e2121c0a30192054c0c48389045a0a2c15d86870cce26741188309003a068c3af81ef0b96090c1f18353016e0fa435780ee8487028c064815303120e24116801d0346172c09ac13507ca03d4297886b023d04d605180c902a606241c482bb0d0e0f4426440ef80de21ac0c984cb09da14fc0ea82f901de04d40bd8ebc826b090c09a42f982f639fa121c16d0ed507567718ec11d5a3a0c78782c307f9032618980c88313270400e819f05f20bf40ac80f5081e176a0a9c37706f60c643d4413580de3aec7718edf1cfa016c54040c9867a08aa059c19f072a2122051c29d06260c2414d835d057a26740a98189026a03240ea80a3128e1584116853f0466090c1948ec70166003422987d500e63a240cf8f0307fa0b3c27a8f2086530a7414d822d07f615842a385d70846229c2718aef00a206843f0824084873acc12185cf239e3aba051c1350146075637585d90bae3bda051c153031204d405186af133a0752121ceb30bae3a920eac06f0886187c0ea8ec700be0d220eac29b057a01bc2e785d70846133c42f880d102a46e437381d91d8607ec75c40a385360af478685cf0bae3c240518ed2826b0a74184806f03aa0e5c24d853f0ac2132c26781dd1026267409a885f1d8104d614e830900de07541cb849b0a7e133427681dd248a26740a9861f0dfe15b492986f70536062415e84ab237246d432483cf03b207d42b084cb189e03fc189827306ba07bc19483451dfa0074435813507a20b7c121838905f2003422987d0868b2c140928b548487007414e831305360d7409a82df05f203d602786cb00a1032614e831305360d74166819f019221ac1b8818902a60c2415e899d00de187c39786eb01ea173c21184cf0486173c1ce806f0c3e13bc1a28c591d721afc1f783a0868b01bc30f84f11e2e0d1436cc53f0771090e77f8ed1043b07ec0d640f5853a0c4c14d835d059a067c06480b30dd503260068243043902ce0a9829d06260c2414d835d057a267476381ef1dd201bc30f83970ec646e40ec81f50db20b34435819f1e0613bc07683e9003230c474480c900a203d405946d99d8e3acc42d86d91d11216e3aa8b710699212600b80c902ad1d8e037861f09551bae14d82bd02a60624397806f0c3e1d8c11b86ea8ec7346414d82bd0baa028c767472f872e34641168233239e3222357c39b072e3c342ea8ef083ab267414e830900de07540d485d919160ca4778856100e614fc3578eee83ab267414e830900de07546458ecf0652003c76980090ac2007429f8ed10d5f0e6424d41d580de1bfc14e831304e606240a9829b0c3e1d8c357800f045a3a4c11982a50f86271c0ea46af80de1bfc14e831304e606244ce83090536474468a872f0d5e0e644ad8009243a00747558ebf02da3a02357c06f0dfe187c24d85750a7e207c26584cf0cee0a940d5812b087a10e435785d11d311cbe03786ff062609cc15e872e8ee7047452a476380de1bfc1898273057a07ec397c72f00de187c0df472f862625bc08e83fb07091bae68c81df1db106260f786eb1dc2007414e830905360d74435813503262d6416f850505f20bdc0ac80851dbe06841cb81891dd2139c21146eb83de0a74184806f0c3e0e640c48ee90b9e17542eb8ee51dbe3b3421184cf09e11b6600b91d102ae1b2e521822c8313267475d806f0652126c0f88ee282a70a74189899d053601bc30f81ef03123aec0a9800f0012474400e8e7d1dc210ae02d836a82a707bc1298edf08563b8400e80091d2200347668153026a3baa0a9cedf072e01bc30f8575103e04b477485cf02a63b92215c397057a10ac77586cb059a)))) (q (q (ReplayFast.packedGroup 6 0x73c0cc810f1aaa05242858a53072e08b45878ce901e21c6c85b90651f2208640b68433129e1b8c4ad413d8dfe256a078ca570c622932032c1cf072e0e642b0854f0b0a1594261915722ba08cc13a84ed045e294c116835f00ca16e4280852d0a5e13fc236905d031a456c18982b913320bc4078868d1ff204f4335915881e30e5c1cc915d052a0ac48ac86ff01e2241c07289d485e30d7c129839707321a74891871b04190ae600881c7055e27243eb40658ac2294c119822f071e16140e783970732153c261915722ba09d44f78a7108ba12e4777823b21ea0ae46f2870d22b21bfc478806512610ae61cb839907020cd415c874122aa1b7c2f641cf88aa116403c823f071e10ea0c7c07902870ea436340dd8032013a03cc0790a5224e403c856b0a5206842c883b3076a073c2a0827507360e6406e845b230245ec3f985090e2245f483480c70dfe3e5450a895b012e05b447890bb03c2050a06ec0790ad60ecc1da81cf0a8210ec2344079887a0e6c1cc87cb0b1a01e40c79269000e004c1d88aa31b823bf480385730ae243f48c0917b047603740b086ff22f9063e0c784cb09fa27ba0c7c079031e004c1e085d50996219427f89ee831f1cf423440798b1a1f2c21e827508b611641e987870876153c13e8a730a5a0bc41e081630baa063c03c42f18b1a10ec13e852d0b0a12fc539854f08b611643c383d30f9610f413a83b702c601e42da8e3b031d01e61cc8079045a2c942f690ff1dfe08ec8c14079873225f44b0897f12ea262447c8911093e0bc42f980d900f11e1e3c3827d0b6d1e1e13a852d0c3230fc225cbcd045903762e2893114420374225458d8b1a15942654693a02a08ec74b466b854a245c33589be8b1b16340d084fd09fe1d641d8869307821754432418f873217141198c5b0bda461c8c19009230a43fc37f818e8eb310cc2b046f58a5224da306ca570c8628522cdc6e30c86282a0c8c643032110d6317898687a713f42828687070a13f4241893904fa132a1c2c13304fa10d21bec6430c8e26448d6897286db0e5c286906286070e5c286906684eb011c147424383422b6c25f4219872e42dc0718f9115ce05b44a4895f0c86254a109c09706d9082e58f8b2b086d06662d385ab0b5216142c682190415064632389b682931ecc5388a7c821f13f430185050a9e1ecc2db85730321011e08e831306320df41c2402f808e0e5c1cd860d0a164594286905f22ce458401781f509da043c2d9907723521c6c1218a4d224a195410d915e8223159c344410f872e0e6c306850b22ca143482f850509fa459c27684650342102418140f18f52252a06ac00f002e104c065804a808f003c8e8802f83ea0e6c1cb84ed0222043c306916122ce3bc4286850b20be459406a810d005e011c18183d704ea03c43c3878d24061f1c66a8bef21ee083c89240d58222166c06a810f0c1a141427e859b03420e5c1cd850b22ca143482f81111de23e248b081f509da1bd41eb83d907a209d4025800d21ee335411d87b718ee1e24892811d01e6084c0b5816d033242bc2a483d302911bd62cd810f072e0e6c306850b22ca459c8b0907723521c6c52686550cf6457a2cdc10f072e0e6c306850b22ca143482f81111de207d41cd839722ce458430684ed003a102418183d7096a09d45ad800d17ca43dc44c920319a90c0e306839b072e2bfc3ea9124821f043c27e850d0b3624e41818859097612d442946c7871e132a336c5d51c76159c4a2459b821e04440db444fa332464c37f9194836f003c202872f077a1cf43ac410f821e06dc0078aa1089e2192230c39b073245ec8c086fd0dfe45f42ea8e3a836f0e6c1cc81111dfa043c1cd839922f64604274917d0dfe1394388828910ca17440db428987360e648be917f0832482c42d41b7801e0e6c1cc917b230213a48be86ff200e171443283bf043e10f487e823b031f0a94225410f82220e6c1cc86950a16141c28784ff110646048bd8f951dfa0a2427484e522fa068438890070606003c37f8413120e27c4087818f077e289c25d8a1511e2025c04c81b712b5063e0fa839b073217142e885d90b3643f4528823b19aa063c36387b885130e6c1cc81110a163bf48bd918109fe003c550844f22fa166c37f85f50bb2132c87e8af104762944510898d0cda0a24128833d138d113e2ea85f48223044423041b7836e26ca088c39b0732142c8bd91810a0e13fc1cb91530eee45f437f88830a1e018437a84c309ca068438890070606127422f8413147a241c4ff89f1022215541fb8825089d1bd61cd839922f646041cb91530eee45f437f81f50b8a2a842cd87df0b96176426590fd0a7e2bc45108a510cda06c43dc92530dea1c6435d82bd186a144489847df8026212436583c08eef004c2ea84e916e621243ef83c088c30e6c1cc800b0eee21a443590fd10c2142428082eb07320e6c8bf917b230245f437f889f0342139423087e71542482c2b3885b90b645e244fc45f110a2192430c399073645fc8bd918120d2227c29584190a2645e42d38585128a482c430489f913e17545ba489f87320e6c8bf81f510ca45f410d9131200e0b0c1528c3490d713f42868505080a11840d080d106062162434c00b10d11dde005877710d32d3c3064777843e002c3bb87cb0b4614a427484c308be24f443244618026) (q (ReplayFast.packedGroup 6 0x42ec7ca8e371c66401c8bd8af10dfe27c45178a1512b6127c04b816d11de23c40a881e11261052605f839b006e0e6407e845f1dfa12ec25785ab0b6642ec03d8f95200e058c0a6891f11a6025c04c86bf187224520a1c037073601ec1cc80bf1f2a03f413a821322f646040a180790b6616ac25d8551128a1c448be86ff11e22854581809700322b9c4ad4143828603f205fc0fd040a02fc25b818e817f01ec01b80fd02920814573850b0a0a09d41cd80790b6612e42a88d130fe633e438885ed1f42431c837844f017d084e07e807b006e12bc50f8078840b0814257803700f6212c266420586fa063407e41cf8dfe06420a4c50d004e05241f0818d875213220a4c4af022b212c01f40fd806e03f4257807b049e118a07ec115006e03f405b846281fb0e6c1cb8037022a0e648a9867d224a01ec7c485ab096e0f844f3802722ca417c1618257029203f4556899482930e5c01b839b0732454c08a84b707be177c8af84bb097201ec7c482f1027b19548b04115806e0e6c1cb839922a6143482f850b22ca09d4276807b1f12045425784b709762bfc892813d0f4e014209ec2c3139a238404c8212822b00dc1cd83970732454c27e846313de1cea078c4c9018b15ac3d740c381721b741c0830119a102e634782670d1102de2b2856b098d01ee01b8bc90e7a09d42318467096e031a032c4cd099215343d74047834214b4148403780ca073c41b8149099a13242a58047014212ec13e853300ca073c266854b09921f84023807b043220dc0a480a1016e025401b91d0816f073c0328837029213342a58047014208641cb839909921f8403d90ad0e7a12e413e8c531ff2005c05d8009018a01dc0c682051dde058c16d814d22b61cac07840a1816e02e400f80c5031902561cb8399018501ee01183e0808f0194266854b09921f840a48219039e0e5c1cc807b1f0e0f7c4f385df12ba08c4023822d1f1626d42f6407b822a01940e788371a2a13342a584c90fc20e640508a07129227942bf819506ae025428b88e7097601f413e897d18a614cc13688ff1422039c39b82f309f2211c24a831f065e01ec48f40a1822a01940e788371a2a13342a584c90fc21cf410c839707320a0c05084bb04fa138c1be915d22b2455c388813c822b01940e788371a2a13342a584c90fc2052410c8399133e269449d89970afe145c19a809711ba12ec13e8c530a6623ec4d780e705e613e442392ad02290cd61cb83991f0e3e4c4f387271f221c6c4db42838142026446b419b8c92191c52640a9815230e20a4c1cf00ca20dc10c83970732066c1be90ad22ba0a0c24e85ab09722c3c8ab8335140e279428b8148866b0e6c1cb8399066a0db428b8a1d0af6208c41e884306bd0df600e83e08507073c032883704320e5c1cc90ad22ba455c674828307360e5c1cc85a90a2a2c3c0a48335093e0fdc411883d10860db42bd835f890213e41af809302da1c6c61c895e86db28cc3218a2a86bf0e642bd84f6866b27cc32189e882930e5c1cc8a19140e2794507871d0e36195c0a483f68337073c10c8397073212dc1af9157039e12dc1af8219072e0e640cd827d083a0cd432a915486bf1034141433599d212dc0e7883704320e5c1cc83350876152c13e890d0fc22c3c2068953149a42b48ae8f8702da1c6c82e88af22b50cd625b843b0aca3604236430389c209f2178ca0f12a6025c47642b9a016404437f900c84cf0d0438b4219839e019422a80d708750836481890b0c8a23ea0e7c4330337019426641998bc626e45d241499496208a087cf9304a6095c1a8912e81e3248c49a8697125901963ac8064817f05b44ad406580ca043c27e826680cb0e5c08780bf01e201940e7843d0b8a12bc25b84b915fe066c2da8149060644bc2859177033218ec507886f0c9246e45464199872e195433d916c829312e425780bf0e3201940a4819b0322190c32286e513b6089c4cf4149897212bc05f80651492261c50786e513c2089c357410f817e1ccc38c80f100ca073c1cb83991c32457438d871d22b6141c27f845d1dde043c0a4849d095e12dc0cd85b503221bfc382819922b2130c2a791a7215a1db48aa865513d2286c494851d029a49d20cdc98706fa25f20ccc6e30b3628da0c8c60d1491052639e81a0821f12e44da89ef0342260c2b886e31319030e2f6861922a902fe05f858f198102fe0328991017e26d452640bf8d9201944c885b514ae03c40e78397073202fc8ae87050dfe09d44b88433071e130c50c89f3144a12842f8851d07ea210426d40bf80ca264413a8971039e13b41cb80bf08660e3c2438a1913e617c406180231b322e3c2f1916b224e1434323820d20c1030e2f884a1072e0e6403e88f507f220ac62680c3012e06444af828123b902fe03289910b6a295c39a827512e20e5c1cc87b3148201f42ab88f5033612b421d83d113e602fc2f88a2507f21474413880b0af2257c400805081e30e5c0e791730732455c28591710e3641dc0328991136a293413a897101e227cc1c783d1087503c61cb83990be2196c254888b0ff60fe2032c1cf09da0e5c1198065045a094c078917306da142c8b8871b041a1584243912881e30e5c0328233045a33a40e7819914a608bc27e850d021e35540a480f1060642e47c9816d12a618c44ad40f180ca13f42868233045e) (ReplayFast.packedGroup 6 0xc1c01784390a8e2bec21b8399000608b411780f30a4a019c65e808f217e3c0480580690925023e0178079011e18c431a89f8811f00bc04740f3805e0e5c1cc915d22ae456437f8079011f27fc3198a4880cf004c0474003860e00bc57d8399046602641a58067220238f48c4918d217e402c15287c30f7a1ee43d29253005e10e429f80650006171413a828f0612089c19b8139026e1be437d899b135a258c4c9835b0666129c3cb82bb060226ba033c02f00ca0a3c113806681330c1c0328397073245748ab91590dfe26cc04ac227051d019e4cd89b30c5e26b2032c02f0732094c04a806502a2026407980fd0026045c880918920163c04152822d114e2bec62f819111be245c03389bc81fb026404a802f01fa043c03280f302a20e64017809501322dcc07e91012312402c15284cf04a63c0421c823115f614fc184879d217d03f604c8095005e02dc1de80fd0991043e43d810f0606022425a8436821f138427285b7099903ce04a802f021e2dcc04c815100ca03cc1298437087230341168afb0a8e03bc181827102d612d412c8191031903be1de84b101dd05ae04c802f087210dc2c38afb04a608b46068095021e2dcc0a884e10f6a0c0c1388a6b096212d413a8259031e054403280f307321b7c2f6918520120a9487f41178132025401785d509d2045c1dd409982a20194079809507360e6487e818301321394274900722fa0a940c68b8502d6004c77e823b00f2064619e82bb031f0e24128418d805e06320b5c39b00ca0e6404a809909d245f427084e5030603cc0178b85031e0efc0c8816b034208fc2c781cf230106462098094831f025404c84e5030613a45c2815100ca03cc017839b073217441d791790d5619542f689f914920bf431a82bb067a01e204cc065012a094c04c418d937a270c3178711138d060e032839b073245ea0b5c09501e605ac26684c909ca13840d081070b0e066c507416b812a191c322816b1432133426484e1020d05ae03284910b0e13320a8c06507360e640a8917b073601941cc8095005e00545b9815122fa218c27285a301e6460438886ff1492191c3228a1514ae12c460a4163890a12320a8c095005e0d2a03cc02f131a10d44bc4065812a09d4017815100c701940078853080a00740268063096a01e41de4151812a00bc01bc065006d052618183ba81e702540078095005e03cc1df85d10cc20a3454940f381e617f457b40f3805e025407983af0b99043e007809481e70f0c2e88af6812b03cc129802f072e000c1cc85c5086e10e4118822d0a7e0c24358810f0d2a052470c8e1d15f645748568151124a09f428a84ff02c62f3404a8a3314061bec4af8a4d118215fc25387a509ee04dc421855f100502560a48397073203cc8ae871d0c8a00bc21b843904a608c40878afb02a2058c492827d09fe145404986950d6228ac4a984f7108e1d840c1827501ce083429c853b0129058e2c389d11aa905460a48397073203cc0178afb215a043c21c825304621ac421b8587027e3e1c24c82570966448c1b9905d02da257c32289528293043c01780f3098a10da087c0f304a600bc1cb814906a2340c0a881630e36043a0b1c02f01e610dc2418d0304a60d4421c82310d6208b41cb8a0306762f3452b8a4d0c5e44a412b8f8c82a33e4412b912c829303cc129802f087208c435883090a7e10dc2378397073217148ad915d0e361bec45c88770c9600bc501839707320cec8ab862f14ad03ce129839b072e0e642e29153029213b413a85050a1614348b091670e4e16948b2905f0e364494161825713b21a947c488a3113a008c3c788bd01e605ac05d846f07a20f5c188864b22be194c30c86150b9e06920a4c39707360e648a982530292169489282571f12008c0c98347072e0e6c129839922a605242d2912504ae3e24011816306de02ec247815082c70e6c1cb916504a60e648a981490b4a449412b8f890046133426480090ac6459c4aa85510e3607bc90d831d12e2457c0e081fb21ed05261cb839b04a6052489282571f120e6c1cb839922a6008c26684c9023a00242b1895503de154490d891d14250546720823082930e5c1cd8399068a454a0a1c5310a56132208bc02f016e2d4407ec23f086d02fe0da83be816f151c3f3409987360e64017800f16e645f4442917910c60f0c87e85cb22f6132c13a918115e231c437f913103f625ba04bc02f087101ee017843680f3139449c89dd0cb20f7a032c4e108020eec1de800716b100de099838504fa1224216402f80f202fc07e803700f600bc03280b7096e0ea420089d7098d01ee03c80fd00f613241d4806580ca12bc1be406581fa02fc05b806480f701e407e807b0e5e063c07e407b80f213f407e893909761d7a03cc0fd006e0e6c1cc807b128a45f404b8275042645ec8c086ff09961cf41d4871100f227c44b784b9149217c48bc8191022e18643539076812f133403dc037073601ec1cc8f95017e03f42b287fd0a9a46040a1917d0292019426484bb076a45ec57886ff142a23c404c80971366256c90e8aac82930e6c01b8399028645f48c080fd04ea0e3c261917b15e201e437f84b913e229244b785f1154245e20a1c0fd01e31754274800f0be902fe0a180fd031a050c26680fd02862d440a480bf01e2162c01b83990736460403d87fd22fa))) (q (ReplayFast.packedGroup 6 0x5142e391ef0466107c848801d06a6291c11640d988860d22064c0030c4215da056c4170d95025e8e88f50811f067c10a82de809715f4025407b8b0a1f9203cc4750b7d019e0018b6480cb16e408f406389fa1192026c3e9000632ea019c18b020900c60018664805f10240d0400387360e5c00183990062454c03285c5005e179c892804d236a1f1445e80330c9a0e5c018800307360e648a985e3072e00c4001839b22ca1c6c8b34033872e000c1cd80310732454c2ef813d22bd00be01783970736000c0188399003a454a017c39b072e000c1cc803122a600bc8928063120100be019839b072e000c1cc803122a600bc1a2893f0ab609d48b286b505960b4c8b091670b4a1a7412e829d033e1c6c1a08a030c6a295a019c39b072e000c1cc803122a600cc89280290bce0d1449f855b04ea459435a82cb05a6459c2d2869d053a1c6c0f2899080670e6c1cb8003006200cc87b839b072e000c1cc803100e6454a019c06300ca0e5c001803107360e648a98033199e103c8af406380ca0e5c0018031073601348da87c711420e648a984ed0a16459c5f29164809b0e6c1cb8003073200c48a9804d0a1614348b282c320bd013615e839b072e000c1cc803122a601348b282c320be48cc26484cd253e1adc623404d857a0e6c1cb8003073200c48a985e30d821324266929f0b12311a019c39b072e000c1cc803122a601943079125199e29848af40318736018c1cc800322f600cc1cd80630732000c018918080670e6c0318399000600cc274917d200e0a8415290fd05360a7400a85d9039900c601984e509d21c441cd80630732000c8be86ff200e133c018802f0cee225444b87830f7e03840a5804d21fa0a242d1404d8736018c1cc8003006613a48be9007005e06cc630823300ce3bf2019c4cb009a00cc1a08c8e80670134031800307360e64264917b230201ec03c829f05ea0d94019808f050e16f44e0833f22fa401c3d386ff120e288406c893080f7018c001839b073213248bd803100ca00bc4cd89b308c218d431785d112e626b425e83ba80f3018c001839b073213248bd84cb0b0a0c741138551011e16cc61f404d809a1324031839900060e6c8c0803122fe0a6c35a871b13950136031800307360e64264917b099616148c0803100ca0a8414d829d0676284c02685b10aa226844d980e301f6154c37f811311f5013626584c905420a7419d829b009a018c001839b073200bc43190fd035645ec0188a130626089c2d88079059a16f2026c06300060e6c1cc84c90996161413a9181006245fc03289630ff21c6c4b84031805e00c40078b728063000c1cd806307321444898918122f609d48be86ff00f625bc018800f012d00c6018804d0a0e143c13a84e50b86003c1d54031809a09d4031800307360e648bd918122fa1bfc03d896f0a2244c42838065005e001c01891b50f82207c04b84cf0dea19dc8038413054a168c87e409780c6000c017839b0732218c1e190fd0ba207ec8bc407b8e222bc43f3403180c6000c1cd8399009a45ec8c0917d0dfe220c2878065005e0af417d829b0e2626cc018890701ca02b44ad4031800e26ac01883bc809b013426684c909c2041c4e280030736018c1cc8b5109921384266804d020e01ec04a85e52262172c8bc84e50342153485d84cf200e45f415e82d5059e025c15082a5053a0b1c87e409780ca46d43e4878300060e6c1cc8967240e43f463d8efc812b1ae46ae86c080f700bc442404d89920134267806307360e64001802f200e2d448be80650ba210442ee83bf0b46004c87e8efd054a01ec0fa8cd70f6e1eec8dc884d03ae19d489886c305dd01ee152800307360e6430b86c30cea45ec44b87bf18c10136209806300060e6c1cc9179099e16e4017900716a245f403285a321fa0a9403d804d03ea335c3db91b919c20bbc898404d80c6000c1cd8399005e168c87e80650bda1304028810d01be1df48dc8ce12262003c00d804c80c7000c017827500c501ee36f86ab064901a6013850d07c200fc1ff858b126e132201bc5e30d7228a42664003805e000c681802f087200dc0348097000600bc301809509c627ec1174069812e00bc00184390c0608c427189fa806f01940798003005e00dc57d8097136601ec241848901fa26944cd855d0e6a133468a854704fa24ec0cc80c90a2a14cc29a81950afe1c9c4cb89af11f601a44db40fd80ca0e5c285850d09860f5c1ec8ae70e4e26a40be893b136e15bc3718915024a42e2079c07b064603cc04a808e81e7000c237802f006e0e5c03291730872131429f9171014e04ea04bc02f086e025c0018483158209f2073c4bf0a96132a034c69701ce129427d4003805e10e42a38437072e0e6400180690132455c079822f0676023a079c02f15f60e5c1cc84370872151c0018099215a457429f846f00ca08cc07e85cf0bae029c8aa8999199e448c0dd8f87109e41740aa80f281fb0e5c1cc802f086e10e42a380030132455c8ae80690a9614fc2378065198203f426180a70276456c39891550caa26b411389e081fb000c2e6802f0872151c05c84c9005e0e5c1cc84370872151c04c915d0a7e11bc03286ad014e03ce09d915a813317542748b51047e0eea034c4b30646112a001c02f087210dc00184b304fa0c8c1168c5b0132174420a81488007) (q (ReplayFast.packedGroup 6 0x21341ba88ad206a0a841cf40dd8006433408990bb0bc22cec4c282bd01b9026e02484c9099e044c85d8b51215e026c16b903509ea2a641f78c0f218d026e00d804916a242bc26484cf022642ec59d829b053e431c15082b107de15641d281f5101a07ac8e287d71a8e09847ac4035a122433485080490992133c01a90cb01360524863409ba12243348508035219601242648117215e138400784191faa0a9404d81f5044630d415e851a8137433408990bb243a40d410182c309ea013e027809b0305045e85090cd006a0e74024810d899a0494264410782862c82082c019009e314c590403580921324267811321762d448578035015b431c0fd83ef0f4500d600180ad022642ec01a80dda06a13d408f4035800602b402484c9099a158c00c921d219e19642a881c50b163d640828035016902b602484c909c613342b182bd05860a6c14f90350d061c541b086b713820684110841b026d012608990bb09da02b40d280dd020e143c2f284ff206a045c863800d041e006c4748049215e04343c888c2822f02b430580dc820f045c8658107028a431a083c0dd036a42bc00a85d9022e02b42f08211100e056c62a87630c260a34056810705a629720dac1172196433406e81a5015a13b408990bb0c1617e4863411782a2037606e85110159037606e90c7022e432c0a2c00309da06940a290cc822f045c07890ae822f02b4276909101ba431c00d811321760fbc08382d711862a640da8817099e132c2c285130a5e432443a88191d8207d45c540dda12202b459c90af01ba045a0dac4ed07d2050c54c8513099e0a5a0d2c2bd020d066e2678628831f03040c5c20f00361bc44fa81ea82f307b44fa86e0820f02b4083813d967242ba083c003015a13b408390cb027a431c00d893f219a1b1423890ce827b2cec0564107815a037400d8a79127e044c85d90c707de041c26783a5102639944a14107899638ec2c285670aa1037660780ad815a03748638113217642842768107219a143c27f8507206a04f4848800d02f242bc2ec85f504061bd406a809b1eb105e608990bb001a00ec86583ef1186205c8ef8b991fa904f627690a101ba431c0568113217607ec8df81df215e1f04901800f05d6432c09accd71fa9041e08990bb020e4244006803b219617e43a590af1132176440f85f50d02133c45b4107822642ec8df81df215e1f1c450874b001e0bac86540ad81ba431c08990bb214213b415e829b05f60a7c08390af027a176400a82af0bea1394270818b219a143c2838203015a05e409a418b8006037486390a1057a04f45d190cb022642ec276829b020e42bc2ec8015031e17d209ec113217613b485080dd218e0af414d8107215e42440fd80f121963f5466b87b7237232745e48f58820f0a8446188172406477c5ff90911746432c4b48fd481bb428408390af01ba13b453585dd0006066a06ecd7b00060af414d82a105f6174409e90cb219a0b0c81a80dd002a17d426790c90c5a07a486740dd85360aec08e82ff0832003c06e41078316041a0cdc11f2199062e08990bb09da433c41d800d23a23d6209dc0031125041e8509091020e177400190cd09da047c001813d219a044c85d84ed057a0a6c3b190cf1cca1c6c4ef84ab035a0fa443b81f503a628b4326410782764334850813d2196424408380031faa39942134107a122432c15e818b0996133c14d82a1020d06361f881b283170a6c14f82fb0d620d8c35d4183802e3d6209dd091214204f486584ed0276000c08990bb07263d646c08ec12192113411d861d03fa1a640ff88a10cd21a8a09dc13d21960af414d82a10276132c2678106827714fc001813a827b04f485784e9154104ee15e813a827b2c542ee813d21220adc193413d80064334276811f0006044c85d90cd09da04f42678a9907da0fac3338db91b7a0af414f8309219e39944a183b908e206b40ff92450aaa09fc1e788b108fa215209ec003027a0af408f413d8006132c29f813b853e0c241dc90ce822704ec1a2813b0bce04f48578113218e13b4285817d2196000c86685e70052253415e8144827704f48578113218e428409d81830b96178c8668fd50316432c0c69091032b000c00a84c90d02063e26782a11cc622420c6cbeb12f5062e09e90af0226428409d8b508307044c09e90af214236dc09dd0c709fa1414286850b206a060c2e583dd07aa0f5c0c590cb0276424400a85a3009612ec2e0418b8006433481a82c309d219b43bb83bb03423b0425d8e75170e3d620c1c50d206a431c0be90cb02762204848417d8a16141427e85d509d219b437581a082d7000c3f441558992133400e83e6827b01cc09e4151801a00ea0a5c06307c505264bd8fd4827b044c09e41459cca1f4a09ed0c72122432430e874d197e3b0209dc4ed0a162b1486641398a1a009c47e803e8227044c09490ae826f197430c411382262e6c8484125967e311a089c1130bbe2c54865411f8f26433a08bd0cb02273f5426c82a5020f18a486440fd80061d6a07dcd811d71037e69480fb2122037c84786671a9a0fbc84a88cd140103ee84a86671a9a34a406f88d5211d03961f784d681bf03947a88cbf01bd03ce02e847b0b59039684a8d290b96366484880230e463ae400180590886172c70b814481bf000c75c8d29212a11343338d4d0b96) (ReplayFast.packedGroup 6 0x89e00187548447000c618422180061d4a10fc0030e910866001874282ef000c0bb412b800604aa109c0030d310836001862c83fb000c0fe41db8006076a102c003190107be001847083db000c1dc41e5800616820f0c0030ef1075e0018598839f000c2cb41cd800616520e1c0030b2507060018576836b000c2ba4189800615b20a4c00309dd051600184aa800b000c00240538006014a09dc00304f1037628780dc8203110c310834881eb110c3108189099e0f1c5b186fd054235f2031c0f5028a422c0318149213e04048538003214642a401a90ab0c4e15dc426813a8203175408041498006428c85480352156189c2bb884d0152429c09dcfd1054a22d48524101806a42ac313817d07d2277c2768b5081eb000c01a814921c6189c84c8063036a437c08090d503f603d2080c0350c4e000c7ed82a508322a84267859302761efc3618101036106d62748aa102d105260a4806314d606d4001803523ca12ac2c991b90f7e003c0dd81df037f000c00784ef23a206f64908f5a83770af4161829b05f606ec15d8389023a0bfc00c91d10eba1f420ddd03720762ecc7df41b595f2018a0d2c1f5237905f627487f316a20eec2c28276808b344c022830516dd052603181450006424c84d80350c4e05a484b86c50aee21341728bdd0ce20a84267829b09920af40a4416989d22d444a2866d0f290516535806281eb164c3df8cd71fb502a60be8b5080c7018c85b909d006a423405480f5215904f602487bf0d9d03d600190b72172189c25591c5216603d429f8b8d099903d6001862709de47bc2bb88bf095621dc313871b08ea2834325862f085102a60018035217202a485881fb03921d5c5f78139206502a6001813920660b0c07a90b880c700d403190e3213202a4861909921b6000c221862709de47bc0358f610233047c6c08ec8815300d48718627215202a410e90d48153438c01a862721b6000c221857509de278c8ef91ef099e2dec265805d0a7e04f47b0406380c6046484582bd215600d485289e3099e02a208cc063023102a600180a90991046684590a521560a7c1848003006a278c26786d90995018e0318035023205148f28169057a479408f8b4f0092002c0fd8ec2832b36047ad4145806a479401a8119028a05a600184ef23de15d48ef84ab2372471415e8035023e056c8da825302d2060c4f184cf0327132c2d884c883073b1481c8d8109ea21447ae41698006047c27791ef0aea477c3ae8ec50886278c5bd84cf05f2132c264853f01fe05a20add0bf02b6044a0b4c42908de29ba0a2c00309de47bc01a811f0cf611bc0a289e317f228120a2ccbf1d8904f663c81448233426c08c9093027a423c1f788d0827b0af4313801d0b9a04d600180df0326052484b41198006426c31384ef23de15d48ef80a3057a000c07aca61015313b43c94063815200d403180f523ca000c27791ef0b261efc14d82a1023e2ffc76190bd21a23604221806b1eb503d68f280030b261efc14d82a1023e2ffc076ccbf1d8502a601a91e500c605a4001803509de47bc2ba91df0b261efc25591c505360a840d98233015203b402e8b7b217e40e427a885081db000c08f84ab237204f409a40a9800600d408f84ef23de15d48ef80a900ba2dec3ae8ec48153000c2c987bf05360a840d881f5006a047c277811305f60a6c58a80ed07d200644448b210576142408c827b01ea02a40284169806a479400184ef0b261efc01a829b054206cc1198921006a047c09c8135000612ac8dc813d95262a3209acf3d1b023a8a031c003006a426c313857509de477c8f780630147423c84a844300d6425409e8eb900b22dea031c003006a426c84a81350c4e13bc8f7857523be07243ab8139053e0bec81780a304e62a3412980631ea2056e02e8b7a80c7110c01180bb08de19640318a0520ee1cf40de414b80060d0a0a4c4ed0fa50516011887c827b36047a8413789da0fa44ef4135858604e4817412596fa08aa08fc4450b922fe40ff41139eae360475f41098dfa38e2083c02302960f92082c62500062ea4255410383f60122062c445067102be0818c95021102b6602881c8137270414e408383621edc90191c51066160a027c47f04ae181a024c003037d011e001844d015d00d601a8049001a011c187811705aa013c2ec86810566069c0cf404f809200d4006803b0219011e02390c7006a003401d90cb0092433402785d90329013e86681132176013c81a84f5008e431c02484c9099e0b84857404f973e00d2023c035001a00ec02484c9099a158c08990bb0c16174c10f90a1010640d42e1809b167e2cf4275804f008e10740b490cc8137087c442841913621ffc06284bb00a1013e16184f509d610740274083843e020c006803b0992006404d88850832070c3ff8bb70189026e0838104806b00d484880490992133404d90a1015a432c08b82bd023e431c0fd81df0f82480c09a411f806a047c6bd90ae823f00d40248117057a424405690cb01ba1324266809b2142158c1ce8fd50b862cfc5908b3d054a011c20e8c3503ea18645f98050822f13344e7829e815b00d402484c9099a026c85084cf2122044c85d8b51215e29d405640dd93a2133204dc2d908d60a7a01ac035212204f4866809b2196012426484cf022642ec06e90c707de0e944068811238a))))) (q (q (q (ReplayFast.packedGroup 6 0x1ec84f811f192e3afa00ec06b00d2007c02685cb006a179c8f2801d0096427200ec5e7003a0bc2035c06901da007c01a809700d605a40fd808321c63f6c86f862705fa335a041c08300061efc3ab800f0376077a041d0c51fba020c870409783a2007c02685cb00d6012e00e806d1576101400784e10b86012c0ac811d1de501ae01a91e501da01a40fd806b217204f4001406b81da01a40fd803523ca06b2034c069211e426c01a862701da01342e5806b211a06244a18831248a003c422809680d7189c143894308ee49144098f5100d603ea034c0352136189c84c80ed003e01342f3908b05c606fc8468169212e1b1413f81ef057a0b0c276829b05f640bc26486590576009c13d84e100d106fe02685e72116426c01a862701da06d40c491df106206fc0e98f50837f11ec13c909481db007c07690b1006a435c31381be837b007491640ed803e424c86b804d006a03b42f190bd08ea435c31385bf1d8605246c081bc81db189c07690a30bce0bbc85e40ed83a217a408f80ec861f24645e48f5285e3047c6378eba811f189404742ef88ea18942df8c971d85074e3918eb9088a2ddc8fc41198bca178c84f41139e4e38ac7af4083854a07ec4bd8bed010501ee1f7814909e2491426784c909da2a3a035c4450c55007e02685df0bba178401a91e5003e01ac854909f215611d4001826103b61efc922825314b640c4089909d00f63f4485383db0f85044e2df875d1d7501ae00f804d006a17742ef811300d600d48f2814923de491423a8a9509da133429f8429087a2212035d0c3001e47447ab825700d5044e01a91e50bba044c85b8149023224847b04113806a044c0e990b904c249148f782f12165074e23a91e50c82017402c81c1029206240d688a1248a22f417781f508e61bb438d83e903a6192c35081878ca60da2089d1e50bbe177486190c5215a047c0c48113117a11ec05dc2570dd9007e02685df0bba178401a908b21364264847847504c2076c922825304ae296c54a8f51205e13b400f86590992133405d8187188d0b1648c800f23a23d82088c0591d7901ee2e584e902fa25145a884110bfe044403d408f88ea023a0c9c4c90326132a10ac15b06020c6434e838b054d01ae8628f5708f6076a026c04d167201aa0fec6db17020c0414d4195924209820c9c4ed0a7e24ba0c1c029245901ae0358511009904b616c82c5053e056c18c86d1033e1a7410a82a6811f128c03acb710c1101ae035804d006a01d485b90d5011e430c86d84430e522dfc7b0880d0e4220cc0fa864e811f013401a8b43033a3d8203ac04d006a479403a8149248a04b404790ac825b0c3c0264075806a01ac0268075030600d48f289850326133c09689e309e242fa0c1c04d005225341a282bd01fe13b409a8231006a43740798f62826b2ca41d6872080eb479484a844321260524409924500ea18ac84740758036253415e80750b9904b686b8627206e42f427a8943023e49147618851032901d609a909280d701d4026803500d642dc85690b90c4e05148e2808f94b62614819406b80ea07f40268035011e430c871862721b6110c8b78f6100d647bc500408f806a47944c28193099e023c4a189e3023e49140c1408f93c642fa03ac04d03fa023c85b90db006a438c01480751c3e225429390df025a3f6a03ac55b05a60b2c1a280ff130a00a402e805900123d8403a8ec8811f0134047830fa17200a41a2830f1299023e02681fd0a4e156c1a282bd09da08c487090dd18823f7203ac2650e422ca40478075062608a2106c867028907f658a908d006a426c84a844305ca426410681fd23be22fc1d38bf914190c3e2768095857a08c2031c1a1080e041a026c30f006a013485586272116018c6bd90a30622429c04a909f028a05240e081c30312471442687bf107e429437f8fd1054a335c33985f30bde11cc31b84250dd10256031830f1af60252188caf9061f013484e90a5006a0b6c02e80591ea6360475d42fd8f7e070a179d1c502890256054850b026213242708095188d0136179804d00c60bf4179804d006a47940e481be860f095c0334305857a012204ac589012906fe0df803485fb424c0aa908f006a42543108205106211d413c81731ea23ae400b920c85e7018c6bd804c85df0bbc7b1415b92820a7a026c04d00c642cc85c815b215a00d43138189029220c492282f188ea2a540b984ed1d7a13346c0853f08a23d520add0b90a16045c32c82bd137607147aa40a388ea0a1a026c063014601340ad42ef9b023b2a0adc03523ca0bbc0a489e3023e491440991ef099e056c5c684c885df42fc0a4811f248a47bc7628d811eba017423b885116e210c2026c50b006a47940264101a3be06d2051c03523ca42540808035036a06248ef88310145040601a81010a16017432c89bb1ea10b6e002837a858f04bc16d8940852f052c3e441558a160552026c4c90cb2133c02689e68523142c1048130839305148b481b48007000c0e4428d80060ff2144c00311210a1e001872c8507000c574427f80061f3a13cc00312a107ce00181f2846f000c11b419d8006067213bc0030fa509b6001874484cf000c4144261800623da12ec00309350966001879e838b000c0e241dd80060772128c0030f5500060018000847f000c1a6423180061e4a115c0031c09) (ReplayFast.packedGroup 6 0x188c10f81c281333b8c89c81bb2275010e0b685430ed500de01b805f03fa067402182e9133a3cf201bc19d03fa010c2f181390c4a036402185e30c4a0dd42108099006d010e1ba8421008601b40a88114808706740f0804306ea07f47a68f2506fa3d042ec80150bea00ec34084cf1e9604a415082891e8d0df60e88f4f1e920e047a5826110262e720fec0e306ea010c0e8815507020674210837502aa0df402f81e1070a176400a81fd0bea1a0426782a1133a39847ad82891ec10e1602f84210292204c4ce8f271eba0e14730438197460adc2eb829d06ba0b7c1c0827323ed0e165ce8f5486fb06740f08030822b143401384c916422cf4298811507c10dee08083a482ab178c0aa4375833a078421081c30dce0dca1b7cbd705750db632c836c86d308ac83d41e1884207821b0c2c302d50ca602c8e7a8133026405441e18c4e231a06ccf4901b23d02079c25703b5010e1b485e703c249341b485e700520ca409c836103c202a4210834500860dd40798a4f129a0af4276899d18de00742b4836e81e7419484080f31e990dbe210846706de08c47e7906706f63ada1bac36106d200a42f38a4f008607840548329068a253415e84ed08422674637801d0ad2119c1b183751f6a3e4479c8e8b06f719542218b0086eb1084233837504623edc7468655088e2c021bac2311e750dce4ce801c86df08c4841433785a60b2c13b41e186d2179c014894d05a60b2c0f082778e4a059c0cf41e1884239ac1b480290bce253415e834509da04e419483610086267400e836f03c20cdc13b8095211109de13b8231210d0786021805f06d200a42f3894d057a0d14276832906c60dcc7de8f7303c207721b9c27704623eea1b7c0290bce253415e834509da04e4194836f06c6420413b907e86df3ed413b8fb286db132453f83de86d3267451f842106d10c8618e929f172a092a01bc50b0d3e001441a850b0c1210bc237843d13ce218c19083ff006d07f62e985df080600542d1836d0b5e1c2c0fe861086c32e6c1b0436d802a13721b4c05d10f10d963b281d686c700a41a2894d09da0af411343618bd6010a0f9c02903e508262ee8208825b1784096417d8baa05f2087c013021d02e62e580b886b713a43364357854a2a7a199c383139108f62d3823c84831154120426384c61a7217cc4e112710a462f3855a849f1af426640df8bae037a0cac05905f105ee3138a0882c307b48a640ed82c22404031c4fd00c502662e885df0b5e0d5a022c05f0131010e2108043008a3df48a2899d012a03b2022c5e70052253415e83450652261421084ed133a03b41ad8045044e08c47d74045846241ea021c5df14d601140218f6521e64394876844306ca0cf2021c4210bbe010c148833280870114210804301da017c0bd8f85225e087c1bd914a82f7017c2a1817b012a1dd47bf40958a86244c10f88348087025426484cd06c214fc021863f1f09010e267817b0086017456340438c4e010a0bdc63f1eed0256276817b1f0a02547c1417b80ba065489782db2295025604a929e808b1084194804508420d8c076805f02f6093c7c982db1f6d093e2ef8029129a0af41a284ed0652093c11882db1f69093e1188f9082f7177c014894d057a0d1427684210a06089c0bd8aff08de093c68484cb099e1fb483390830886217c8f0833c86cb47bc130417b868a13b42ef8029129a0af4113805f0652108428183e902f6419c16d908282f7017c2a1836502f608c48404365846241921b1c5df00522534169885686c3177c26484cd07be14c42a685490f090d7e7ba822720a10d6e83e82271f6108f62b3823d0995011601485e7008905862a4816086af29dc55184e90a0a1bac24b409982960982022caed1546141412789f7092e12cc04c8044830b032c02841419b023a4a03fc1851806050403f8c2086a710241f0434d9b023c221a5d17f0e463c3a0b8c305097a05c2031c5df0a0a018a1a4c059067101e631280788673001441a844523f22fe419c434780ae3bc21a1c05d00aa3bc21a0c1291e5d06c617e81b0846f08dc909433f88ea1fc219ec47b0c4a4a5a19bcf471e9a09dc7a543358c4a047a14bc29717dd0cce285813111e613242dc884b186d0cbe18483258a7e08fa191c4ed057a221a089c4ed02250c7e65f8ef8860f07ec1834311a3de250a187c2bd02ed0c162ee8d6485e3033c55f42ef80be016c6f142e386ce4262162c40d05b909fe1f484d684f7015c02d8e7a84f3177c6cc423988fe2f2a0f7ca75040d077e23f827883b3015c02d8e8483a70d3c11640978612025a0dfc61d008d06ee30e874c82ef016c0b5416980b60ce20acc29703b104f626c8176823b015c02641198476274a089c2c3044d03ee02d804c81470164304409783f60c1414f407b84ae08e2035c30903d901a608c90c30bce42a2026c14b17e9012e02c8ec8803b007401a804d23ca178c2f280ed009605240e4909f00f60c3c84e404b803a00d402691e50bc603b484780a3211a052448c8bc91ea1007601a91e501da01a400e81490096430c03d82c5216d012e00e806b01da01a401a81b503120514901881f106247140258097003e05a403480ed009a00d42e5800f0bea133c07d884523a2044a07dcfd321820a941444097a1724274856847514b6076c819825301070e7c46585f68097)) (q (ReplayFast.packedGroup 6 0x18941a48f18813301dc0298077000e1c8c0178321003a026487490f301f63b3204cc0070e4601dc04c800700ee04cc391805f0232150c0f38149031206d408f86090eea110421f881324a63b947488cfb19fe11e41f98117141a0d5c402830b0e1d046602f800700ee04cc391850509fa008c8a28ff71dda388c8a781190b960f5c5c380cb034208f42738e3a8233111442e914b10e6046203bc007004600242458437087626742a58b8700ee0662029c05303a2001c01180090642048c26684c90cb2311c01cc3e10d6e00e2091c05303a20c8400e84ed024643ec87b90430dce0b0c4528be4824713b402981d106420074091905f20ce0c342a1871b0462231412c41238586019c02f86e7052e000c0fd916c80a7001c09a848b08760a3c029853f02620c24897812304b104d6003872302be0d1409a415f800e1c8c0178135a24a0c8476f874f01ff094400e402f800e008c2f382910e4204d401782d3042e03fc0a3c549062a057c0a341f3858608c2055c40f0cf629842ef80070046253410d877f0f4e02aa0f0c2a5051906f602b8296834b070c3ab82c317de06941064199800e06f4011848b1a061ecc205854b106e11b40c1c0cb170d012e02f804a82ab047c77541398c4a39ba083c87b020d04ce3128623228104c630e8e70825309e400341238e3644ba08bc71b174d041e00381071b3100be0038023005d041e003802309161ecc20584370a962e1c25d827d09fa138c1f08537017103b6003802301d900be480850509fa001c0178106822747e43cc883481f711140f340ab8156014206ccf3b04ce3a3206bcfcf04ce3ada061c2511d6902a602b803080e71e2c746407187c2152c162400780e6001a036cf110c3e3c2a01bccbf1d5900a60608276800f001c01f8007025200dc01480711f52001c0aa8fa71ed63e847bd81fb0c46070c3ab8bef00da3d12038c029006e01c40aa8fa680e300a401b80070bce02a47d28fa10d8a179c01b80291ed63cc47d182a503e6187414482bd17da0832014c007007e01c401b802902aa443a014c02900e2001c01b9111022a01b48234071800e00fc0148007006e05540388129234a465c0fd803280e3001c0948037000e00a40aa806d00e241bc186830680e3030c4ce81d1003a01c41848113064a1332061c5d5015213a45a8835b09fa030a014c007005200fe09983d301ae1332014c037005226748a080d9003900a60c18007807e00a400380fb03c23dca07dc007007e00a407d828f03c215841848fbd1f2214fc08b85df162a3ed412e8fb8822f07847de8623043a3eba07dc007005200fc0f080531f05001e01f8029000e025c7ba4007807e025c01f8029000e02c643d8f62800f00a47c980b1051e001c18c8f4f01f63ec42ef8123162a2bd4018820700ae3a3207dc2c303a21a5411384d0816300fc01480b1012f0a3c04b85608163014c7c24029807e21ec01f80fb005202c40aa8007209d02c614781e10ac20c241929098805300fc01480b104ae07140ed82bd08de0a7c04b843a816300fc43d80fb0052426c058800720a100a601f80fb0052439487982611026045c845854f15f629a4265411781f600a406c90f2805300fc07d85e700520d144a6898510f613b415e81170462179c4c28029127e413c1b19098822f0d7c84d40fb807e03ec2ef8139026221ec147856100a62c54184853f022e066411b823f2112420412e9084846f438c86d81fd84ba437a0ccc19903da419c841908718823f3a0ccc23f0586045486e861d046d045e11581ed022d04c62ef850b026213242a3819913ce30dc0fe40fb807e014c07d828f133a07842b0800706120c6429f822b0556016c11f83688557267486a825719c2333c3e08233240608b45ff826905420e24543422ba15208fc82c40fb80a600fc1478561000e0c2429f81ed0ac214fc14783190612267408b822b20fa03ec81f422b933a045c34a823f0586435c4b38227a39e0a84119829b045a0b7c1c48268822f416c11f90aa804f41dc1558726800f00fc4ce8027000e002204bc3090a7e07b2029c0290bce2534165828f04c60d4201fc03700a61434174803f068a14fc04b8f6b221e43a488881ed118a071204bc053007e14fc28683450a060ba401b81171f4e3dec7d48fa103da188c04b4117933a014c68a9233057a143426484cf068a009c01b81170cb20f841f483a5101a204c8dc82612426450208bd125038a459a029c99d00a504061508a1280cf08c48b34053806e00740298f6b208e019c8748101221e142c18781168203411c03390e901630b0c0bb40678bce0d8a029c01d006e019c11380531f123e9c2f1850b1f520db4311810080a7007402d835300a6178c2ef913f0456465a029c01d078a014c839888d20a6045c1b682bd0161014e10f881506da142c89f825701f6014c541919686a705548b24227806e089c7c48fa90c46146465f82ee844f019c01b80d900b641d41b0914080cf00dc1e285e7005224fc1a280671f4e0d8c4464067868a00a42f3894d057a13b401b806704623ea2033c3450052179c4a682bd09da00dc113823120e900ce12b862300cd001e2b0854b000e14340198c5304fa120c1a94221a156016c110914a85bb187486e41fd880e09f20f0c5e30a1604c426284c90a9610dc1ef8c3705b9045616181c481b3) (q (ReplayFast.packedGroup 6 0x1584031828f10f614fc18480a903da02920dec39f05ae0a7c94f82fb1a220aa407882ba8377004c17541b98e3614fc184825880ef442c76b909500ee158208cc119003906de0ed910e835f150c19f40b788ae249201fc03f016d055e27a8520816f055c05b411b88be19fa03ac62508ea108403a811a834b017403a865e8333017419440b7878a175405b40b98a9e20dc6e68b97093102de274894516a202dc2e6854b0a2614b405c41979db2015c84b41578baa13a44a28b51016e09042a585010341051e1c482cd01d900860b7814700420994116817f181a055c1458197033d057e13d87ad1d71055623a8a0123de28120a5d0eb14ea43ba03fd1d9063a01fc01e414782de099416b822d0bee068c14d40ad89ea0b0c05681e2827b13d40f941358dd20772099c17f1c0200f2094c46f08fe10dc21d8f751ee210f429f81291edd04c648c874e825f0ddc1c18269181904a612e82e70255048e23a8d70823b016c3fa411b8fea128c23a8f6a8233015c769411788ea1fb2088c3ef0145043e0028d40820f17844c240fd8286138c08d85010daa14f2077c3a7079e10f48e640ed93820a6a06fce250b99036e88f87d92099035692d9235103620bc4224099853602640ad40bb8bba0b1c1b8812f0da21b3427940ab88fe02ea054cfe72136099c76e40a59fca42641338eda80472ed4011409d80ae073204cc2a10d8619ca03bc53f04cd019e01e817f050200e60c0826880472674011803921fa44240338f6b03be442a033d0fd006a44245e490f707de360403b8ed28073008c01c908f00ce3da48838085220a0ba48228205038a1e8415e829f013a1582033cd8100ce3b42042c097220d019e054908e80c7116c009810f01de34ea01fc4e90baa09040734039804600fc91680388097015c0a6828f0ac2073c184853f1cbd00e601f80670072424c88b8f6d08fe095c025904905d2076c88a4039807243ec7ba8071213500e60318c6f01320ba40428f5100724262031cc6f01c6018c1f780a51ea23ae423f87ad14b1029613d802e80cf00fc033909318de02a476a40a393be2fb41bd4067807e019c87d909b07de31bc01780571db9026604c902e80cf00fc0338c6f010a423417290951d7211341364067807e019c6378085205e037c06e91c2810b269c0424099a0863a94045c3ef00ed019e01f8c6f00ce423484a83ef1d72195443a828509ea08cc84c822d045e00dc1c3406780ce0fbc042cecf04a2250a033c0e3131e019a03bc057005d019e147856106120c4c18c853f016600dc7f289091db500fe03385af002e00fc84991171eda444c23f825703ba076c379911500820ba4824403f803200fc7ba909b20a244740b6805b047100fe01f8f3f03be412a01fc07708fe095c0ef803f212901de7b88f6f0dfe0a3c2b08205061214fc0dc4067802e019c8498f6d003211fc12b803f209101c61f7805b005d019e00c89a700c742348218f67009711fc12b803f851e1584184853f109d00e623f80f2806f0b3c08c4023a1d221ec0118017211643cc01b920d1d9a09440ee90ec806f422c873898b21ca00bc02b8c6f1d9900be0eb87e323be2362011c02f1eca43ac87980230b5e43b487786550dfe09b40e08189087a22fc41f88e30c71008e873847f004643aa017d08b21ce3d9423f805b245a439c4c587b080470a1c872400980ba0292003c0070012143401c400780121434003802309161ecc0388d028013001c0118905000e008c004920d007e06dc20284e509c2170c23280d505f20f82004c007001204a401b83c5173602ac190801d005e459488790190696467402b814d195e073a017c00902522e6c003872301560c8400e867b08de00dc735802f00960d2416d8f1c805f0c7c8bb8543014500260038023001201dc01c8063006e1c8c006802f133a021400e80670116443c8d09019027a3c3a045c0070e46012c51f4085a1e204cc89f8155225900a615b829d17460d740144063820e00dc00383c50e46054401c802f133a00740318067010a0d2c887811d232d0216025862502960d243de87c91e2e2f6476d4067a1f23be48b2820122d5018e00e912d227e43c47fa8eeb22a211140bd882d0eca47548a4405380be044201bc007006e00348f54037800e01dc01c84ed00a6018c04c801d00ce03b40458e6b0e4600dc8888085208d00de06d81c30ed2021401b90711f8e015c71440858292103c2ef81a50f16021206dd075233e3c4480d82c300ae08ec57081e501b60862045c0771cd6001c391867b08de017c045805f05b60ce478f40ed80ce01dc01c8053000e018c04c801d01da39ac003872301563b8c8748fed2276015c0a681c30ed2326a076c077003a39ac02f85df000e008c391867b015611bc07685ad21d903b602f808b1dda3fdc8a591d50ed2134a04cc5df063a284c076814706dd019e03b803900a613b400387230cf602ac190846f003a026473580fd20be0b0c03340fd80be022c8b98efb0dce20d40b940999dbe449489480590bf500e60038023001213342648563133a196401c855080a701dc04c899d003a13b402980fd02721d9c88881f3208d03f6003872309da01dc07e811703e600dc83781bb20e10466158829a822f466483a8f1103f606f207ec05f01fa001c391811720fa3adc0fd81af2105045e02f829703f6) (ReplayFast.packedGroup 6 0x8c288899d007e01cc68a80c3003a2324001808305ae0aa406b829e810723247a28f4f08ea24aa001c0071e863e547cf80830f7e000a061c16f0185035e131817081873d3404b8f4e80e701cc00e803f119200c464b82ee80e700fc59c80c315ea05249228561051e01cc29f8309181e035c7c881111f5d035e0f18c8301ad01ce01f8af50312494c59c8561051e14fc18480731f7a3ed44388fb880e70a3c18485610a7e00fc57a8149248a078c2378437087a035c2f085cd03da3e4c7b1820700e5035e27a81ed1f2626047d840c395ea001c7ce8f9f0ac206e4147406989921aac127403f933a00fc08e84ed05b20a7c46782a10bca01a40ad830104c60a9c0fa837f06a900fe034803f1a2a030c00e80d70ca213b41aa88172406020a06bc30d0855030e01f80691a2a053c2768651099a14fc26484cf08fe030c54e83ef051e0c2406b81ed027e41ea06bc13f20f9030e01f8d15029e13b432884cd0a7e0a3c18480d70c46001c0f69065207a018c061814881af001c81f906700c6035a0a7c03f00d20d5492281490c4605bc0af411d85b20a7c1e584cc807f14444ce8007007e05940a780691a2a007408e84ed0992133429f802702da08fc184829d0d0a055c23f8b570dca2d520abc63f234900fe43d814f00d2055c27684c9099a133c29f803f051e0c2411f847f153a0fbc09f90d4807f055c27684cd0a7e053c034828f061208fc871803f21b5055e034814f0ac20a3c29f8309047e20ec871403fa16e00fc0fe414f80d2053c0b98372829f01a40ab887b09ea20ec2b0828f0a7e0c2411f90dc827f1dfc09f8b3a815f1584197828e81070b5c154808304c60a7a034c19d000e01a40a7918120d2188c16b839f03860a7c3df899d015d053e0d780070ac20a3c0b786b1029e41aa034c007034a01a4288917e80d3069400381d10ac20a3c29f854f061208fc03490c3119e0b6410a41a5800e06948c086230386087c1b941af800e1584147816f0a7e0c240f6906c834b1584147899d0a7e0c2411f800703da43120d1c05d035d066618e801c82df26740b740af815e020a0b7c02505ae05ba0cbc2a1253105be0b7828f053602bc11681a303d5064e02b8f5482e7087c4108a5e82e30bf404140af85ae009413182ff015d057e7a785212105052e1298233243504fe1658262827301543cd4135902a167a096c61d126504a602d80551d79048e02c8e7e823311dc0d241138d9a1a242918272820f01543fa40f394ea436a06fc19d22cd02fe02a805b1d7d02e65bc84c8814b01641b5409f8d4a226c0a24095854247c2042c47502e501ee119813a80cf017c1a3404384e2132a011c075000e441c04f8f69012a439c033908f0046150c021807b208a0ba48824023800e01d487e8023010a4412033c09f00ce02560038075013e3da4883899d211e345404a8007051e09d42b0830901e614fc11f9044813f001c03a91070c463f8400b8c6f17923b4487a8021133a423c04f800700ea43f4011828f0ac24414184853f0149027e2a181128047001c87e8023051e15842f584df061214fc6ca825d013d025604a90fc8153001c05c40a5a43e497466640778ac2152c34380be80eb02942108077133a007402f807480ef029421080770152267408b801c8153108487d899d003a017c3738193099e2c44222813e814b041c08c80a52222048c7b590e90152411c3b783728153095c06e81b6814b04641e28107004617ac2b0828f0a9e14fc18480a5015204a42ee84df14ea06f4096825d01be3dbc3b790ec825b052c6a9876f1ee104a608c85610a9e14fc1478309014a02a40838199025902a60af909a814b0a3c18485610a7e153c06e80a903da1d7405240a98ac2153c14783090a7e1d740544119878a041c0118077025243dc09c9111032e073409a81711b0204620b8d10b063a4a7c5098bd705aa0a840b8910d0dfe0a347f14135a21604d48884171856a0e5490d81a302e1073682390e9027a443a0cbc07f0386360408c8224828f0de40a34129878a041c01185eb0ac20a3c2a7853f0d620c2409485dd09be29d45da8031039a06f402b8197016e039c2a0827d039f14cc35c4197832e097403741cda136015c09f41bda12a09746a6413f9b023b72096d02f2132422c84d84f5058633341378be482530a3c18485610a7e153c0948d81014904a614783090ac214fc0f6828f0612158429f854f1b0202a2083c077004204b409490f70272048c7b5805b020e007488782d9253d04b603b8021025243dc09c81231ed6041c887812d14b24422083c2872212041c82384f50a42442a094c56104ea0a3c2a7853f027e0c2435880f30252053e2f2812d05b2233c196814f04b6056a094c12902be06660f68f73047e413a0afcf75047e4142094d09903da426a079c5f70552098a03bcbc900ee03cc02e805f033204a47a840f381e63dac02d8055003a3b4c094c1bb01b503ce1e2806310f6057a06dc31d14262f5c4594077979201d45e483c501e606f401185d100ee3f7c7f18f291f821dbc26f887b05c501de1e281bd00462f240798d7b00ee44448748123221e02b48234077878a1584031828f007e21ec094853f01b60c24054825d00ed06f62888bc901e60734091910f0fb2411a079c0dd179206f40e7911121d2048c7b580f3221d073e06e81cd878a)))) (q (q (ReplayFast.packedGroup 6 0xbc7bb8f7f03523e1403981731ea6173453a8f810dfe054c0948e7c82e73dfc43d82db1ef501ce0d4819310f605ec7bd83e91ca601cc0b9929f14261dcc17a83050575064e2ee813903de17320bdc0071ef221ec7bd8443074620348e2824708e503160178f7701733df400381111ef100be00782eb1f0200bc0118f7f018a17447be8f2b025a3e140e0884d03861efc0a492450dfe001c7bc82a519ae014c33984cf0be602e2062c2eb1f023e142fa8f2b099e0312017c00f05d63e047c285d90bea133c7bf802f00a505e6060893f05b2233c1538605053e0a640bc826a822304b40884175825a00c20a7c46d029d05b609c800482d31acc01040fb8ac209f407d86d3059e093a0abc2750286314c02840af90f602bc862412d82d22bd40b68e6b015e05d40ab875d025905d60b68e6b051e1584184853f04ce466a0b6c6231cd605a405482dc82d70af42768392820f05ac191810682d339ac8cd8d810c3a188c003828f0ac221ec184853f21ba04b4484918c82cf08b41c3822e82b3451c11d8ee880cb2b7c6a880650fb500860108002811710f4045402d9fd604d47f7402b81a2033c016802b0342198c4474153840e3dda0a7c43919de10da09cc1391ea6015475d413980ae054a094c78b089a08ec439863c821b046402640fb89fe090a07cc0e709c6090a077cd811e5d039640992450a9e133426584ed099e03ba070c15919920a0a063c0c71e69035e0fd86cf0205031615280528187003401140bf85420272052cb710209027626780528117015c1b291d28023004406b406d9b023cc2023c0110492059c4ce82a3045a053c19980be805f0a84340400d933a00bc00680150bb21a0415085f5099e00ec0d78007008a030c02390c123224034781917d2312481c02b8543088e0bb2023c5f5099e001c02390c500a642fa023c007008a17d426780c3032606d43bd881f240e19dc78386ff1e0100be017800d0bb2005402280350d020a8401d81af008e47940528ec6808b01142fa40478bea133c02380350097016404740479d96014c762402f801a176400a85f5005e01162b085cd05920c0a017c00d002a176434082a10bea133c01d81af008a012c2fa84cf013a189c0178e9d204a111c188817a805f017c2fa84cf005e186c78d4045801a00542ec8681054217d426781af008a022c02f80471d42409c22387eb07f60fa427683bf14461332023c5d9002a17d426786810542022c02f802f0c363c7a022c5f5099e014c022806d008d014e37f861f00a501b63fb854308ea24bc09384ed105e13348e28a2301f101162fa84cf005e0114785806d036d027680b802f1e19022e80d802f1e21014e0ba81b4809740ac0178f22808f3c2c80a802f82da0272006c007009600347e990ad035e3afc86281512182136402390be801b012c0d781a9001a47440a881df00a6022c147856102ce0c2418c853f01c200bc6a68f5f1d8e039486c402f81f60fbc46680c5005e11340ee8fdd02723d8a017cf5d00aa00ba07dd0d704ba4342070c00d034e1a0405fc2af033d022e04580bf07de434a045c03501160fbc86b803f1eb5014e85c8f55216a00fc02940c580de077476540bf806a3b1c02c802e811700d4333810d09da0f3440b91df17323264747407189da0412029c035051e1584184853f04ba42ca025c1af000e014c00691d102a201c40459191201a3c0c05f804b22f902fe31383488117001c00691d1035e022c05f90111e5e03ec803828f0ac24874184853f047e3f1205fc007017e012c26c80071f2a1d448bd40bf89b211140b481e71f3d022e7838e81017e00c430f8f0080e33bbc8ae8f87000207748ab405380a606bc0ef800d23a2054404580c51e6e01c480f40c58116031407081cb0f320fbc0868821232a20e47d640c59e2a01c4744408b9f1e45d477b90010396068c8b1405383be06bc0298129018a0a3c2b083090a7e0694045902304ba40720d2cea104ba3a6a062c1af001a014c8e881df018a04a40dc8e968253014c0ef800d23a206bc094828f0ac2072c90e83090a7e06941f78135119a1bbc4608e8d01063a1a0d2ce85047e3aba094c05309b206bc00691d10cce077c0628129039e1d440459192818b199c210810d09da03140e381a5088a11dc0f38b452045031602f84d9037a03141708f1883bf174c19381a705660abc151819e839f043426a8f08838f3a6443f8ea080a7014c0e38ffb039b40141478561061214fc12e8ffe838f06bc0e382510396459c0ee916083970a3c2b08309154d071e778828f0ac20c2429f8efb04ba3bd2029c1af00a6023a0dec6270c8106e6045901281c3015c04e87e30f0213b40a684c9099a133c29f80e10656099a0d7c99d035d06de0f481b4835f00440e8814f051e092411688a9055e0c641ca833304d105ce16a8172834b3cec799887f1e61010e6fe8042833b130c0e784ea83274034803900b05721124064417386360a7a0b8c50f02df0824266416d8f02481a0afc45716c1055e30e86232105053e1248acf038e1cfc14d82f7134504fe7a782c31f7904a6741808b1f41048e1a68fa0823b10841a18122823304a40c98e7e81af09340e540c381861884313918c818745ec30f918080d301a414d4063800e018a041c561051e14fc3f740478c3e011a039c317177d00fe31381188007) (q (ReplayFast.packedGroup 6 0x450404780150bb200ec03d913c811f43a44ce808e81230274550408f825a001c898808f227a2d4409b817c811f00d47f6812d000e44c4152813b029208ec39c80771dc501ee00a8681017e17d203bcd81005d01ce03a90e680df04b43204065825a31f2030c2cf033d01260968144805704e40ba4029a406009e09681b4802304b40a44003800601940138a750021000e09680290312070c41880031eba009c00880071f323edc0938fa309be00ac2e8806f0f323e32001c0270022199c0018129005d00a60148011004e000c017800d1af6024414e8a13061200747b181f104b900a600880271af6004401380290007000c1088178805304b40178091001a0a7414d802306120af403086ff00e606d40c48145009221b492991b903561bdc01491b480c3009c0088f9300c23ea42b0853f005602c2030c05f05b5009e0088007014a00bc0068077084201ec00e805f004e023c7cf402780ee108400880a5005e003403d801d00c2009c03281e70a8610f412e88850612024414e407b80220294017800d004e036a030c12d00ee05148e2809f00c201ea04fc09f00ee004405280070182023c7cc40c1832a04746038320813f04b403b8011014a00bc0068023028a471408f807b800e3e647da8e8714b61d747a44077825a0044052802f000e05148e291b900ee1d7403d8f9f1f7a04fc7a791b509ea078c324809e80f704b400880a5005e009c032807700f606249298083018101ee0038fa91f4e3e543ae813d1e8901de096802700220294017800d029201dc74180db01fd01de008807b1542138400785d100ed01ee03d80c19f6e3ed404b8fa280f70044052807b005d0296305800280f704b40138145237201940e8800d0122008c14d82bd009246d403d8f9318823cea03dc12d004e0194048829d0612062492981b510da01cc37f81ab0dee00a63228638804f04b40a880f100460294014807b004e3e8c7418261036a08ec12892030366040400e4027805203c400380271f0e04740474027825a03c40a88023000e0294014807b08ce0594013811f1d023a2c74384750e36110c649407b825a3e4c7d4811f1d1900a60968151004600a400885cf0eba030414e824b0542060403d82288183002c1898319063a09cc06040a5805200442e7828f0ac202a409783190676029400580c18172091417840b9833e47dc07640a58ac214fc1478309015202940f680b181b202c2052cf391ec2099c745403181b6007200dc12706e50046096801b002200bc0068023014a03c403281b52406335c06b8f32803704b4008802f001a008c05281fb01e2036c0a48f5b04a200c4742805f00c63e82008c003014a00542ec86810566030405c82d705a60754008801a8173000c05280150bb21a040c7829e814b02940178003018202e4052802f066e000a05cc29b03160a7a014c029000502960968007001a008c0528f87043a3e5a052c12d014a3e2c00680b8814b2674096800d0046028c1f481c30b7602940928224814b04b47ad800d004606b40fa818924a6070c7d880a5051e1584184853f0df21bf411280cf0232076414a829309c6170c13e80d100a102960038065014a0af40ba81031f2e04a406281248253003406d4103825a00340818022818b04b400680230312040c062925301063eaa052c29b019e0a84096800d004606d49018bff000e02947cb40cf825a0a6c006802303a2033c0328091036a480c06b8faa819f04b414d82a1053e003401182b1253e0c644e0811905a206c4096800d0046001c0fa81fb1f2e3d6c7c580a303b20fa40678050823304b400680230eba04640d681fb03b23d6a092c00d003a017c00680231f4216ec7c440c5800e3e7c7c981111f6101960328025018a017c06d8f5e818b04b40018f81000e19047cd40259f4a03147d68025008b17440078044818b04b403280031f0202e60e4802280cb00343598f8080370304107801b00ca3362012c025000e3e6a012cf8f1f7600947a580b900063e04062813d1f7100ae2b0854b0a8e2674637800b005602260ab845d01110316096802300063e042dd8fad0c82267426f8de91ebd02e67c780b902223eb205cc00d0c163e02012c0b9001a3e0401282ac81733e3c09680b91f4a008c3ae811f1d1102e609681490eba3a24128887b1ebd024609682a100e63e4c179802f001a008c150809109da066c2644091805e003401180071f3e16ec7d882a1079a0f3c24f83ed01221c1c38480c9047618c411a8e8d0eba3d3c062812d000e3a343ae8f4f1f3e357c6ad8189117a11f405c869b04aa1932064c12d02750246096846f02520fa40068023054203240928091101e20440fa883f109a18dc0c38678825310f422184371f51049642f83a70b3a3ea2064c4d91e7502e605c8580818b07e415f8c34817312541c882c106b21aa2039c02f025a014c26784cb0a7e0974184829f057a06d40e187572406003401181b304660492017c0731f0a00bc04b8f82814b04b41b5407380e63d4c7bf81011f0a00bc7c180b91f023dec064884d0dfe02947bb80c50026014c5ee84cf1efa17442fa40c5825a3dec7298030817302947bd80071ef23ddc4a281bb16a214fc72984ed125d02967bd80071ef202947bd80071ef205547bf4073871a3dea017c02f1eee01cc0118771017101ce09680c50bba) (ReplayFast.packedGroup 6 0x6e012801a800300ac01280090002001c0108ffd1ff240047fd900300e205ba015c0250012000400a800700420034011802b005e3fe47fd8475015a3f0c3ae804b1d2500be0038015005e401c19a8e9501de1d7408a8fc4805f022c45e80150156006c69f901700da3a5c80a8693089a06fc06481090149006e00a808b1062003400d402b804a00040039011200a406c03c8034804b002400a8021001a008c01585610a9e151c2a58025012e408c81585cf051e0c64189802f0eba051c07e8ea1033e09f406980330006001c8088273204e08ec226809f099e132434884ed054206341aa402f851e0c4c18c8007202200547e783671e7602cc016c273071202e2012c009000e00b48ed8009005a005400685610a9633042a3854f084200040178fd9205202ec26f85dd033a09d47e5811901ce1dbc101841b030a0092017c5470b9e0a3c18c8313005e0e2438b80b8805f0a3c18983190a9e29d47ed854b0a8e00540cf802f1f9a1d7407e8e9f04fa015c069803300063454083403384be058c050402f9fb60054071876f01663ce2016c0090ac2153c00a80070042402480f8fd7204200dc14780dd06320c4c7e480b30ede3cca015c009000200847fe90052002158453a828f0a7e01ac801400980020054003800d004600247fc802d200e001c015900a805b001c00883351d2a24840774009811620c40008009200a00b47fd803f1e5a05040428ffe805b00040e64009802a003401180a307d2033c0fa8667005e00cc004802d1d2e1d7403680db1f8e1dbc00e4035a0363a840988d811e7500ce80a80790262031c74d402f802a003401180a307d6033c0fc81f7004e477c05e808b24a61584147853f061200ac8138077018202c438087030e3e1c746bb869a805721ec0459253002a020c7ee80091d42007e6c08013814e000a004c027240608ec22681bf036619bc0524001801e00240788015000e003400085d123a210644428aa1087a15ac02280130bba11a425c861503ea000c06d8c9d14461f2426691ef09da0cf402790068027022c41888bd00260d0473b802b1e61004e19e901b203202ac8034001979200840088e9900023cca004c015000e008400f82570012408c804901d08fe076c0e2852120420af427680688013007c0788015001a008c010875d110a2a8428f8013087a133c0049017202a04ac02981ab0065007e5e480028027095c0098007001a408c8088fcf0ba21c2c08d851f08fe0d9c42481a1203640b43ee80d10082007a010c0c5002b005401086b3002900ae02c810e802b00ac00a8007005e017a014c0290f8500be0158015005e267400e8117020100be01580150262114c017402d820a2dc40aa402b82d20404003804700e621ec2b0828f062614fc2a58309063204b4043802b213a429484f80a904ba00d453a80f9006e428c2dc819f016604d4093816c805705a4003804700e6040443d85610a7e0a3c184812d010e00ac7f88fe9024a097409c80351d221e6453a802c810f03c45e48086805705a4003804700e615842a5887b051e14fc184812d06320c4c08081ed026e04e40158017016603ec2428182827305a4003804700e60a3c1898d81007600bc119824500b608641508060826f08ac01782671b023baa096c101180e1d7406e8125015207b4775912d2292053490f8057025347fc64d40a983da42a2043c087005d011e22980a902d2011c63d84530055011e43d8046810f00d4008825d0f4a415404390a4824f0914093827d0ac10186147831900c20a6a092c1ed1fe904662a385cb0b720462080c007226e040400a81251dda3604098802e820304040928eec820304040039136820304046c0802f06aa13b4266854f044104960928174824f002c0af411b8026046a092c057133a42aa08ec7cd004d035665e88a6818b03ac06140478d6600342eb80350ba60474023811f2285011e08e8047018a00342eb803501aa44cc08fc08b24a6020a06ac3ef0022035492283c90741047602380c5001a175c01a85d3226e4514008881312d23fda062c5d9008e003489191290bae00d406288bf010644ba023c047001a172c6cc802a80bf05d402f899d213d04660ce80e68207017c02b8efc8203471402440ed833e09140b340d7825a035a075c12d0391036609681e081ab04b43a340a3825a028a068c12d01a9033e09681ac818b04b450b40c1825a096205fc12d01d502c609691b0814f04b411140a5825a084a04fc12d03fd027609681c0811704b40c44077825a1be201ac077006a00548a78007022e44d203bc99d214d00d60968007226a00d487789430f4a21ec2b0828f173e114c853853f0612415c043802e806b21ec2b0828f0116429c29f830920ae08fc03b80348117453c2b0828f0a7e0c2406e8160806b21ec8538ee902b200d47f9403b801600f4116822f0e7e0ccc1898e0f04d100d601a853f011610e201ac0a704cd005600a803b21d1005600a8035224900ee01d8151227900ee7f6913b0076450200ac015227500d6096809d1b0200d204ec02f2282001c898809f20a60274088883b227213d453a913e813f1d74096803583863b8c3cc899d0069027689e8fed188244ea047c12d038501ee02a8174807704b400a9125000e44c426c803b05420a94874837b07de0c9c89c403b802a449426c8052802b))) (q (ReplayFast.packedGroup 6 0x45942ee916104761bfc77880991b020af40e28002800b001400a800d001e474400180db014e007200cc005002a00340fd8019001e474400180db003a016c0704019802a004c0fd8017023a3fea004c00901d60052004c0170026001400a800d00120a9400d80190061006e83a905f20de02448384019800e00543ae80a700de000c5e48066802f006400984d9002a001c0068011019e028c01480d9188202fc0fb83eb0662157400b815c80330024009c99d002a003400e8005000e004439c8251000636047864005802a00340788011002600147888017933a03fa009c015011e1efc06b8011001a004c00b8003014e0dca00bc015001a0d3400c82510331004e0248877002a00440788007001a004c00b9165027a02ac82f80030eba01fc07f8ef0802f173c00a800d133a0074053800300320c4c18c802d002a173c006899d003a029c00180190626005c024889b04e6006c14d868b057a1b0c4f5401b802a00344ce801d014e000c00c8313072a0a841ed80c880330a745eb82a1056a0e5471880c8802f004c00a800d06e6023c00a80a70f32000c6c08f0e80270054006837301e2001c00a801301c229d402d800300ae360409185bb00cd004e00a81fb0026015c02d8a750245004e00a81fb03ea037400381d70eca006483780170ede004a00cc305101205ba00bc12101e2457c78486011936464a003c015001a001c000899d003a005c0818174802f000400a800d133a007c00e40059b02001400c8f3a800b360400a800d0046001400b8f928033001c00b9011203640143949026802f0054006802301be00160098005000e005c8c0875d015e41b200bc017000a00643ae90748033004c3ae8011014e039481f4017802600141b38001234a04448cc919f1882468a009cd81000500166c08003197e017400b80050025005e02e806e8027205441a8b7b2319002e06180148003001c000800b002a00340118013002e00842b0828f0a7e0c2400c801b004a047c0f6918f1e0a03c402b814d243e04a48ad402584ce3c1a00dc01300c600aa00cc28f061215842a5853f0032047c133802f1e0d0066147831306320c242b0854b0a7e048400c80b7003601844e082671e0500662b0854b051e039c07c80fb099e0c0c8ac801915c23c0a010d18d0ac20a3c29f854b061207b48c58267005e3c0200bc00b002e21ec85f4017802e004c005811f10f64304147830906320c4c2b0853f0a9607b4861803701f2006c0cf4017801626748624013802a002c0098f9f133a029c8624013802a0034011800b004e480c00181c5057a005c05390bf053602540094017802a0744097800d007a05fc09982450071004e00a800d0046002c0e8899d05363afc1508d610075002e00a800d00ea002c01e817f0466094c013806524060af40cb81b280170f140098017004215842a5800b0111005e00b8013004a0f14015c0b7002a074413a8561051e09f400c81430712082c01985e90056173427182b1084500ce36b8618805700340e885db2385005e0098025051e005c2b0854b005600be05b80fb003100ae2b0854b051e0c4c0218015001a01d41e280210056055c121402b851e0c4c2dc8457164210dc04684ed08de08cc12283cf00c2020440b4021802a07440e9807d19e610da00cc313063203b200bc28f06260c64009801503a200dc0cf8245045a059c1a7828f06260c6401b819f048a1584021854b011a115c07c4013804a000400a800d00ea005c4ce828f06120c6418989470ac214fc009869514ea00dc06e80f9033e0b4400d80030032016c11f8267009a3aba00cc99d128e0a3c1898319033e006c00a80210b7600647614021802a0434858401b8b7215842a380cd0065006614783130632067c13a899d002a16ec01080b301a6000c13f8050802715842a3853f002e0a3c189801504e600944a383190612267400680750026006401581ed217216ec00d90d68057005400b899d051e0c242b0853f0026009400680750032151c1898273128e0c6485b85bb21aa006e2e7802f017216e406980e90066080c0018d1500aa041a00ccecb03da3b22009c5610a8e14fc00b828f062600541398025128e0c64184899d0002003403a8267005616ec00c80971e3200bc2e785b90172034c01980128033005400680750002009400b828f0612158429f8267005616ec2a3831304e6251c18c899d1e2e00bc2e785b90172034c07480330406000c68a801900b605dc3fa82bd003500ae77c81ed1df5005e012802b000621ec13a8947002e00bc2dc89250196121459084b7016a2e1c07b8050805f15842a38015001a11b413e843701aa055a015c28f06260c642b08547004a0f1400a8093029e00ac2dc829b02d62c82015c015001a074415d819107121512012c015001a01d4012899d0056018c2b0828f0a7e0c245e48c07008a000c39c823f17ea3aba015c025005e0114015402f802a003407580748057018c7614025979201ec001402181e6434200dc4ed02150006010800900560004811902b14ea40b2000c02b004a00240038021002a00340118001003640248068da5201e401c089900b099e110c42f80f5101e08ec4188e95067a03ba00dc02b004a0024010801b202634fc80b901902de05c42ee86cd006e044c28384ff02b60b4427381a105aa03a40cf83130135) (q (ReplayFast.packedGroup 1 0x54006842114720072001c1b3029646d2000c001000e00540068075002e00147fd80130052004c00b8015000a459c04e884d0032457c0048007027a) (ReplayFast.packedGroup 0 0x1500160004509929f05420af404787bf0eae000a000c0110002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40049 : (runProg 6 (evenMask 217) (s40049,get4 s40049 0) p40049).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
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
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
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
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 44] [16] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 44] [16] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4157 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4217 := (m.poolC true [14, 37] [16] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 44] [16] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4293 := (m.poolC true [19, 44] [16] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4337 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 44] [16] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 44] [32] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 44] [16] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 44] [32] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 44] [16] 0 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [28, 38] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [28, 44] [16] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4569 := (m.poolC true [35, 44] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4581 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 44] [16] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 44] [32] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4665 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 44] [16] 0 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4695 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4697 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [44, 61] [32] 0 0 (by decide))
  have Z4705 := (m.poolC true [44, 62] [16] 0 0 (by decide))
  have Z4707 := (m.poolC true [44, 62] [32] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 18] [15] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [63] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6117 := (m.poolC false [6, 18] [15] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 53] [15] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6151 := (m.poolC false [6, 53] [63] 0 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 60] [15] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6167 := (m.poolC false [6, 60] [63] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6213 := (m.poolC false [9, 53] [15] 0 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6239 := (m.poolC false [10, 17] [63] 0 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6295 := (m.poolC false [12, 17] [63] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 60] [63] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 53] [15] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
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
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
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
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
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
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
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
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h50 h51 h55 h57 h68 h69 h74 h85 h89 h105 h117 h118 h119 h125
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u73 := (R u105 (R u89 (R u65 Z452 65) 89) 105)
  have u21 := (R u85 Z1042 85)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u41 := (R u105 Z2083 105)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u121 := (R u113 (R u105 (R u89 Z2939 89) 105) 113)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u97 := (R u113 (R u105 (R u65 Z1705 65) 105) 113)
  have good : Claims4 f s40049 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z3616,(R Z7254 u74 74),(R u1 Z13 1)⟩,⟨(R Z1010 u4 4),Z4617,(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨Z1846,Z5583,Z1846,Z1846⟩,⟨Z2664,Z6416,Z2664,Z2664⟩⟩,⟨⟨Z291,Z3825,(R Z7390 u118 118),Z291⟩,⟨(R u96 Z1229 96),Z4854,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1999,Z5778,Z1999,Z1999⟩,⟨Z2987,Z6892,Z2987,Z2987⟩⟩,⟨⟨Z558,Z4101,(R Z7534 u118 118),Z558⟩,⟨(R u96 Z1452 96),Z5161,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u105 Z2219 105),Z6062,(R u105 Z2219 105),(R u105 Z2219 105)⟩,⟨Z3164,(R Z7004 u118 118),Z3164,Z3164⟩⟩,⟨⟨Z747,Z4349,(R Z7775 u125 125),Z747⟩,⟨(R u96 Z1648 96),Z5360,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2409 48),(R Z6228 u74 74),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3417,Z7104,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3651,(R Z7281 u74 74),(R u65 Z126 65)⟩,⟨(R u68 Z1034 68),Z4667,(R u68 Z1034 68),(R u68 Z1034 68)⟩,⟨Z1871,Z5652,Z1871,Z1871⟩,⟨(R u49 Z2687 49),Z6538,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z320,Z3855,Z7415,Z320⟩,⟨Z1307,Z4948,Z1307,Z1307⟩,⟨(R u48 Z2038 48),Z5812,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R (R Z3021 u51 51) u57 57),(R (R Z6916 u74 74) u125 125),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z618,Z4161,(R Z7566 u125 125),Z618⟩,⟨(R u32 Z1520 32),Z5203,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2255 48),(R Z6104 u74 74),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u55 Z3228 55),Z7034,(R u55 Z3228 55),(R u55 Z3228 55)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4395,Z7815,(R u112 (R u96 Z822 96) 112)⟩,⟨(R Z1734 u2 2),Z5395,(R Z1734 u2 2),(R Z1734 u2 2)⟩,⟨(R u48 Z2466 48),Z6282,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3445,Z7146,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u68 Z184 68),Z3712,Z7307,(R u68 Z184 68)⟩,⟨Z1121,Z4707,Z1121,Z1121⟩,⟨Z1929,Z5706,Z1929,Z1929⟩,⟨(R u55 Z2790 55),(R Z6584 u118 118),(R u55 Z2790 55),(R u55 Z2790 55)⟩⟩,⟨⟨Z377,Z3871,Z7458,Z377⟩,⟨Z1377,Z5060,Z1377,Z1377⟩,⟨(R u112 Z2076 112),Z5835,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z3051 u121 121),Z6938,(R Z3051 u121 121),(R Z3051 u121 121)⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z4211,(R Z7611 u125 125),(R (R Z665 u69 69) u73 73)⟩,⟨(R u96 Z1558 96),Z5266,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2303,Z6137,Z2303,Z2303⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7058,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z926,Z4449,Z926,Z926⟩,⟨(R Z1762 u97 97),Z5479,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u112 Z2485 112),Z6328,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3498,(R Z7174 u74 74),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z247,Z3771,Z7356,Z247⟩,⟨Z1180,Z4757,Z1180,Z1180⟩,⟨Z1968,Z5745,Z1968,Z1968⟩,⟨(R (R Z2888 u118 118) u119 119),(R Z6672 u125 125),(R (R Z2888 u118 118) u119 119),(R (R Z2888 u118 118) u119 119)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4003,(R Z7487 u125 125),(R (R Z484 u2 2) u9 9)⟩,⟨Z1413,Z5101,Z1413,Z1413⟩,⟨(R u105 Z2164 105),Z5871,(R u105 Z2164 105),(R u105 Z2164 105)⟩,⟨Z3107,Z6962,Z3107,Z3107⟩⟩,⟨⟨(R Z718 u74 74),Z4255,(R Z7743 u118 118),(R Z718 u74 74)⟩,⟨(R u96 Z1601 96),Z5304,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2364 48),(R Z6168 u125 125),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3339,Z7080,Z3339,Z3339⟩⟩,⟨⟨Z971,Z4539,Z971,Z971⟩,⟨(R Z1813 u97 97),Z5548,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u113 Z2605 113),Z6368,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3534,(R Z7206 u74 74),Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81) u97 97),Z3620,(R Z7259 u74 74),(R (R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81) u97 97)⟩,⟨(R Z1015 u4 4),Z4629,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨(R u68 Z1851 68),Z5597,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2671,(R Z6430 u118 118),Z2671,Z2671⟩⟩,⟨⟨(R Z295 u69 69),Z3830,(R Z7397 u125 125),(R Z295 u69 69)⟩,⟨(R u96 Z1238 96),Z4876,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2014,Z5785,Z2014,Z2014⟩,⟨(R Z2993 u121 121),Z6898,(R Z2993 u121 121),(R Z2993 u121 121)⟩⟩,⟨⟨(R Z562 u73 73),Z4117,Z7540,(R Z562 u73 73)⟩,⟨Z1466,Z5176,Z1466,Z1466⟩,⟨(R u105 Z2228 105),Z6072,(R u105 Z2228 105),(R u105 Z2228 105)⟩,⟨Z3176,Z7010,Z3176,Z3176⟩⟩,⟨⟨Z771,Z4359,(R Z7788 u118 118),Z771⟩,⟨(R u96 Z1652 96),Z5369,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2430 112),Z6239,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3424,Z7129,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3658,(R Z7290 u74 74),(R u65 Z130 65)⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z4677,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨Z1892,Z5671,Z1892,Z1892⟩,⟨Z2742,(R Z6552 u118 118),Z2742,Z2742⟩⟩,⟨⟨Z334,Z3859,Z7421,Z334⟩,⟨(R Z1329 u25 25),Z4989,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R u48 Z2047 48),Z5816,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3031,Z6922,Z3031,Z3031⟩⟩,⟨⟨Z627,Z4175,(R Z7592 u118 118),Z627⟩,⟨(R u32 Z1530 32),Z5221,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2269 112),Z6112,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R (R Z3259 u119 119) u125 125),(R Z7039 u74 74),(R (R Z3259 u119 119) u125 125),(R (R Z3259 u119 119) u125 125)⟩⟩,⟨⟨Z883,Z4403,(R (R Z7836 u118 118) u125 125),Z883⟩,⟨Z1749,Z5404,Z1749,Z1749⟩,⟨(R u112 Z2473 112),(R Z6292 u125 125),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3456,(R Z7151 u125 125),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u68 Z188 68),Z3739,Z7314,(R u68 Z188 68)⟩,⟨(R u85 Z1127 85),Z4715,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z1936,Z5714,Z1936,Z1936⟩,⟨(R u55 Z2807 55),(R Z6598 u125 125),(R u55 Z2807 55),(R u55 Z2807 55)⟩⟩,⟨⟨(R u68 Z385 68),Z3879,(R Z7463 u118 118),(R u68 Z385 68)⟩,⟨Z1385,Z5066,Z1385,Z1385⟩,⟨(R (R u105 (R (R Z2133 u73 73) u97 97) 105) u121 121),Z5849,(R (R u105 (R (R Z2133 u73 73) u97 97) 105) u121 121),(R (R u105 (R (R Z2133 u73 73) u97 97) 105) u121 121)⟩,⟨Z3077,Z6944,Z3077,Z3077⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z4223,(R Z7625 u118 118),(R (R Z670 u69 69) u73 73)⟩,⟨(R u32 Z1573 32),Z5280,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u105 Z2328 105),Z6148,(R u105 Z2328 105),(R u105 Z2328 105)⟩,⟨Z3320,(R Z7063 u118 118),Z3320,Z3320⟩⟩,⟨⟨(R Z931 u81 81),Z4465,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R Z1787 u3 3),Z5505,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),Z6340,(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57)⟩,⟨Z3505,(R Z7182 u74 74),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z263,Z3794,Z7362,Z263⟩,⟨(R Z1199 u119 119),Z4767,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R Z1974 u118 118),Z5752,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2958,(R (R Z6686 u118 118) u125 125),Z2958,Z2958⟩⟩,⟨⟨Z522,Z4029,Z7493,Z522⟩,⟨(R u32 Z1424 32),Z5127,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u105 Z2170 105),Z5942,(R u105 Z2170 105),(R u105 Z2170 105)⟩,⟨Z3114,Z6968,Z3114,Z3114⟩⟩,⟨⟨(R Z723 u74 74),Z4293,(R Z7754 u118 118),(R Z723 u74 74)⟩,⟨(R u96 Z1605 96),Z5308,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2378 112),(R Z6182 u74 74),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3380,Z7086,Z3380,Z3380⟩⟩,⟨⟨Z982,Z4575,Z982,Z982⟩,⟨Z1818,Z5559,Z1818,Z1818⟩,⟨(R Z2626 u119 119),(R Z6384 u118 118),(R Z2626 u119 119),(R Z2626 u119 119)⟩,⟨Z3540,(R Z7217 u74 74),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3637,(R (R Z7264 u74 74) u125 125),(R u65 Z67 65)⟩,⟨Z1019,Z4639,Z1019,Z1019⟩,⟨Z1856,Z5618,Z1856,Z1856⟩,⟨Z2675,Z6442,Z2675,Z2675⟩⟩,⟨⟨Z299,Z3845,Z7403,Z299⟩,⟨(R u96 Z1245 96),Z4882,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R Z2024 u119 119),Z5794,(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨(R Z2997 u121 121),(R Z6904 u74 74),(R Z2997 u121 121),(R Z2997 u121 121)⟩⟩,⟨⟨Z569,Z4131,(R Z7545 u125 125),Z569⟩,⟨(R (R Z1488 u21 21) u25 25),Z5184,(R (R Z1488 u21 21) u25 25),(R (R Z1488 u21 21) u25 25)⟩,⟨Z2235,(R Z6084 u118 118),Z2235,Z2235⟩,⟨(R (R Z3205 u118 118) u125 125),(R Z7015 u125 125),(R (R Z3205 u118 118) u125 125),(R (R Z3205 u118 118) u125 125)⟩⟩,⟨⟨Z775,Z4367,(R Z7795 u125 125),Z775⟩,⟨(R u96 Z1656 96),Z5378,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2434 112),Z6254,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3430,Z7135,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 Z176 68),Z3665,Z7294,(R u68 Z176 68)⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z4689,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨Z1897,Z5683,Z1897,Z1897⟩,⟨Z2749,(R Z6568 u125 125),Z2749,Z2749⟩⟩,⟨⟨Z346,Z3863,Z7447,Z346⟩,⟨(R u89 Z1337 89),Z5028,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨(R u112 Z2061 112),Z5827,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3042,(R Z6927 u118 118),Z3042,Z3042⟩⟩,⟨⟨Z634,Z4183,Z7597,Z634⟩,⟨(R u32 Z1534 32),Z5240,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2279 112),Z6117,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3264,(R Z7045 u74 74),Z3264,Z3264⟩⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z4413,(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨Z1754,Z5413,Z1754,Z1754⟩,⟨(R u112 Z2477 112),Z6300,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3465,(R Z7162 u125 125),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u68 Z192 68),Z3760,(R Z7319 u125 125),(R u68 Z192 68)⟩,⟨(R Z1147 u118 118),Z4723,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z1948,Z5727,Z1948,Z1948⟩,⟨(R u55 (R Z2813 u51 51) 55),(R Z6612 u118 118),(R u55 (R Z2813 u51 51) 55),(R u55 (R Z2813 u51 51) 55)⟩⟩,⟨⟨(R u68 Z392 68),Z3886,(R Z7474 u118 118),(R u68 Z392 68)⟩,⟨Z1394,Z5070,Z1394,Z1394⟩,⟨Z2150,Z5858,Z2150,Z2150⟩,⟨Z3087,Z6950,Z3087,Z3087⟩⟩,⟨⟨Z678,Z4237,(R Z7632 u125 125),Z678⟩,⟨(R u32 Z1577 32),Z5288,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R Z2345 u125 125),(R Z6152 u118 118),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3325,Z7068,Z3325,Z3325⟩⟩,⟨⟨Z936,Z4501,Z936,Z936⟩,⟨Z1796,Z5526,Z1796,Z1796⟩,⟨(R u113 Z2551 113),(R Z6348 u125 125),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3510,(R Z7189 u74 74),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3813,(R Z7372 u118 118),(R Z272 u2 2)⟩,⟨(R u32 Z1209 32),Z4780,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u55 Z1980 55),Z5763,(R u55 Z1980 55),(R u55 Z1980 55)⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z6708 u125 125),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4043,Z7499,(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1431 32),Z5143,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2207,Z6038,Z2207,Z2207⟩,⟨Z3121,Z6993,Z3121,Z3121⟩⟩,⟨⟨Z737,Z4311,(R Z7761 u118 118),Z737⟩,⟨(R u32 Z1628 32),Z5332,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2388 112),(R Z6200 u74 74),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3393,Z7092,Z3393,Z3393⟩⟩,⟨⟨(R Z986 u81 81),Z4583,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1826,Z5563,Z1826,Z1826⟩,⟨Z2647,Z6396,Z2647,Z2647⟩,⟨Z3574,(R (R Z7222 u74 74) u118 118),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3644,(R Z7270 u74 74),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1024,Z4647,Z1024,Z1024⟩,⟨(R u68 Z1860 68),Z5636,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2679,Z6533,Z2679,Z2679⟩⟩,⟨⟨Z310,Z3850,Z7409,Z310⟩,⟨(R (R u89 (R Z1302 u81 81) 89) u121 121),Z4910,(R (R u89 (R Z1302 u81 81) 89) u121 121),(R (R u89 (R Z1302 u81 81) 89) u121 121)⟩,⟨(R Z2028 u119 119),Z5805,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨Z3006,(R Z6911 u74 74),Z3006,Z3006⟩⟩,⟨⟨(R u68 Z599 68),Z4153,(R Z7558 u118 118),(R u68 Z599 68)⟩,⟨(R u89 (R u85 Z1503 85) 89),Z5189,(R u89 (R u85 Z1503 85) 89),(R u89 (R u85 Z1503 85) 89)⟩,⟨(R u48 Z2248 48),Z6096,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3211,(R Z7026 u125 125),Z3211,Z3211⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4385,(R Z7807 u125 125),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5389,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u48 Z2457 48),Z6270,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3437,(R Z7140 u118 118),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u68 Z180 68),Z3674,(R Z7302 u118 118),(R u68 Z180 68)⟩,⟨Z1113,Z4697,Z1113,Z1113⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),Z5694,(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,⟨(R Z2756 u50 50),Z6572,(R Z2756 u50 50),(R Z2756 u50 50)⟩⟩,⟨⟨(R Z350 u69 69),Z3867,(R Z7452 u125 125),(R Z350 u69 69)⟩,⟨Z1351,Z5053,Z1351,Z1351⟩,⟨(R u112 Z2070 112),Z5831,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z3046 u121 121),Z6932,(R Z3046 u121 121),(R Z3046 u121 121)⟩⟩,⟨⟨(R Z644 u9 9),Z4197,Z7606,(R Z644 u9 9)⟩,⟨(R u96 Z1548 96),Z5257,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2286 112),Z6130,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7051 u74 74),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z922,Z4429,Z922,Z922⟩,⟨Z1758,Z5453,Z1758,Z1758⟩,⟨(R u112 Z2481 112),Z6317,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3491,Z7170,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3764,Z7330,(R u1 Z201 1)⟩,⟨(R u55 Z1168 55),Z4743,(R u55 Z1168 55),(R u55 Z1168 55)⟩,⟨Z1955,Z5733,Z1955,Z1955⟩,⟨(R u55 Z2844 55),(R Z6656 u118 118),(R u55 Z2844 55),(R u55 Z2844 55)⟩⟩,⟨⟨Z472,Z3989,(R Z7480 u118 118),Z472⟩,⟨(R u89 Z1401 89),Z5087,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨Z2156,Z5865,Z2156,Z2156⟩,⟨Z3099,Z6956,Z3099,Z3099⟩⟩,⟨⟨Z694,Z4245,Z7738,Z694⟩,⟨(R u32 Z1581 32),Z5293,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2360 48),Z6164,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3331,Z7074,Z3331,Z3331⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z4511,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨Z1809,Z5540,Z1809,Z1809⟩,⟨(R u113 Z2558 113),Z6352,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3527,(R Z7199 u74 74),Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z287,Z3821,Z7385,Z287⟩,⟨(R u32 Z1216 32),Z4825,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u55 Z1991 55),Z5767,(R u55 Z1991 55),(R u55 Z1991 55)⟩,⟨(R Z2972 u50 50),Z6886,(R Z2972 u50 50),(R Z2972 u50 50)⟩⟩,⟨⟨Z547,Z4063,Z7529,Z547⟩,⟨(R u96 Z1445 96),Z5147,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R Z2211 u41 41),Z6048,(R Z2211 u41 41),(R Z2211 u41 41)⟩,⟨(R Z3130 u57 57),Z6999,(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z741,Z4335,Z7770,Z741⟩,⟨(R u96 Z1644 96),Z5338,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2405 48),(R (R Z6214 u74 74) u118 118),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3399,Z7098,Z3399,Z3399⟩⟩,⟨⟨Z991,Z4607,Z991,Z991⟩,⟨(R Z1841 u4 4),Z5574,(R Z1841 u4 4),(R Z1841 u4 4)⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z6400 u125 125),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3591,(R Z7248 u74 74),Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3617,(R Z7255 u74 74),(R u1 Z14 1)⟩,⟨Z1011,Z4619,Z1011,Z1011⟩,⟨Z1847,Z5584,Z1847,Z1847⟩,⟨Z2668,Z6420,Z2668,Z2668⟩⟩,⟨⟨Z292,Z3827,(R (R Z7391 u118 118) u125 125),Z292⟩,⟨(R u96 Z1232 96),Z4860,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2004,Z5779,Z2004,Z2004⟩,⟨Z2988,Z6893,Z2988,Z2988⟩⟩,⟨⟨(R Z559 u73 73),Z4107,Z7536,(R Z559 u73 73)⟩,⟨(R u96 Z1456 96),Z5164,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2224,Z6064,Z2224,Z2224⟩,⟨Z3165,Z7006,Z3165,Z3165⟩⟩,⟨⟨Z749,Z4351,(R Z7782 u118 118),Z749⟩,⟨(R u96 Z1649 96),Z5362,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2411 48),(R (R Z6230 u74 74) u125 125),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3418,Z7105,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3652,(R (R Z7282 u74 74) u125 125),(R u65 Z127 65)⟩,⟨(R u68 Z1035 68),Z4669,(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨Z1874,Z5658,Z1874,Z1874⟩,⟨(R u55 (R u49 Z2692 49) 55),Z6540,(R u55 (R u49 Z2692 49) 55),(R u55 (R u49 Z2692 49) 55)⟩⟩,⟨⟨(R Z322 u3 3),Z3856,Z7417,(R Z322 u3 3)⟩,⟨Z1322,Z4971,Z1322,Z1322⟩,⟨(R u48 Z2039 48),Z5813,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R (R Z3023 u51 51) u57 57),Z6917,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z621,Z4167,Z7588,Z621⟩,⟨(R u32 Z1521 32),Z5204,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2259 48),Z6106,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u55 Z3229 55),(R Z7035 u125 125),(R u55 Z3229 55),(R u55 Z3229 55)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4397,(R Z7816 u125 125),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R Z1735 u2 2) u50 50),Z5396,(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,⟨(R u48 Z2467 48),Z6284,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3446,(R Z7147 u118 118),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u68 Z185 68),Z3716,Z7310,(R u68 Z185 68)⟩,⟨(R u85 Z1122 85),Z4709,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1930,Z5707,Z1930,Z1930⟩,⟨(R u55 Z2795 55),Z6592,(R u55 Z2795 55),(R u55 Z2795 55)⟩⟩,⟨⟨(R Z378 u4 4),Z3874,Z7459,(R Z378 u4 4)⟩,⟨Z1380,Z5061,Z1380,Z1380⟩,⟨(R u105 Z2110 105),Z5836,(R u105 Z2110 105),(R u105 Z2110 105)⟩,⟨Z3052,Z6940,Z3052,Z3052⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z4217,(R Z7618 u118 118),(R (R Z666 u69 69) u73 73)⟩,⟨(R u96 Z1559 96),Z5267,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2315,Z6138,Z2315,Z2315⟩,⟨Z3317,Z7059,Z3317,Z3317⟩⟩,⟨⟨Z927,Z4455,Z927,Z927⟩,⟨(R Z1763 u97 97),Z5480,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u112 Z2487 112),(R Z6330 u118 118),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3500,(R Z7178 u74 74),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z249,Z3773,(R Z7357 u118 118),Z249⟩,⟨(R u85 Z1185 85),Z4760,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R Z1971 u118 118),Z5746,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R (R Z2890 u118 118) u119 119),(R Z6680 u118 118),(R (R Z2890 u118 118) u119 119),(R (R Z2890 u118 118) u119 119)⟩⟩,⟨⟨Z512,Z4013,(R Z7488 u125 125),Z512⟩,⟨(R u32 Z1418 32),Z5107,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u105 Z2165 105),Z5872,(R u105 Z2165 105),(R u105 Z2165 105)⟩,⟨Z3108,Z6963,Z3108,Z3108⟩⟩,⟨⟨(R Z719 u74 74),Z4259,Z7745,(R Z719 u74 74)⟩,⟨(R u96 Z1602 96),Z5305,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2375 112),(R Z6170 u74 74),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3341,(R Z7081 u125 125),Z3341,Z3341⟩⟩,⟨⟨Z972,Z4547,Z972,Z972⟩,⟨(R Z1814 u97 97),Z5555,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u113 Z2615 113),Z6372,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3536,(R Z7207 u74 74),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3632,(R (R Z7260 u74 74) u118 118),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1016,Z4631,Z1016,Z1016⟩,⟨Z1852,Z5603,Z1852,Z1852⟩,⟨Z2672,(R Z6432 u118 118),Z2672,Z2672⟩⟩,⟨⟨(R Z296 u69 69),Z3831,Z7398,(R Z296 u69 69)⟩,⟨(R u96 Z1241 96),Z4877,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2016,Z5787,Z2016,Z2016⟩,⟨(R Z2994 u121 121),Z6899,(R Z2994 u121 121),(R Z2994 u121 121)⟩⟩,⟨⟨(R Z564 u73 73),Z4119,(R Z7541 u118 118),(R Z564 u73 73)⟩,⟨Z1476,Z5181,Z1476,Z1476⟩,⟨(R u105 Z2229 105),Z6078,(R u105 Z2229 105),(R u105 Z2229 105)⟩,⟨Z3181,(R Z7011 u118 118),Z3181,Z3181⟩⟩,⟨⟨Z772,Z4361,(R Z7789 u118 118),Z772⟩,⟨(R u96 Z1653 96),Z5370,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2431 112),Z6240,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3425,Z7131,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3660,(R (R Z7291 u74 74) u125 125),(R u68 Z173 68)⟩,⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z4679,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨Z1893,Z5678,Z1893,Z1893⟩,⟨Z2743,Z6560,Z2743,Z2743⟩⟩,⟨⟨Z336,Z3860,(R Z7422 u125 125),Z336⟩,⟨(R Z1330 u25 25),Z5001,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨(R u48 Z2048 48),Z5824,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3032,Z6923,Z3032,Z3032⟩⟩,⟨⟨Z628,Z4177,Z7594,Z628⟩,⟨(R u32 Z1531 32),Z5227,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2273 112),Z6113,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3260 u125 125),(R Z7040 u74 74),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨Z894,Z4405,(R (R Z7847 u118 118) u125 125),Z894⟩,⟨Z1750,Z5405,Z1750,Z1750⟩,⟨(R u112 Z2474 112),Z6294,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3460,(R Z7158 u118 118),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u68 Z189 68),Z3756,(R Z7315 u118 118),(R u68 Z189 68)⟩,⟨(R u85 Z1129 85),Z4717,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1941,Z5720,Z1941,Z1941⟩,⟨(R u55 (R Z2808 u51 51) 55),(R Z6600 u125 125),(R u55 (R Z2808 u51 51) 55),(R u55 (R Z2808 u51 51) 55)⟩⟩,⟨⟨(R u68 Z386 68),Z3880,Z7465,(R u68 Z386 68)⟩,⟨(R u89 Z1388 89),Z5067,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R (R u105 (R (R Z2134 u73 73) u97 97) 105) u121 121),Z5851,(R (R u105 (R (R Z2134 u73 73) u97 97) 105) u121 121),(R (R u105 (R (R Z2134 u73 73) u97 97) 105) u121 121)⟩,⟨Z3078,(R Z6945 u125 125),Z3078,Z3078⟩⟩,⟨⟨Z671,Z4227,(R (R Z7626 u118 118) u125 125),Z671⟩,⟨(R u32 Z1574 32),Z5283,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u105 Z2332 105),(R Z6149 u118 118),(R u105 Z2332 105),(R u105 Z2332 105)⟩,⟨Z3321,Z7065,Z3321,Z3321⟩⟩,⟨⟨(R Z932 u81 81),Z4467,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R (R Z1788 u3 3) u51 51),Z5508,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u113 Z2506 113),Z6342,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3506,(R Z7185 u74 74),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z267,Z3800,Z7368,Z267⟩,⟨Z1201,Z4768,Z1201,Z1201⟩,⟨(R Z1975 u118 118),Z5757,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z2959,(R (R Z6688 u118 118) u125 125),Z2959,Z2959⟩⟩,⟨⟨Z531,Z4033,Z7495,Z531⟩,⟨(R u32 Z1425 32),Z5132,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R Z2188 u74 74),(R Z5950 u125 125),(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3115,Z6969,Z3115,Z3115⟩⟩,⟨⟨Z724,Z4299,Z7757,Z724⟩,⟨(R u96 Z1606 96),Z5309,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2385 112),(R Z6184 u74 74),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3384,Z7087,Z3384,Z3384⟩⟩,⟨⟨(R Z983 u81 81),Z4577,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1819,Z5560,Z1819,Z1819⟩,⟨Z2628,Z6390,Z2628,Z2628⟩,⟨Z3542,(R Z7218 u74 74),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3639,(R Z7266 u74 74),(R u65 Z68 65)⟩,⟨(R u68 Z1021 68),Z4641,(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨(R u68 Z1857 68),Z5621,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2676,Z6444,Z2676,Z2676⟩⟩,⟨⟨Z300,Z3847,Z7405,Z300⟩,⟨(R u96 Z1247 96),Z4900,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2025,Z5795,Z2025,Z2025⟩,⟨Z2998,(R Z6907 u74 74),Z2998,Z2998⟩⟩,⟨⟨Z588,Z4133,(R Z7552 u118 118),Z588⟩,⟨(R u89 (R u85 Z1497 85) 89),Z5185,(R u89 (R u85 Z1497 85) 89),(R u89 (R u85 Z1497 85) 89)⟩,⟨Z2240,Z6090,Z2240,Z2240⟩,⟨(R (R Z3206 u118 118) u125 125),(R Z7022 u118 118),(R (R Z3206 u118 118) u125 125),(R (R Z3206 u118 118) u125 125)⟩⟩,⟨⟨Z777,Z4371,(R Z7803 u118 118),Z777⟩,⟨(R u96 Z1657 96),Z5381,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2435 112),Z6258,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3433,(R Z7136 u125 125),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u68 Z177 68),Z3668,Z7297,(R u68 Z177 68)⟩,⟨Z1095,Z4691,Z1095,Z1095⟩,⟨Z1899,Z5684,Z1899,Z1899⟩,⟨Z2750,Z6569,Z2750,Z2750⟩⟩,⟨⟨(R Z347 u69 69),Z3864,(R Z7448 u118 118),(R Z347 u69 69)⟩,⟨(R u89 Z1338 89),Z5039,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R u112 Z2064 112),Z5828,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3043,Z6929,Z3043,Z3043⟩⟩,⟨⟨(R Z639 u9 9),Z4185,(R Z7600 u118 118),(R Z639 u9 9)⟩,⟨(R u32 Z1535 32),Z5242,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2280 112),Z6118,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7047 u74 74),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z4415,(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨Z1755,Z5414,Z1755,Z1755⟩,⟨(R u112 Z2478 112),Z6310,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3467,(R Z7164 u118 118),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u68 Z193 68),Z3761,Z7324,(R u68 Z193 68)⟩,⟨Z1148,Z4725,Z1148,Z1148⟩,⟨Z1950,Z5728,Z1950,Z1950⟩,⟨Z2840,Z6620,Z2840,Z2840⟩⟩,⟨⟨(R u68 Z398 68),Z3979,Z7476,(R u68 Z398 68)⟩,⟨(R u89 Z1397 89),Z5071,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2151,Z5859,Z2151,Z2151⟩,⟨Z3088,Z6951,Z3088,Z3088⟩⟩,⟨⟨Z679,Z4239,Z7733,Z679⟩,⟨(R u32 Z1578 32),Z5289,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2348,Z6158,Z2348,Z2348⟩,⟨Z3326,Z7069,Z3326,Z3326⟩⟩,⟨⟨Z941,Z4505,Z941,Z941⟩,⟨Z1797,Z5529,Z1797,Z1797⟩,⟨(R u113 Z2552 113),Z6349,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3512,(R Z7193 u74 74),Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z284,Z3816,Z7375,Z284⟩,⟨(R u32 Z1210 32),Z4808,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u55 Z1983 55),Z5764,(R u55 Z1983 55),(R u55 Z1983 55)⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z6710 u125 125),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4045,(R Z7500 u125 125),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1432 32),Z5144,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2208,Z6040,Z2208,Z2208⟩,⟨Z3125,Z6995,Z3125,Z3125⟩⟩,⟨⟨Z738,Z4315,(R (R Z7762 u118 118) u125 125),Z738⟩,⟨(R u32 Z1629 32),Z5335,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2389 112),(R Z6204 u74 74),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3394,Z7093,Z3394,Z3394⟩⟩,⟨⟨(R Z988 u81 81),Z4587,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1832,Z5564,Z1832,Z1832⟩,⟨Z2648,(R Z6397 u125 125),Z2648,Z2648⟩,⟨Z3575,(R Z7224 u74 74),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3645,(R (R Z7271 u74 74) u125 125),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1025 68),Z4659,(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨(R u68 Z1863 68),Z5637,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2680,Z6534,Z2680,Z2680⟩⟩,⟨⟨Z314,Z3852,(R Z7410 u125 125),Z314⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z4916,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨(R Z2029 u119 119),Z5806,(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨Z3009,(R (R Z6912 u74 74) u118 118),Z3009,Z3009⟩⟩,⟨⟨(R u68 Z600 68),Z4155,(R Z7559 u118 118),(R u68 Z600 68)⟩,⟨(R u89 Z1504 89),Z5190,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨(R u48 Z2249 48),(R Z6098 u125 125),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u55 Z3222 55),(R Z7028 u118 118),(R u55 Z3222 55),(R u55 Z3222 55)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4387,(R Z7809 u118 118),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5391,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u48 Z2461 48),Z6272,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3439,Z7142,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u68 Z181 68),Z3679,Z7304,(R u68 Z181 68)⟩,⟨Z1114,Z4701,Z1114,Z1114⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),Z5697,(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,⟨(R Z2757 u50 50),Z6580,(R Z2757 u50 50),(R Z2757 u50 50)⟩⟩,⟨⟨(R Z352 u69 69),Z3868,Z7453,(R Z352 u69 69)⟩,⟨(R Z1359 u74 74),Z5056,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R u112 Z2071 112),Z5832,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z3047 u121 121),Z6933,(R Z3047 u121 121),(R Z3047 u121 121)⟩⟩,⟨⟨Z648,Z4199,(R Z7607 u118 118),Z648⟩,⟨(R u96 Z1549 96),Z5263,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2287 112),Z6132,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7052 u74 74) u125 125),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z923,Z4433,Z923,Z923⟩,⟨(R Z1759 u97 97),Z5459,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u112 Z2482 112),Z6318,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3493,(R Z7171 u125 125),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3765,(R Z7331 u125 125),(R u1 Z205 1)⟩,⟨(R Z1169 u21 21),Z4744,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨Z1957,Z5738,Z1957,Z1957⟩,⟨Z2866,Z6664,Z2866,Z2866⟩⟩,⟨⟨Z475,Z3993,(R Z7481 u118 118),Z475⟩,⟨(R u89 Z1402 89),Z5091,(R u89 Z1402 89),(R u89 Z1402 89)⟩,⟨(R Z2157 u41 41),Z5868,(R Z2157 u41 41),(R Z2157 u41 41)⟩,⟨Z3101,Z6957,Z3101,Z3101⟩⟩,⟨⟨Z695,Z4247,Z7739,Z695⟩,⟨(R u32 Z1582 32),Z5298,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2361 48),(R Z6165 u125 125),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3333,Z7076,Z3333,Z3333⟩⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z4523,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨Z1810,Z5541,Z1810,Z1810⟩,⟨(R Z2574 u118 118),Z6362,(R Z2574 u118 118),(R Z2574 u118 118)⟩,⟨Z3528,(R Z7200 u74 74),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z288,Z3822,Z7386,Z288⟩,⟨(R u32 Z1218 32),Z4831,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u55 Z1993 55),Z5772,(R u55 Z1993 55),(R u55 Z1993 55)⟩,⟨Z2984,Z6887,Z2984,Z2984⟩⟩,⟨⟨Z548,Z4067,(R Z7530 u125 125),Z548⟩,⟨(R u96 Z1446 96),Z5156,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R Z2212 u41 41),Z6049,(R Z2212 u41 41),(R Z2212 u41 41)⟩,⟨(R Z3131 u57 57),(R Z7000 u125 125),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨Z742,Z4337,(R Z7771 u118 118),Z742⟩,⟨(R u96 Z1645 96),Z5339,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2406 48),(R (R Z6216 u74 74) u118 118),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3412,Z7099,Z3412,Z3412⟩⟩,⟨⟨Z993,Z4609,Z993,Z993⟩,⟨(R Z1843 u4 4),Z5576,(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨(R (R Z2652 u50 50) u51 51),Z6410,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3613,(R Z7249 u74 74),Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),Z3618,(R (R Z7256 u74 74) u125 125),(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9)⟩,⟨(R Z1012 u4 4),Z4625,(R Z1012 u4 4),(R Z1012 u4 4)⟩,⟨(R u68 Z1848 68),Z5585,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2669,Z6426,Z2669,Z2669⟩⟩,⟨⟨Z293,Z3828,Z7395,Z293⟩,⟨(R u96 Z1235 96),Z4874,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2007,Z5783,Z2007,Z2007⟩,⟨Z2991,Z6895,Z2991,Z2991⟩⟩,⟨⟨(R Z560 u73 73),Z4113,Z7537,(R Z560 u73 73)⟩,⟨(R u96 Z1457 96),Z5170,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u105 Z2226 105),Z6066,(R u105 Z2226 105),(R u105 Z2226 105)⟩,⟨Z3166,Z7007,Z3166,Z3166⟩⟩,⟨⟨Z761,Z4353,Z7784,Z761⟩,⟨(R u96 Z1650 96),Z5363,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2428 112),Z6234,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3420,(R Z7106 u125 125),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3654,(R (R Z7284 u74 74) u118 118),(R u65 Z128 65)⟩,⟨Z1037,Z4671,Z1037,Z1037⟩,⟨Z1875,Z5668,Z1875,Z1875⟩,⟨(R u55 (R u49 Z2693 49) 55),Z6548,(R u55 (R u49 Z2693 49) 55),(R u55 (R u49 Z2693 49) 55)⟩⟩,⟨⟨(R Z323 u3 3),Z3857,(R Z7418 u118 118),(R Z323 u3 3)⟩,⟨Z1327,Z4984,Z1327,Z1327⟩,⟨(R u48 Z2041 48),Z5814,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R (R Z3025 u51 51) u57 57),Z6918,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z622,Z4169,Z7589,Z622⟩,⟨(R u32 Z1522 32),Z5211,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2260 48),Z6108,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3234,(R Z7037 u74 74),Z3234,Z3234⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4399,(R Z7817 u125 125),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1736 u2 2) u50 50),Z5399,(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,⟨(R u48 Z2471 48),Z6288,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3447,Z7149,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u68 Z186 68),Z3719,Z7311,(R u68 Z186 68)⟩,⟨(R u85 Z1124 85),Z4711,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z1931,Z5712,Z1931,Z1931⟩,⟨(R u55 Z2796 55),Z6594,(R u55 Z2796 55),(R u55 Z2796 55)⟩⟩,⟨⟨(R Z379 u4 4),Z3875,(R Z7460 u125 125),(R Z379 u4 4)⟩,⟨(R Z1381 u25 25),Z5062,(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨(R (R u105 (R Z2130 u97 97) 105) u121 121),Z5837,(R (R u105 (R Z2130 u97 97) 105) u121 121),(R (R u105 (R Z2130 u97 97) 105) u121 121)⟩,⟨Z3054,(R Z6941 u118 118),Z3054,Z3054⟩⟩,⟨⟨(R Z668 u69 69),Z4219,(R Z7622 u125 125),(R Z668 u69 69)⟩,⟨(R u96 Z1560 96),Z5269,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R Z2316 u41 41),Z6139,(R Z2316 u41 41),(R Z2316 u41 41)⟩,⟨Z3318,Z7060,Z3318,Z3318⟩⟩,⟨⟨Z928,Z4461,Z928,Z928⟩,⟨Z1765,Z5503,Z1765,Z1765⟩,⟨(R u49 Z2500 49),(R Z6332 u118 118),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3501,(R Z7179 u74 74),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z261,Z3774,Z7360,Z261⟩,⟨(R u85 Z1186 85),Z4761,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z1972,Z5747,Z1972,Z1972⟩,⟨(R Z2892 u118 118),(R Z6682 u118 118),(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨Z518,Z4017,Z7491,Z518⟩,⟨(R u32 Z1419 32),Z5124,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u105 Z2167 105),Z5922,(R u105 Z2167 105),(R u105 Z2167 105)⟩,⟨Z3109,Z6965,Z3109,Z3109⟩⟩,⟨⟨(R Z720 u74 74),Z4275,Z7746,(R Z720 u74 74)⟩,⟨(R u96 Z1603 96),Z5306,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2376 112),(R Z6176 u74 74),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3372,Z7082,Z3372,Z3372⟩⟩,⟨⟨Z979,Z4559,Z979,Z979⟩,⟨(R Z1815 u97 97),Z5557,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u113 Z2616 113),Z6380,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3538,(R Z7213 u74 74),Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3633,(R Z7262 u74 74),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1017,Z4633,Z1017,Z1017⟩,⟨(R u68 Z1853 68),Z5613,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2673,Z6438,Z2673,Z2673⟩⟩,⟨⟨(R Z297 u69 69),Z3832,Z7401,(R Z297 u69 69)⟩,⟨(R u96 Z1242 96),Z4879,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2018,Z5788,Z2018,Z2018⟩,⟨(R Z2995 u121 121),(R Z6900 u125 125),(R Z2995 u121 121),(R Z2995 u121 121)⟩⟩,⟨⟨Z565,Z4121,Z7543,Z565⟩,⟨Z1482,Z5182,Z1482,Z1482⟩,⟨(R u105 Z2230 105),Z6080,(R u105 Z2230 105),(R u105 Z2230 105)⟩,⟨Z3182,Z7013,Z3182,Z3182⟩⟩,⟨⟨Z773,Z4363,(R (R Z7790 u118 118) u125 125),Z773⟩,⟨(R u96 Z1654 96),Z5374,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2432 112),Z6242,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3427,(R Z7132 u118 118),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3661,(R (R Z7292 u74 74) u125 125),(R u68 Z174 68)⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z4681,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨Z1894,Z5679,Z1894,Z1894⟩,⟨Z2744,Z6564,Z2744,Z2744⟩⟩,⟨⟨Z343,Z3861,Z7444,Z343⟩,⟨Z1333,Z5007,Z1333,Z1333⟩,⟨(R u48 Z2050 48),Z5825,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3033,Z6924,Z3033,Z3033⟩⟩,⟨⟨Z632,Z4179,Z7595,Z632⟩,⟨(R u32 Z1532 32),Z5231,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2274 112),Z6114,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R (R Z3261 u119 119) u125 125),(R Z7043 u74 74),(R (R Z3261 u119 119) u125 125),(R (R Z3261 u119 119) u125 125)⟩⟩,⟨⟨(R Z905 u50 50),Z4407,(R Z905 u50 50),(R Z905 u50 50)⟩,⟨Z1751,Z5408,Z1751,Z1751⟩,⟨(R u112 Z2475 112),Z6295,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3462,Z7160,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u68 Z190 68),Z3758,Z7317,(R u68 Z190 68)⟩,⟨Z1133,Z4719,Z1133,Z1133⟩,⟨Z1943,Z5724,Z1943,Z1943⟩,⟨(R u55 (R Z2809 u51 51) 55),Z6608,(R u55 (R Z2809 u51 51) 55),(R u55 (R Z2809 u51 51) 55)⟩⟩,⟨⟨Z389,Z3881,Z7466,Z389⟩,⟨(R u89 Z1389 89),Z5068,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨(R (R u105 (R (R Z2135 u73 73) u97 97) 105) u121 121),Z5852,(R (R u105 (R (R Z2135 u73 73) u97 97) 105) u121 121),(R (R u105 (R (R Z2135 u73 73) u97 97) 105) u121 121)⟩,⟨Z3080,Z6946,Z3080,Z3080⟩⟩,⟨⟨Z676,Z4233,Z7630,Z676⟩,⟨(R u32 Z1575 32),Z5284,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u105 Z2334 105),(R Z6150 u118 118),(R u105 Z2334 105),(R u105 Z2334 105)⟩,⟨Z3322,Z7066,Z3322,Z3322⟩⟩,⟨⟨(R Z933 u81 81),Z4483,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R (R Z1789 u3 3) u51 51),Z5513,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117) u121 121),Z6344,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117) u121 121),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117) u121 121)⟩,⟨Z3508,(R Z7186 u74 74),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R Z268 u2 2),Z3810,(R Z7369 u125 125),(R Z268 u2 2)⟩,⟨(R u32 Z1203 32),Z4774,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R Z1976 u118 118),Z5759,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z2962,Z6702,Z2962,Z2962⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4035,(R Z7496 u118 118),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1426 32),Z5137,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2189,Z6030,Z2189,Z2189⟩,⟨Z3119,(R Z6970 u125 125),Z3119,Z3119⟩⟩,⟨⟨Z735,Z4303,(R Z7758 u125 125),Z735⟩,⟨(R u96 Z1607 96),Z5312,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2386 112),(R Z6194 u74 74),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3385,Z7089,Z3385,Z3385⟩⟩,⟨⟨(R Z984 u81 81),Z4579,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1820,Z5561,Z1820,Z1820⟩,⟨Z2645,Z6392,Z2645,Z2645⟩,⟨Z3564,(R Z7219 u74 74),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3641,(R (R Z7267 u74 74) u118 118),(R u65 Z71 65)⟩,⟨Z1022,Z4643,Z1022,Z1022⟩,⟨Z1858,Z5624,Z1858,Z1858⟩,⟨Z2677,(R Z6446 u125 125),Z2677,Z2677⟩⟩,⟨⟨Z308,Z3848,(R Z7406 u118 118),Z308⟩,⟨(R u89 Z1281 89),Z4903,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R Z2026 u119 119),Z5798,(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨Z2999,(R Z6908 u74 74),Z2999,Z2999⟩⟩,⟨⟨(R Z590 u4 4),Z4135,Z7555,(R Z590 u4 4)⟩,⟨(R u89 Z1498 89),Z5186,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨Z2242,Z6092,Z2242,Z2242⟩,⟨(R Z3207 u125 125),Z7024,(R Z3207 u125 125),(R Z3207 u125 125)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4375,Z7805,(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1658 96),Z5386,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2436 112),Z6260,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3434,Z7137,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u68 Z178 68),Z3670,Z7299,(R u68 Z178 68)⟩,⟨Z1108,Z4693,Z1108,Z1108⟩,⟨(R (R Z1919 u69 69) u97 97),Z5686,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨Z2754,Z6570,Z2754,Z2754⟩⟩,⟨⟨(R Z348 u69 69),Z3865,Z7450,(R Z348 u69 69)⟩,⟨(R u89 Z1340 89),Z5040,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨(R u112 Z2065 112),Z5829,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3044,Z6930,Z3044,Z3044⟩⟩,⟨⟨(R Z640 u9 9),Z4187,Z7602,(R Z640 u9 9)⟩,⟨(R u96 Z1546 96),Z5252,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2281 112),Z6119,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7048 u74 74) u118 118),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z920,Z4417,Z920,Z920⟩,⟨Z1756,Z5416,Z1756,Z1756⟩,⟨(R u112 Z2479 112),Z6314,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3488,(R Z7165 u118 118),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3762,(R Z7327 u118 118),(R u1 Z195 1)⟩,⟨(R u55 Z1166 55),Z4729,(R u55 Z1166 55),(R u55 Z1166 55)⟩,⟨Z1951,Z5730,Z1951,Z1951⟩,⟨(R u55 Z2841 55),Z6624,(R u55 Z2841 55),(R u55 Z2841 55)⟩⟩,⟨⟨Z403,Z3981,Z7477,Z403⟩,⟨(R u89 Z1399 89),Z5072,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨Z2153,Z5862,Z2153,Z2153⟩,⟨Z3092,Z6953,Z3092,Z3092⟩⟩,⟨⟨Z680,Z4241,Z7735,Z680⟩,⟨(R u32 Z1579 32),Z5290,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2350 48),Z6160,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3327,Z7072,Z3327,Z3327⟩⟩,⟨⟨(R Z958 u51 51),Z4507,(R Z958 u51 51),(R Z958 u51 51)⟩,⟨Z1799,Z5534,Z1799,Z1799⟩,⟨(R u113 Z2556 113),Z6350,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3514,(R Z7194 u74 74),Z3514,Z3514⟩⟩⟩,⟨⟨⟨Z285,Z3817,(R Z7376 u125 125),Z285⟩,⟨(R u32 Z1212 32),Z4812,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u55 Z1989 55),Z5765,(R u55 Z1989 55),(R u55 Z1989 55)⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z6712 u125 125),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z544,Z4047,Z7522,Z544⟩,⟨(R u96 Z1440 96),Z5145,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2209,Z6042,Z2209,Z2209⟩,⟨(R Z3126 u57 57),(R Z6996 u118 118),(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨Z739,Z4331,(R Z7767 u125 125),Z739⟩,⟨(R u32 Z1642 32),Z5336,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2390 112),(R Z6212 u74 74),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3395,(R Z7094 u125 125),Z3395,Z3395⟩⟩,⟨⟨Z989,Z4601,Z989,Z989⟩,⟨Z1839,Z5565,Z1839,Z1839⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z6398 u125 125),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3577,(R Z7225 u74 74),Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3647,(R (R Z7278 u74 74) u118 118),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1027 68),Z4661,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨(R u68 Z1864 68),Z5648,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u55 (R u49 Z2682 49) 55),Z6535,(R u55 (R u49 Z2682 49) 55),(R u55 (R u49 Z2682 49) 55)⟩⟩,⟨⟨Z315,Z3853,Z7413,Z315⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z4926,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨Z2030,Z5810,Z2030,Z2030⟩,⟨Z3018,(R Z6914 u74 74),Z3018,Z3018⟩⟩,⟨⟨(R u68 Z611 68),Z4157,(R (R Z7560 u118 118) u125 125),(R u68 Z611 68)⟩,⟨(R u89 (R u85 Z1509 85) 89),Z5191,(R u89 (R u85 Z1509 85) 89),(R u89 (R u85 Z1509 85) 89)⟩,⟨(R u48 Z2253 48),(R Z6100 u125 125),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u55 Z3225 55),(R Z7029 u118 118),(R u55 Z3225 55),(R u55 Z3225 55)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4389,(R Z7810 u118 118),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1712,Z5393,Z1712,Z1712⟩,⟨(R u48 Z2462 48),(R Z6274 u118 118),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3441,Z7143,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u68 Z182 68),Z3680,Z7305,(R u68 Z182 68)⟩,⟨(R Z1116 u21 21),Z4703,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z1924,Z5702,Z1924,Z1924⟩,⟨(R Z2759 u50 50),(R Z6581 u118 118),(R Z2759 u50 50),(R Z2759 u50 50)⟩⟩,⟨⟨Z353,Z3869,Z7455,Z353⟩,⟨Z1360,Z5058,Z1360,Z1360⟩,⟨(R u112 Z2073 112),Z5833,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z3048 u121 121),Z6936,(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨Z654,Z4201,Z7609,Z654⟩,⟨(R u96 Z1556 96),Z5264,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2292,Z6134,Z2292,Z2292⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7053,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z924,Z4435,Z924,Z924⟩,⟨(R Z1760 u97 97),Z5473,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u112 Z2483 112),Z6319,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3495,(R Z7172 u125 125),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3767,Z7353,(R u1 Z207 1)⟩,⟨(R u85 Z1175 85),Z4751,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z1959,Z5743,Z1959,Z1959⟩,⟨Z2885,Z6668,Z2885,Z2885⟩⟩,⟨⟨Z478,Z3995,(R (R Z7482 u118 118) u125 125),Z478⟩,⟨Z1406,Z5095,Z1406,Z1406⟩,⟨(R Z2159 u41 41),Z5869,(R Z2159 u41 41),(R Z2159 u41 41)⟩,⟨Z3103,(R Z6958 u125 125),Z3103,Z3103⟩⟩,⟨⟨Z697,Z4249,(R Z7740 u125 125),Z697⟩,⟨(R u96 Z1599 96),Z5302,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2362 48),(R Z6166 u125 125),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3335,(R Z7077 u118 118),Z3335,Z3335⟩⟩,⟨⟨Z967,Z4533,Z967,Z967⟩,⟨Z1811,Z5543,Z1811,Z1811⟩,⟨(R u113 Z2603 113),Z6364,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3531,(R (R Z7201 u74 74) u125 125),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z289,Z3823,(R Z7387 u125 125),Z289⟩,⟨(R u32 Z1219 32),Z4843,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u55 Z1994 55),Z5775,(R u55 Z1994 55),(R u55 Z1994 55)⟩,⟨Z2985,Z6888,Z2985,Z2985⟩⟩,⟨⟨Z555,Z4071,Z7531,Z555⟩,⟨(R u96 Z1450 96),Z5158,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u105 Z2217 105),Z6050,(R u105 Z2217 105),(R u105 Z2217 105)⟩,⟨Z3158,Z7001,Z3158,Z3158⟩⟩,⟨⟨Z743,Z4339,Z7773,Z743⟩,⟨(R u96 Z1646 96),Z5353,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2407 48),(R Z6224 u74 74),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3413,Z7101,Z3413,Z3413⟩⟩,⟨⟨Z996,Z4613,Z996,Z996⟩,⟨(R Z1844 u4 4),Z5581,(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨Z2660,Z6412,Z2660,Z2660⟩,⟨Z3614,(R Z7251 u74 74),Z3614,Z3614⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3619,(R Z7257 u74 74),(R u65 Z19 65)⟩,⟨(R Z1014 u4 4),Z4627,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨Z1850,Z5586,Z1850,Z1850⟩,⟨Z2670,Z6428,Z2670,Z2670⟩⟩,⟨⟨(R Z294 u69 69),Z3829,(R Z7396 u125 125),(R Z294 u69 69)⟩,⟨(R u96 Z1236 96),Z4875,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2010,Z5784,Z2010,Z2010⟩,⟨Z2992,(R Z6896 u118 118),Z2992,Z2992⟩⟩,⟨⟨(R Z561 u73 73),Z4115,(R Z7538 u125 125),(R Z561 u73 73)⟩,⟨(R u96 Z1458 96),Z5175,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u105 Z2227 105),Z6070,(R u105 Z2227 105),(R u105 Z2227 105)⟩,⟨Z3175,(R Z7008 u125 125),Z3175,Z3175⟩⟩,⟨⟨Z768,Z4355,(R Z7786 u125 125),Z768⟩,⟨(R u96 Z1651 96),Z5368,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2429 112),Z6238,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3422,Z7128,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3656,(R (R (R Z7286 u74 74) u118 118) u125 125),(R u65 Z129 65)⟩,⟨(R u85 Z1070 85),Z4673,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1880,Z5669,Z1880,Z1880⟩,⟨(R u49 Z2698 49),(R Z6550 u118 118),(R u49 Z2698 49),(R u49 Z2698 49)⟩⟩,⟨⟨(R Z326 u3 3),Z3858,Z7420,(R Z326 u3 3)⟩,⟨(R Z1328 u25 25),Z4988,(R Z1328 u25 25),(R Z1328 u25 25)⟩,⟨(R u48 Z2044 48),Z5815,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3030,Z6919,Z3030,Z3030⟩⟩,⟨⟨Z626,Z4173,Z7591,Z626⟩,⟨(R u32 Z1523 32),Z5217,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2261 48),Z6110,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R (R Z3258 u119 119) u125 125),(R Z7038 u74 74),(R (R Z3258 u119 119) u125 125),(R (R Z3258 u119 119) u125 125)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4401,(R Z7834 u118 118),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1737 u2 2) u50 50),Z5400,(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,⟨(R u112 Z2472 112),(R Z6290 u125 125),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3452,Z7150,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u68 Z187 68),Z3724,Z7312,(R u68 Z187 68)⟩,⟨(R u85 Z1126 85),Z4713,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z1934,Z5713,Z1934,Z1934⟩,⟨(R u55 Z2797 55),Z6596,(R u55 Z2797 55),(R u55 Z2797 55)⟩⟩,⟨⟨(R u68 Z380 68),Z3878,Z7462,(R u68 Z380 68)⟩,⟨(R Z1382 u25 25),Z5063,(R Z1382 u25 25),(R Z1382 u25 25)⟩,⟨(R u105 (R (R Z2131 u73 73) u97 97) 105),Z5848,(R u105 (R (R Z2131 u73 73) u97 97) 105),(R u105 (R (R Z2131 u73 73) u97 97) 105)⟩,⟨Z3075,Z6943,Z3075,Z3075⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z4221,(R Z7624 u118 118),(R (R Z669 u69 69) u73 73)⟩,⟨(R u96 Z1561 96),Z5272,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u105 Z2326 105),Z6140,(R u105 Z2326 105),(R u105 Z2326 105)⟩,⟨Z3319,Z7062,Z3319,Z3319⟩⟩,⟨⟨(R Z930 u81 81),Z4463,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1770,Z5504,Z1770,Z1770⟩,⟨(R u49 Z2501 49),Z6338,(R u49 Z2501 49),(R u49 Z2501 49)⟩,⟨Z3503,(R Z7180 u74 74),Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z262,Z3793,(R Z7361 u125 125),Z262⟩,⟨(R u85 Z1188 85),Z4763,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R Z1973 u118 118),Z5749,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2946,(R Z6684 u118 118),Z2946,Z2946⟩⟩,⟨⟨Z519,Z4019,Z7492,Z519⟩,⟨(R u32 Z1420 32),Z5125,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u105 Z2168 105),Z5930,(R u105 Z2168 105),(R u105 Z2168 105)⟩,⟨Z3113,(R Z6966 u118 118),Z3113,Z3113⟩⟩,⟨⟨Z721,Z4277,(R Z7747 u125 125),Z721⟩,⟨(R u96 Z1604 96),Z5307,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2377 112),(R Z6178 u74 74),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3375,Z7085,Z3375,Z3375⟩⟩,⟨⟨Z980,Z4569,Z980,Z980⟩,⟨(R Z1817 u97 97),Z5558,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u113 Z2617 113),(R Z6382 u118 118),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3539,(R (R Z7214 u74 74) u125 125),Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3635,(R Z7263 u74 74),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1018 68),Z4635,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨(R u68 Z1854 68),Z5615,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2674,Z6440,Z2674,Z2674⟩⟩,⟨⟨(R Z298 u69 69),Z3842,Z7402,(R Z298 u69 69)⟩,⟨(R u96 Z1244 96),Z4880,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2021,Z5792,Z2021,Z2021⟩,⟨(R Z2996 u121 121),(R Z6902 u74 74),(R Z2996 u121 121),(R Z2996 u121 121)⟩⟩,⟨⟨Z568,Z4123,Z7544,Z568⟩,⟨(R (R Z1487 u21 21) u25 25),Z5183,(R (R Z1487 u21 21) u25 25),(R (R Z1487 u21 21) u25 25)⟩,⟨(R u105 Z2231 105),(R Z6082 u118 118),(R u105 Z2231 105),(R u105 Z2231 105)⟩,⟨Z3184,Z7014,Z3184,Z3184⟩⟩,⟨⟨Z774,Z4365,Z7794,Z774⟩,⟨(R u96 Z1655 96),Z5376,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2433 112),Z6244,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3428,Z7134,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u68 Z175 68),Z3663,Z7293,(R u68 Z175 68)⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z4687,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨Z1896,Z5681,Z1896,Z1896⟩,⟨Z2748,(R Z6566 u125 125),Z2748,Z2748⟩⟩,⟨⟨Z345,Z3862,Z7445,Z345⟩,⟨(R u89 Z1335 89),Z5022,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R u112 Z2058 112),Z5826,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3035,Z6926,Z3035,Z3035⟩⟩,⟨⟨Z633,Z4181,(R Z7596 u125 125),Z633⟩,⟨(R u32 Z1533 32),Z5234,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2275 112),Z6115,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3262 u119 119),(R Z7044 u74 74),(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z4411,(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨Z1752,Z5412,Z1752,Z1752⟩,⟨(R u112 Z2476 112),Z6298,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3463,Z7161,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u68 Z191 68),Z3759,Z7318,(R u68 Z191 68)⟩,⟨Z1138,Z4721,Z1138,Z1138⟩,⟨Z1946,Z5726,Z1946,Z1946⟩,⟨(R u55 (R Z2810 u51 51) 55),(R Z6610 u118 118),(R u55 (R Z2810 u51 51) 55),(R u55 (R Z2810 u51 51) 55)⟩⟩,⟨⟨(R u68 Z391 68),Z3885,(R Z7467 u125 125),(R u68 Z391 68)⟩,⟨(R u89 Z1390 89),Z5069,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨Z2136,Z5857,Z2136,Z2136⟩,⟨Z3086,Z6949,Z3086,Z3086⟩⟩,⟨⟨Z677,Z4235,(R Z7631 u125 125),Z677⟩,⟨(R u32 Z1576 32),Z5286,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u105 Z2339 105),(R Z6151 u118 118),(R u105 Z2339 105),(R u105 Z2339 105)⟩,⟨Z3323,(R Z7067 u125 125),Z3323,Z3323⟩⟩,⟨⟨(R Z934 u81 81),Z4493,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R (R Z1791 u3 3) u51 51),Z5524,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u113 Z2550 113),(R Z6346 u125 125),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3509,(R (R Z7187 u74 74) u125 125),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R Z269 u2 2),Z3811,Z7371,(R Z269 u2 2)⟩,⟨(R u32 Z1206 32),Z4779,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1977,Z5760,Z1977,Z1977⟩,⟨Z2965,Z6704,Z2965,Z2965⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4041,Z7498,(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1430 32),Z5139,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2198,Z6032,Z2198,Z2198⟩,⟨Z3120,Z6992,Z3120,Z3120⟩⟩,⟨⟨Z736,Z4307,(R Z7760 u118 118),Z736⟩,⟨(R u96 Z1608 96),Z5330,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2387 112),(R Z6198 u74 74),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3388,(R Z7090 u118 118),Z3388,Z3388⟩⟩,⟨⟨(R Z985 u81 81),Z4581,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1821,Z5562,Z1821,Z1821⟩,⟨Z2646,Z6394,Z2646,Z2646⟩,⟨Z3572,(R Z7221 u74 74),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3642,(R Z7269 u74 74),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1023 68),Z4645,(R u68 Z1023 68),(R u68 Z1023 68)⟩,⟨(R u68 Z1859 68),Z5635,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2678,(R Z6448 u125 125),Z2678,Z2678⟩⟩,⟨⟨Z309,Z3849,Z7408,Z309⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z4904,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨(R Z2027 u119 119),Z5801,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨Z3005,(R Z6909 u74 74),Z3005,Z3005⟩⟩,⟨⟨(R Z591 u4 4),Z4139,(R Z7556 u125 125),(R Z591 u4 4)⟩,⟨(R u85 Z1500 85),Z5188,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R u48 Z2247 48),Z6094,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R (R Z3208 u118 118) u125 125),Z7025,(R (R Z3208 u118 118) u125 125),(R (R Z3208 u118 118) u125 125)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4383,Z7806,(R u48 (R u32 Z793 32) 48)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5388,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u112 Z2437 112),Z6262,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3436,Z7139,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u68 Z179 68),Z3672,Z7301,(R u68 Z179 68)⟩,⟨Z1112,Z4695,Z1112,Z1112⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),Z5692,(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,⟨(R Z2755 u50 50),Z6571,(R Z2755 u50 50),(R Z2755 u50 50)⟩⟩,⟨⟨(R Z349 u69 69),Z3866,Z7451,(R Z349 u69 69)⟩,⟨(R u89 Z1342 89),Z5046,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨(R u112 Z2067 112),Z5830,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3045,(R Z6931 u125 125),Z3045,Z3045⟩⟩,⟨⟨(R Z643 u9 9),Z4193,(R Z7604 u125 125),(R Z643 u9 9)⟩,⟨(R u96 Z1547 96),Z5253,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2285 112),Z6120,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7050 u74 74),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z921,Z4419,Z921,Z921⟩,⟨Z1757,Z5417,Z1757,Z1757⟩,⟨(R u112 Z2480 112),Z6316,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3489,(R (R Z7166 u118 118) u125 125),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3763,Z7329,(R u1 Z199 1)⟩,⟨(R u55 Z1167 55),Z4731,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨Z1954,Z5731,Z1954,Z1954⟩,⟨(R u55 Z2843 55),(R Z6628 u125 125),(R u55 Z2843 55),(R u55 Z2843 55)⟩⟩,⟨⟨Z471,Z3983,(R Z7478 u125 125),Z471⟩,⟨(R u89 Z1400 89),Z5083,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨Z2154,Z5863,Z2154,Z2154⟩,⟨Z3098,(R Z6954 u118 118),Z3098,Z3098⟩⟩,⟨⟨Z689,Z4243,(R Z7736 u118 118),Z689⟩,⟨(R u32 Z1580 32),Z5291,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2351 48),Z6162,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3328,Z7073,Z3328,Z3328⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z4509,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨Z1808,Z5537,Z1808,Z1808⟩,⟨(R u113 Z2557 113),Z6351,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3515,(R Z7196 u74 74),Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z286,Z3820,(R Z7383 u118 118),Z286⟩,⟨(R u32 Z1215 32),Z4822,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1990,Z5766,Z1990,Z1990⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z6884 u74 74),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z545,Z4051,Z7523,Z545⟩,⟨(R u96 Z1444 96),Z5146,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R Z2210 u41 41),Z6046,(R Z2210 u41 41),(R Z2210 u41 41)⟩,⟨(R Z3127 u57 57),Z6998,(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨Z740,Z4333,(R Z7768 u125 125),Z740⟩,⟨(R u96 Z1643 96),Z5337,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2404 48),(R (R Z6213 u74 74) u118 118),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3397,Z7097,Z3397,Z3397⟩⟩,⟨⟨Z990,Z4605,Z990,Z990⟩,⟨(R Z1840 u4 4),Z5571,(R Z1840 u4 4),(R Z1840 u4 4)⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z6399 u125 125),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3589,(R (R Z7226 u74 74) u125 125),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z3649,(R Z7280 u74 74),(R u65 Z125 65)⟩,⟨(R u68 Z1031 68),Z4665,(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨Z1865,Z5649,Z1865,Z1865⟩,⟨(R u49 Z2686 49),Z6536,(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨Z316,Z3854,Z7414,Z316⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z4932,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨(R u48 Z2035 48),Z5811,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z6915 u74 74),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R Z614 u74 74),Z4159,Z7564,(R Z614 u74 74)⟩,⟨Z1519,Z5192,Z1519,Z1519⟩,⟨(R u48 Z2254 48),(R Z6102 u74 74),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u55 Z3226 55),(R (R Z7030 u118 118) u125 125),(R u55 Z3226 55),(R u55 Z3226 55)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4391,(R (R Z7811 u118 118) u125 125),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1723,Z5394,Z1723,Z1723⟩,⟨(R u48 Z2465 48),(R Z6276 u118 118),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3443,(R Z7144 u125 125),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u68 Z183 68),Z3708,(R Z7306 u125 125),(R u68 Z183 68)⟩,⟨(R Z1119 u21 21),Z4705,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z1925,Z5704,Z1925,Z1925⟩,⟨(R u55 Z2789 55),(R Z6582 u118 118),(R u55 Z2789 55),(R u55 Z2789 55)⟩⟩,⟨⟨Z356,Z3870,(R Z7456 u118 118),Z356⟩,⟨Z1368,Z5059,Z1368,Z1368⟩,⟨(R u112 Z2074 112),Z5834,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z3049 u121 121),Z6937,(R Z3049 u121 121),(R Z3049 u121 121)⟩⟩,⟨⟨Z660,Z4205,Z7610,Z660⟩,⟨(R u96 Z1557 96),Z5265,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2295,Z6136,Z2295,Z2295⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7054,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z925,Z4443,Z925,Z925⟩,⟨(R Z1761 u97 97),Z5478,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u112 Z2484 112),Z6326,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3496,(R Z7173 u74 74),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3769,Z7354,(R u1 Z212 1)⟩,⟨(R u85 Z1177 85),Z4754,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z1963,Z5744,Z1963,Z1963⟩,⟨(R (R Z2887 u118 118) u119 119),(R Z6670 u125 125),(R (R Z2887 u118 118) u119 119),(R (R Z2887 u118 118) u119 119)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z3999,Z7486,(R (R Z483 u2 2) u9 9)⟩,⟨Z1411,Z5097,Z1411,Z1411⟩,⟨Z2162,Z5870,Z2162,Z2162⟩,⟨Z3104,Z6961,Z3104,Z3104⟩⟩,⟨⟨Z707,Z4251,Z7742,Z707⟩,⟨(R u96 Z1600 96),Z5303,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2363 48),(R Z6167 u125 125),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3337,Z7079,Z3337,Z3337⟩⟩,⟨⟨Z969,Z4535,Z969,Z969⟩,⟨(R Z1812 u97 97),Z5547,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u113 Z2604 113),Z6366,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3533,(R Z7202 u74 74),Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z290,Z3824,(R Z7389 u118 118),Z290⟩,⟨(R u32 Z1221 32),Z4848,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u55 Z1996 55),Z5776,(R u55 Z1996 55),(R u55 Z1996 55)⟩,⟨Z2986,Z6891,Z2986,Z2986⟩⟩,⟨⟨Z557,Z4091,Z7533,Z557⟩,⟨(R u96 Z1451 96),Z5160,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u105 Z2218 105),Z6051,(R u105 Z2218 105),(R u105 Z2218 105)⟩,⟨Z3163,Z7003,Z3163,Z3163⟩⟩,⟨⟨Z745,Z4343,Z7774,Z745⟩,⟨(R u96 Z1647 96),Z5359,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2408 48),(R Z6226 u74 74),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3415,(R Z7102 u118 118),Z3415,Z3415⟩⟩,⟨⟨Z1002,Z4615,Z1002,Z1002⟩,⟨Z1845,Z5582,Z1845,Z1845⟩,⟨Z2662,Z6414,Z2662,Z2662⟩,⟨Z3615,(R (R Z7252 u74 74) u118 118),Z3615,Z3615⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40049 ok40049)
