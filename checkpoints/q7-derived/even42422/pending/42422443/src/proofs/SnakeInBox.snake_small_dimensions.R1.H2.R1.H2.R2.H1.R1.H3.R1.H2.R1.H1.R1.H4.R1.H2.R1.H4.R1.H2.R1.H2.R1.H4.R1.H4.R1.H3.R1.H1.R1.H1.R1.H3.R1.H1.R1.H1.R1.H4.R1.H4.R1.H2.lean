import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1
import Mathlib
namespace Q7.Orbit012556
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
def fstPort (b : Bool) : Nat := if b then 0 else 26
def sndPort (b : Bool) : Nat := if b then 36 else 56
def common (b : Bool) : List Nat := if b then [4,32] else [24,58]
def exclL (b : Bool) : List Nat := if b then [1,2,8,16] else [10,18,27,30]
def exclR (b : Bool) : List Nat := if b then [37,38,44,52] else [40,48,57,60]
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
    (degree : ∀ p ∈ [0,26,36,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012556
namespace Q7.Orbit012556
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

end Q7.Orbit012556
namespace Cert012556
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
end Cert012556
namespace Cert012556
open Q7.Orbit012556
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,26,36,56]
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
  if b then [7,11,13,14,19,21,22,25,28,31,35,41,42,47,49,50,55,59,61,62]
  else [3,5,6,9,12,15,17,20,23,29,33,34,39,43,45,46,51,53,54,63]
def which (s t x : Nat) := if x = 4 ∨ x = 24 then s else t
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
end Cert012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 26 36 56 = [0,1,2,5,5,6] := by decide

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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,26,36,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012556
open Q7.Orbit012556 Cert012556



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
private def s23415 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9150287705672744402968) (lf 57349) (lf 57349)) (node (lf 8265006124671624773776) (lf 8707863076682223829000) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1695949) (lf 1071978764487606352) (lf 1695949) (lf 1695949)) (lf 2023655)) (node (node (lf 9887652997285959254020) (lf 9150395800859894513704) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 61027123601455) (lf 122055186694156) (lf 61027123601455) (lf 61027123601455)) (lf 14832853147) (lf 141303956250849)) (node (node (lf 1237015) (lf 98415418146824) (lf 1237015) (lf 1237015)) (node (lf 1466535) (lf 9445426601454356086804) (lf 1466535) (lf 1466535)) (lf 1876069) (lf 3473719)) (node (node (lf 10537361549) (lf 13288128563) (lf 10537361549) (lf 10537361549)) (node (lf 4228243487) (lf 8707655924293503942688) (lf 4228243487) (lf 4228243487)) (lf 13503584176538450182222) (lf 3187075))) (node (node (node (lf 1204359) (lf 1008923974476415000) (lf 1204359) (lf 1204359)) (node (lf 6912548903) (lf 9445372553860781031436) (lf 6912548903) (lf 6912548903)) (node (lf 5436465167) (lf 8781713150650979549278) (lf 5436465167) (lf 5436465167)) (lf 17114833147)) (node (node (lf 96217938927759) (lf 131956429127724) (lf 96217938927759) (lf 96217938927759)) (node (lf 16040583343) (lf 8781316789903305113614) (lf 16040583343) (lf 16040583343)) (lf 123709890928797) (lf 3178761)) (node (node (lf 18143619751945) (lf 135799081926668) (lf 18143619751945) (lf 18143619751945)) (node (lf 8120639513) (lf 108861583835156) (lf 8120639513) (lf 8120639513)) (lf 16040911015) (lf 3375433)) (node (node (lf 52229017165851) (lf 140749501890640) (lf 52229017165851) (lf 52229017165851)) (node (lf 11806492703664705568800) (lf 8781650066171335786528) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 9372026984762097385646) (lf 1116985074618228776))) (node (node (node (lf 1105927) (lf 6862972507520915324956) (lf 1105927) (lf 1105927)) (node (lf 12416589993) (lf 8781343810401557757964) (lf 12416589993) (lf 12416589993)) (lf 14430150867) (lf 141304224653533)) (node (node (lf 97317584773257) (lf 131956429242426) (lf 97317584773257) (lf 97317584773257)) (node (lf 132504104607919) (lf 8191147080333092323342) (lf 132504104607919) (lf 132504104607919)) (lf 140202833862875) (lf 3227925)) (node (node (lf 828746454143238280) (lf 891811142442729492) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12819325083) (lf 87971265249306) (lf 12819325083) (lf 12819325083)) (lf 136355549855912) (lf 3178845)) (node (node (lf 87421577519247) (lf 78074452492296) (lf 87421577519247) (lf 87421577519247)) (node (lf 141300197695649) (lf 130853695766576) (lf 141300197695649) (lf 141300197695649)) (lf 2007219) (lf 711654512695427100))) (node (node (node (lf 1122313) (lf 1008898686111252510) (lf 1122313) (lf 1122313)) (node (lf 7315267629) (lf 8781442889593360089100) (lf 7315267629) (lf 7315267629)) (lf 12618104422856248672278) (lf 140204578824415)) (node (node (lf 46730922074131) (lf 139654084690046) (lf 46730922074131) (lf 46730922074131)) (node (lf 1466531) (lf 122055320911886) (lf 1466531) (lf 1466531)) (lf 9371954918370892693662) (lf 3326241)) (node (node (lf 18143888236557) (lf 1071941381091909658) (lf 18143888236557) (lf 18143888236557)) (node (lf 12148121757) (lf 990876586591518746) (lf 12148121757) (lf 12148121757)) (lf 68726792478821) (lf 3342701)) (node (node (lf 1297071879269629980) (lf 8707583853505326350344) (lf 1297071879269629980) (lf 1297071879269629980)) (node (lf 126458200178887) (lf 130855172161606) (lf 126458200178887) (lf 126458200178887)) (lf 16712114405) (lf 126458870759526)))) (node (node (node (node (lf 548869) (lf 6346436649659320827928) (lf 548869) (lf 548869)) (node (lf 1368227) (lf 9445804897225986129928) (lf 1368227) (lf 1368227)) (node (lf 1925327) (lf 122060555403356) (lf 1925327) (lf 1925327)) (lf 1693419988264583224)) (node (node (lf 774704907479523460) (lf 9371783751342576058408) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 11142328850567594819598) (lf 8191345237617185357836) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 14698569883) (lf 9482770506747171569856)) (node (node (lf 10268893331) (lf 990890333439754248) (lf 10268893331) (lf 10268893331)) (node (lf 2023615) (lf 87970862596116) (lf 2023615) (lf 2023615)) (lf 1876195) (lf 3391803)) (node (node (lf 10805813397) (lf 999907980940656710) (lf 10805813397) (lf 10805813397)) (node (lf 12953575583) (lf 8781541979780278698016) (lf 12953575583) (lf 12953575583)) (lf 110621361574202983892762670) (lf 3359103))) (node (node (node (lf 872488965) (lf 1135030261601239064) (lf 872488965) (lf 872488965)) (node (lf 11342766243) (lf 666609716033650700) (lf 11342766243) (lf 11342766243)) (lf 7449862223) (lf 17114816731)) (node (node (lf 927837190414786694) (lf 8412553062806469427246) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 8781505959783715618958) (lf 8707556835206096961550) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 8265136760400524181660) (lf 3244301)) (node (node (lf 10330428900450345598996) (lf 16577036300) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 16711622837) (lf 9932767252) (lf 16711622837) (lf 16711622837)) (lf 16175128805) (lf 3244363)) (node (node (lf 86440483642843358226989070) (lf 16577691740) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 12953575601) (lf 8117459201921619902512) (lf 12953575601) (lf 12953575601)) (lf 16175194289) (lf 16107962379))) (node (node (node (lf 2617368583) (lf 7822257242551085383708) (lf 2617368583) (lf 2617368583)) (node (lf 11745468579) (lf 87970325725196) (lf 11745468579) (lf 11745468579)) (lf 14430134419) (lf 16980549853)) (node (node (lf 792721505079378056) (lf 1080981571198697536) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 7084346957107568115856) (lf 108861181181966) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 140202833862863) (lf 3162395)) (node (node (lf 85232590831888008332066826) (lf 990890334245060628) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 16845856923) (lf 792718202181648410) (lf 16845856923) (lf 16845856923)) (lf 7315742819) (lf 3162463)) (node (node (lf 122606218043535) (lf 8191020976244990836744) (lf 122606218043535) (lf 122606218043535)) (node (lf 680003) (lf 8781641067768174051376) (lf 680003) (lf 680003)) (lf 2056403) (lf 1134992877669023772))) (node (node (node (lf 684626317392527492) (lf 6862999530218191224862) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11879686285) (lf 8117459182130410602508) (lf 11879686285) (lf 11879686285)) (lf 122609976533143) (lf 9445881521099733975230)) (node (node (lf 83418980732527781374738436) (lf 1144046262183510118) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11363716797751741530132) (lf 8707854072781503954958) (lf 11363716797751741530132) (lf 11363716797751741530132)) (lf 141302345490593) (lf 3178801)) (node (node (lf 51129237069837) (lf 135801497845808) (lf 51129237069837) (lf 51129237069837)) (node (lf 1135012671697354908) (lf 120956614574106) (lf 1135012671697354908) (lf 1135012671697354908)) (lf 1639378441399517228) (lf 3309935)) (node (node (lf 88521357598865) (lf 108860778528776) (lf 88521357598865) (lf 88521357598865)) (node (lf 1035945575865442438) (lf 8707863110767084290118) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 16980549845) (lf 131956831551590)))) (node (node (node (node (lf 548871) (lf 9297915701458217795608) (lf 548871) (lf 548871)) (node (lf 6778429475) (lf 6493893502061884063756) (lf 6778429475) (lf 6778429475)) (node (lf 1941709) (lf 130856782774366) (lf 1941709) (lf 1941709)) (lf 17249018041)) (node (node (lf 918828892453707908) (lf 9371810772940340330536) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 16040468655) (lf 8781650055176219508748) (lf 16040468655) (lf 16040468655)) (lf 1567320846287716436) (lf 3162371)) (node (node (lf 10671546515) (lf 806222408020246540) (lf 10671546515) (lf 10671546515)) (node (lf 1515577) (lf 8781370836397368541204) (lf 1515577) (lf 1515577)) (lf 2007269) (lf 3350935)) (node (node (lf 14832378013) (lf 2023504) (lf 14832378013) (lf 14832378013)) (node (lf 17114325179) (lf 1153009474127659040) (lf 17114325179) (lf 17114325179)) (lf 140203907735759) (lf 3539327))) (node (node (node (lf 106501) (lf 6862900449926877265948) (lf 106501) (lf 106501)) (node (lf 11745419427) (lf 8781316788803793485836) (lf 11745419427) (lf 11745419427)) (lf 16040714439) (lf 68727732019293)) (node (node (lf 88520417992845) (lf 1008908583192444980) (lf 88520417992845) (lf 88520417992845)) (node (lf 35737416622121) (lf 87970459942926) (lf 35737416622121) (lf 35737416622121)) (lf 9298167940976408625308) (lf 3162383)) (node (node (lf 84122774184073) (lf 1112485874513608718) (lf 84122774184073) (lf 84122774184073)) (node (lf 12416524441) (lf 1071938082557263892) (lf 12416524441) (lf 12416524441)) (lf 16175128745) (lf 3178833)) (node (node (lf 88521357615247) (lf 1153057309057876060) (lf 88521357615247) (lf 88521357615247)) (node (lf 141300197744801) (lf 11811815472) (lf 141300197744801) (lf 141300197744801)) (lf 141303419347121) (lf 131956831207491))) (node (node (node (lf 11208302727) (lf 1008911880116764700) (lf 11208302727) (lf 11208302727)) (node (lf 15772016803) (lf 8781370831999322030092) (lf 15772016803) (lf 15772016803)) (lf 14832804051) (lf 70927023726687)) (node (node (lf 5570207763) (lf 1144037463540351040) (lf 5570207763) (lf 5570207763)) (node (lf 8855301943827363070096) (lf 8781541969884674048014) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 140202699612319) (lf 3326235)) (node (node (lf 120409073901723) (lf 891811142845382682) (lf 120409073901723) (lf 120409073901723)) (node (lf 12953542813) (lf 8707655920994969059354) (lf 12953542813) (lf 12953542813)) (lf 16846266603) (lf 3514795)) (node (node (lf 8191210140627843104918) (lf 7305604282303086018568) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 14228750468) (lf 990900775847329862) (lf 14228750468) (lf 14228750468)) (lf 9224480056518695862450) (lf 131952939237420))) (node (node (node (lf 756688309946753156) (lf 1008923974879068190) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 15906218125) (lf 9445624755439914237964) (lf 15906218125) (lf 15906218125)) (lf 1108007568553853078) (lf 70927023841401)) (node (node (lf 117108257235077) (lf 98418102820912) (lf 117108257235077) (lf 117108257235077)) (node (lf 516153) (lf 9445804900524521013262) (lf 516153) (lf 516153)) (lf 1153045214564941984) (lf 3375413)) (node (node (lf 51129237020685) (lf 1112510066051481648) (lf 51129237020685) (lf 51129237020685)) (node (lf 1564735) (lf 8191345245313766752282) (lf 1564735) (lf 1564735)) (lf 9298240007368016167116) (lf 3539315)) (node (node (lf 88521223381137) (lf 1062924286098538504) (lf 88521223381137) (lf 88521223381137)) (node (lf 22012362760) (lf 14898937936) (lf 22012362760) (lf 22012362760)) (lf 16443416757) (lf 1135043455203901560)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008905282778464280) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10773348927599370633250) (lf 8117206980551277395980) (lf 10773348927599370633250) (lf 10773348927599370633250)) (node (lf 15906480269) (lf 140753461313646) (lf 15906480269) (lf 15906480269)) (lf 8389615675)) (node (node (lf 9961593105863866925062) (lf 1144037461929738280) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 131403519221903) (lf 6493920524759159963662) (lf 131403519221903) (lf 131403519221903)) (lf 1567320846287667228) (lf 3449251)) (node (node (lf 14429642887) (lf 891789696731340812) (lf 14429642887) (lf 14429642887)) (node (lf 8120639541) (lf 8117360107336654782484) (lf 8120639541) (lf 8120639541)) (lf 13208400238163494748198) (lf 3506497)) (node (node (lf 14832345229) (lf 135804584968272) (lf 14832345229) (lf 14832345229)) (node (lf 1581121) (lf 130852622024736) (lf 1581121) (lf 1581121)) (lf 9372026984762366017742) (lf 131951999082526))) (node (node (node (lf 1122437) (lf 6862945485923151052828) (lf 1122437) (lf 1122437)) (node (lf 1384489) (lf 693631313797922828) (lf 1384489) (lf 1384489)) (lf 16040714383) (lf 17249050875)) (node (node (lf 97317584773263) (lf 1117015864970772532) (lf 97317584773263) (lf 97317584773263)) (node (lf 1369129474381430828) (lf 7305703364793423233038) (lf 1369129474381430828) (lf 1369129474381430828)) (lf 12913288357382577635406) (lf 3293455)) (node (node (lf 101715094446217) (lf 12013649934) (lf 101715094446217) (lf 101715094446217)) (node (lf 1414197357364863026) (lf 130851816718356) (lf 1414197357364863026) (lf 1414197357364863026)) (lf 16711983273) (lf 3342673)) (node (node (lf 122606352326807) (lf 8117197971152999383048) (lf 122606352326807) (lf 122606352326807)) (node (lf 17248559281) (lf 1071953475720052784) (lf 17248559281) (lf 17248559281)) (lf 111830139851395718072385586) (lf 756688309945958424))) (node (node (node (lf 13355835527) (lf 131956428996636) (lf 13355835527) (lf 13355835527)) (node (lf 128655344107682) (lf 96766418878476) (lf 128655344107682) (lf 128655344107682)) (lf 16443416725) (lf 141304358985951)) (node (node (lf 14161191059) (lf 1144046261109768278) (lf 14161191059) (lf 14161191059)) (node (lf 417827) (lf 1062927584633421838) (lf 417827) (lf 417827)) (lf 9371954918371161194702) (lf 3490079)) (node (node (lf 981886983818403986) (lf 12013748250) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 16980074669) (lf 8191246166121964421146) (lf 16980074669) (lf 16980074669)) (lf 1958123) (lf 3178861)) (node (node (lf 18144022470681) (lf 8707556831907562078216) (lf 18144022470681) (lf 18144022470681)) (node (lf 1630279) (lf 1153030364848586822) (lf 1630279) (lf 1630279)) (lf 8121131061) (lf 1135012668878323776))) (node (node (node (lf 1155085) (lf 1008901985317273640) (lf 1155085) (lf 1155085)) (node (lf 15906218125) (lf 1062926485121794060) (lf 15906218125) (lf 15906218125)) (lf 6376087579) (lf 141304359002353)) (node (node (lf 7822230220957885309074) (lf 806229004821676040) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1564857) (lf 693635711844433940) (lf 1564857) (lf 1564857)) (lf 15504023779) (lf 3506485)) (node (node (lf 10805813403) (lf 108857020432435) (lf 10805813403) (lf 10805813403)) (node (lf 8523358271) (lf 7305703374689027883040) (lf 8523358271) (lf 8523358271)) (lf 9298226494919463764140) (lf 3424633)) (node (node (lf 123705863905425) (lf 129751499767816) (lf 123705863905425) (lf 123705863905425)) (node (lf 745539) (lf 999920069864292432) (lf 745539) (lf 745539)) (lf 974951) (lf 6198808653873847435288))))) (node (node (node (node (node (lf 90117) (lf 9297861658262689251352) (lf 90117) (lf 90117)) (node (lf 8265006124671490523280) (lf 8781650052977196253192) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 1794253) (lf 1071986461069115472) (lf 1794253) (lf 1794253)) (lf 2023639)) (node (node (lf 95118293082253) (lf 7084387486198430908456) (lf 95118293082253) (lf 95118293082253)) (node (lf 61026184060943) (lf 129751768203276) (lf 61026184060943) (lf 61026184060943)) (lf 14967070931) (lf 141303956250817)) (node (node (lf 2080579607) (lf 74774777298952) (lf 2080579607) (lf 2080579607)) (node (lf 1466519) (lf 6493974571253223391252) (lf 1466519) (lf 1466519)) (lf 7315693667) (lf 3506487)) (node (node (lf 121506572230797) (lf 13289021510) (lf 121506572230797) (lf 121506572230797)) (node (lf 8523341871) (lf 8781442900588476366880) (lf 8523341871) (lf 8523341871)) (lf 13503516619794991923246) (lf 3219847))) (node (node (node (lf 1335431) (lf 1026943870544150552) (lf 1335431) (lf 1335431)) (node (lf 3154436131) (lf 5682263784414951669772) (lf 3154436131) (lf 3154436131)) (lf 6375989319) (lf 16980599019)) (node (node (lf 113810124972175) (lf 1144037462198173740) (lf 113810124972175) (lf 113810124972175)) (node (lf 16040452239) (lf 7305604285601620901902) (lf 16040452239) (lf 16040452239)) (lf 139103322218701) (lf 3227913)) (node (node (lf 31337759285257) (lf 9395658764) (lf 31337759285257) (lf 31337759285257)) (node (lf 12953526453) (lf 8117459186528457113620) (lf 12953526453) (lf 12953526453)) (lf 15503777959) (lf 3490121)) (node (node (lf 52229017165839) (lf 14764703795) (lf 52229017165839) (lf 52229017165839)) (node (lf 11806492703664705503264) (lf 8781713116566119088160) (lf 11806492703664705503264) (lf 11806492703664705503264)) (lf 9372022478413690945710) (lf 864785690951942188))) (node (node (node (lf 1006706695) (lf 1008901984511967260) (lf 1006706695) (lf 1006706695)) (node (lf 11879653513) (lf 9445426597056309575692) (lf 11879653513) (lf 11879653513)) (lf 14698586323) (lf 17249050861)) (node (node (lf 720655664502898824) (lf 1117015865373425722) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 132503030849681) (lf 8707655914397899292686) (lf 132503030849681) (lf 132503030849681)) (lf 123710025195679) (lf 3375385)) (node (node (lf 828750302635278472) (lf 1112497969544347668) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 16845889723) (lf 8117288053041151606810) (lf 16845889723) (lf 16845889723)) (lf 136355549839528) (lf 3195229)) (node (node (lf 105014032031887) (lf 8707502788712033533960) (lf 105014032031887) (lf 105014032031887)) (node (lf 141300197630113) (lf 140749300564016) (lf 141300197630113) (lf 141300197630113)) (lf 2023651) (lf 774704907478728732))) (node (node (node (lf 2751668233) (lf 1008900885134540830) (lf 2751668233) (lf 2751668233)) (node (lf 59926672416781) (lf 9445525676248111906828) (lf 59926672416781) (lf 59926672416781)) (lf 12618104422856248573974) (lf 140203773386943)) (node (node (lf 29139004497941) (lf 1135043460572610680) (lf 29139004497941) (lf 29139004497941)) (node (lf 1466515) (lf 129751902421006) (lf 1466515) (lf 1466515)) (lf 9371950412022486253726) (lf 3227941)) (node (node (lf 51129505521691) (lf 98417028759584) (lf 51129505521691) (lf 51129505521691)) (node (lf 16980025517) (lf 999883785980477466) (lf 16980025517) (lf 16980025517)) (lf 68726792478765) (lf 3162479)) (node (node (lf 1297071879269629976) (lf 8781370829800298774536) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 117661570228358) (lf 140750776959046) (lf 117661570228358) (lf 117661570228358)) (lf 16712114389) (lf 16107962512)))) (node (node (node (node (lf 90119) (lf 7084306412609045069848) (lf 90119) (lf 90119)) (node (lf 1859747) (lf 5460875833932270125068) (lf 1859747) (lf 1859747)) (node (lf 1925339) (lf 129757136912476) (lf 1925339) (lf 1925339)) (lf 1693423836756623416)) (node (node (lf 918820095555379332) (lf 1008911880922071080) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 11879702695) (lf 8707854071681992327180) (lf 11879702695) (lf 11879702695)) (lf 16846119067) (lf 9482770506746634698944)) (node (node (lf 10671562903) (lf 999897532694511624) (lf 10671562903) (lf 10671562903)) (node (lf 1368215) (lf 8117288049742616723476) (lf 1368215) (lf 1368215)) (lf 15906676963) (lf 3440955)) (node (node (lf 121506840682645) (lf 655411) (lf 121506840682645) (lf 121506840682645)) (node (lf 17114341567) (lf 10738073632) (lf 17114341567) (lf 17114341567)) (lf 140203907735787) (lf 3383707))) (node (node (node (lf 1409359877) (lf 1144037460855996440) (lf 1409359877) (lf 1409359877)) (node (lf 11745435815) (lf 81373255860236) (lf 11745435815) (lf 11745435815)) (lf 6375989263) (lf 17114816699)) (node (node (lf 927837191354318991) (lf 9150422825756193669166) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 1450033) (lf 8781343811501069385742) (lf 1450033) (lf 1450033)) (lf 9298167940976811344028) (lf 3260685)) (node (node (lf 10330428900450345598984) (lf 999897532962947084) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 12953526441) (lf 990873288056635412) (lf 12953526441) (lf 12953526441)) (lf 16711999717) (lf 3260747)) (node (node (lf 86441664369572614550798358) (lf 15839158380) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12953575585) (lf 8191246178216592326704) (lf 12953575585) (lf 12953575585)) (lf 141303419363505) (lf 16107962435))) (node (node (node (lf 4764852231) (lf 1008908581581832220) (lf 4764852231) (lf 4764852231)) (node (lf 12550791341) (lf 8117288045344570212364) (lf 12550791341) (lf 12550791341)) (lf 981902380739747986) (lf 16980484317)) (node (node (lf 792721505079361672) (lf 131956429291584) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 8855301943827497320616) (lf 8117459183229922230286) (lf 8855301943827497320616) (lf 8855301943827497320616)) (lf 123710025097375) (lf 3195163)) (node (node (lf 85232590957989897477251082) (lf 1071955127537877012) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12819325083) (lf 96767358402586) (lf 12819325083) (lf 12819325083)) (lf 8255283307) (lf 3277151)) (node (node (lf 122608365592719) (lf 8707529810309797806088) (lf 122608365592719) (lf 122608365592719)) (node (lf 811075) (lf 8707863098672456384560) (lf 811075) (lf 811075)) (lf 2056371) (lf 123155906691102))) (node (node (node (lf 756683911430455428) (lf 1008905283181117470) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 15906250925) (lf 8191246158425383026700) (lf 15906250925) (lf 15906250925)) (lf 1108007568553951430) (lf 9445881518900173848766)) (node (node (lf 83418980840616371454885892) (lf 1135043461646352504) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12416622741) (lf 8781641049076476379150) (lf 12416622741) (lf 12416622741)) (lf 141302345474209) (lf 3211569)) (node (node (lf 18143888187405) (lf 12013928496) (lf 18143888187405) (lf 18143888187405)) (node (lf 1135012671697289372) (lf 122056126218266) (lf 1135012671697289372) (lf 1135012671697289372)) (lf 13429788191944845590572) (lf 3342703)) (node (node (lf 123705863954585) (lf 8117459179931387346952) (lf 123705863954585) (lf 123705863954585)) (node (lf 5436399625) (lf 8781650087062056714310) (lf 5436399625) (lf 5436399625)) (lf 16980549813) (lf 136355549151352)))) (node (node (node (node (lf 286739) (lf 1008900884731887640) (lf 286739) (lf 286739)) (node (lf 3557138473) (lf 7305550241306580729868) (lf 3557138473) (lf 3557138473)) (node (lf 1679501) (lf 140752387571806) (lf 1679501) (lf 1679501)) (lf 1153058410315284664)) (node (node (lf 1171471) (lf 131956429094952) (lf 1171471) (lf 1171471)) (node (lf 97318524477583) (lf 9445732841830971326476) (lf 97318524477583) (lf 97318524477583)) (lf 1567303803656110108) (lf 3195139)) (node (node (lf 14429642899) (lf 1112467182681440268) (lf 14429642899) (lf 14429642899)) (node (lf 4362543157) (lf 7305703368091958116372) (lf 4362543157) (lf 4362543157)) (lf 16443613413) (lf 3375425)) (node (node (lf 10537312397) (lf 120958292295760) (lf 10537312397) (lf 10537312397)) (node (lf 12819226783) (lf 120957017227296) (lf 12819226783) (lf 12819226783)) (lf 140203907735727) (lf 15033565251))) (node (node (node (lf 172037) (lf 7895918118056491204636) (lf 172037) (lf 172037)) (node (lf 15503515811) (lf 5903651734897633214476) (lf 15503515811) (lf 15503515811)) (lf 13893165199) (lf 70926889492573)) (node (node (lf 97316511015053) (lf 9150422829054728552500) (lf 97316511015053) (lf 97316511015053)) (node (lf 35737416605737) (lf 8707583856803861233678) (lf 35737416605737) (lf 35737416605737)) (lf 1826911) (lf 3211535)) (node (node (lf 88520954929289) (lf 891811142040076302) (lf 88520954929289) (lf 88520954929289)) (node (lf 16711622825) (lf 1153002877057892372) (lf 16711622825) (lf 16711622825)) (lf 16711999657) (lf 3211601)) (node (node (lf 105014166282395) (lf 5239505895649074839560) (lf 105014166282395) (lf 105014166282395)) (node (lf 12953526449) (lf 990888681219424304) (lf 12953526449) (lf 12953526449)) (lf 17248952497) (lf 136355548954691))) (node (node (node (lf 13355786375) (lf 1008922875233206300) (lf 13355786375) (lf 13355786375)) (node (lf 102266259734690) (lf 9445453618654073847820) (lf 102266259734690) (lf 102266259734690)) (lf 14295916693) (lf 115457138711704186634747966)) (node (node (lf 1812127763) (lf 1117024661869101120) (lf 1812127763) (lf 1812127763)) (node (lf 1466419) (lf 9445624756539425865742) (lf 1466419) (lf 1466419)) (lf 140202699579599) (lf 3440925)) (node (node (lf 837756402579759250) (lf 891797396601225242) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12550840477) (lf 8781442897289941483546) (lf 12550840477) (lf 12550840477)) (lf 1941739) (lf 3359079)) (node (node (lf 8191210140627843104910) (lf 84671522357256) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 15302492292) (lf 999907975236288582) (lf 15302492292) (lf 15302492292)) (lf 2007157) (lf 131953476108340))) (node (node (node (lf 106507) (lf 131956429013022) (lf 106507) (lf 106507)) (node (lf 11879686285) (lf 9395896332) (lf 11879686285) (lf 11879686285)) (lf 1794139) (lf 70927023841345)) (node (node (lf 117110136316053) (lf 16576544819) (lf 117110136316053) (lf 117110136316053)) (node (lf 466967) (lf 5903651739295679725588) (lf 466967) (lf 466967)) (lf 140752589668512) (lf 3391797)) (node (node (lf 10478164982626875818004) (lf 999897535378866224) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 4362592315) (lf 8707854079378573721626) (lf 4362592315) (lf 4362592315)) (lf 9298240007368016167084) (lf 3252619)) (node (node (lf 123705863938201) (lf 1071931485487497224) (lf 123705863938201) (lf 123705863938201)) (node (lf 745551) (lf 15838576720) (lf 745551) (lf 745551)) (lf 2023543) (lf 1144050654458658936)))) (node (node (node (node (lf 1106053) (lf 1008908581313396760) (lf 1106053) (lf 1106053)) (node (lf 10773348923201055637508) (lf 8190993956846249820172) (lf 10773348923201055637508) (lf 10773348923201055637508)) (node (lf 5436465223) (lf 8707863122861712195676) (lf 5436465223) (lf 5436465223)) (lf 8523833435)) (node (node (lf 9961593105864873598986) (lf 9372062974519473537064) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 11745419407) (lf 666610815545278478) (lf 11745419407) (lf 11745419407)) (lf 123709890978005) (lf 3514795)) (node (node (lf 7895918115861830975622) (lf 891811141905858572) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4362543145) (lf 8191147083631627206676) (lf 4362543145) (lf 4362543145)) (lf 16040911075) (lf 3522881)) (node (node (lf 8117288054694580748428) (lf 135805524607056) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 70922862469153) (lf 8707854082677108604960) (lf 70922862469153) (lf 70922862469153)) (lf 9372026984762366017710) (lf 864783491727163403))) (node (node (node (lf 10000375941) (lf 7084306414808068325404) (lf 10000375941) (lf 10000375941)) (node (lf 3288670217) (lf 84671790792716) (lf 3288670217) (lf 3288670217)) (lf 1071978770998018190) (lf 16980599005)) (node (node (lf 88520417976457) (lf 1135030263480287284) (lf 88520417976457) (lf 88520417976457)) (node (lf 1369129474381414440) (lf 792711605111881742) (lf 1369129474381414440) (lf 1369129474381414440)) (lf 12913148743045081579550) (lf 3326223)) (node (node (lf 101715631349897) (lf 16577052686) (lf 101715631349897) (lf 101715631349897)) (node (lf 11585104751532957909018) (lf 8707854076080038838292) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 16712081577) (lf 3342675)) (node (node (lf 105014166282383) (lf 8190984947447971807240) (lf 105014166282383) (lf 105014166282383)) (node (lf 17248559265) (lf 120958090969136) (lf 17248559265) (lf 17248559265)) (lf 2023669) (lf 774702708455473176))) (node (node (node (lf 13355901063) (lf 1117015863360159772) (lf 13355901063) (lf 13355901063)) (node (lf 128655344124066) (lf 8117360102938608271372) (lf 128655344124066) (lf 128655344124066)) (lf 1098999269653364884) (lf 141304358887647)) (node (node (lf 14161240211) (lf 1135032465456332900) (lf 14161240211) (lf 14161240211)) (node (lf 417811) (lf 1071934784022380558) (lf 417811) (lf 417811)) (lf 8265145767599913156766) (lf 3178785)) (node (node (lf 981886983952621714) (lf 16577151002) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12953493677) (lf 8707755000186771390490) (lf 12953493677) (lf 12953493677)) (lf 1925347) (lf 3195245)) (node (node (lf 35736342749213) (lf 8781343808202534502408) (lf 35736342749213) (lf 35736342749213)) (node (lf 6912925767) (lf 120959567364166) (lf 6912925767) (lf 6912925767)) (lf 8389566565) (lf 1144019868133081152))) (node (node (node (lf 1206980094170578948) (lf 6862999535715749363752) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1433647) (lf 1071933684510752780) (lf 1433647) (lf 1433647)) (lf 14967087323) (lf 141304358904001)) (node (node (lf 7822230218758660702340) (lf 806241099449761800) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1515687) (lf 84672327663636) (lf 1515687) (lf 1515687)) (lf 15772459235) (lf 3359031)) (node (node (lf 121506840682651) (lf 108863664291910) (lf 121506840682651) (lf 121506840682651)) (node (lf 4228341807) (lf 792721500716531744) (lf 4228341807) (lf 4228341807)) (lf 9298240007367613317292) (lf 3449251)) (node (node (lf 123708011454609) (lf 130851011411976) (lf 123708011454609) (lf 123708011454609)) (node (lf 876611) (lf 1062970465587003472) (lf 876611) (lf 876611)) (lf 974935) (lf 6641530511643681980440))))) (node (node (node (node (node (lf 155653) (lf 1008893188150378520) (lf 155653) (lf 155653)) (node (lf 1335331) (lf 8781713103371979554824) (lf 1335331) (lf 1335331)) (node (lf 1925325) (lf 1153051255569743952) (lf 1925325) (lf 1925325)) (lf 1693423836756623476)) (node (node (lf 112710479126669) (lf 1008908582387138600) (lf 112710479126669) (lf 112710479126669)) (node (lf 61026049777679) (lf 130851279847436) (lf 61026049777679) (lf 61026049777679)) (lf 16846151899) (lf 141303419248833)) (node (node (lf 5838675991) (lf 12013600776) (lf 5838675991) (lf 5838675991)) (node (lf 1564839) (lf 7305631310497920057364) (lf 1564839) (lf 1564839)) (lf 7852630117) (lf 3522871)) (node (node (lf 14832345243) (lf 13288529990) (lf 14832345243) (lf 14832345243)) (node (lf 8523341855) (lf 891800692518862880) (lf 8523341855) (lf 8523341855)) (lf 13503584176538449985582) (lf 3391869))) (node (node (node (lf 1335443) (lf 131956428963864) (lf 1335443) (lf 1335443)) (node (lf 3154436103) (lf 5903624713299868942348) (lf 3154436103) (lf 3154436103)) (lf 7449731143) (lf 16980599003)) (node (node (lf 783713206245908614) (lf 1008905284254859310) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 131403384938639) (lf 693632413309550606) (lf 131403384938639) (lf 131403384938639)) (lf 139103053717661) (lf 3178765)) (node (node (lf 84626873552489231146975240) (lf 12013633548) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 12416622761) (lf 8781541973183208931348) (lf 12416622761) (lf 12416622761)) (lf 131407143526567) (lf 3162443)) (node (node (lf 17044242358287) (lf 14765416540) (lf 17044242358287) (lf 17044242358287)) (node (lf 96718788228421268019740704) (lf 891809488611885104) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 16175194349) (lf 131953072824366))) (node (node (node (lf 4764803079) (lf 6862999529118679597084) (lf 4764803079) (lf 4764803079)) (node (lf 12416524425) (lf 6493974566855176880140) (lf 12416524425) (lf 12416524425)) (lf 14295916691) (lf 17249050845)) (node (node (lf 792713258540826760) (lf 9150620990736868098106) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 97318390276241) (lf 8781442890692871716878) (lf 97318390276241) (lf 97318390276241)) (lf 140202833862871) (lf 3408153)) (node (node (lf 828750302635262088) (lf 98416223453204) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1532059) (lf 8707583863400931000346) (lf 1532059) (lf 1532059)) (lf 1925227) (lf 3277149)) (node (node (lf 122606218076303) (lf 5903624711100845686792) (lf 122606218076303) (lf 122606218076303)) (node (lf 9445602264933327044768) (lf 8191345257408394657840) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 2023635) (lf 864776900026302492))) (node (node (node (lf 9740061028098481635332) (lf 1080958479172468766) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 7315234829) (lf 891789697402585100) (lf 7315234829) (lf 7315234829)) (lf 122609976631495) (lf 9445881521099734106334)) (node (node (lf 46732801155093) (lf 1144050659827368056) (lf 46732801155093) (lf 46732801155093)) (node (lf 1482805) (lf 130851414065166) (lf 1482805) (lf 1482805)) (lf 141302345490653) (lf 3309861)) (node (node (lf 15944730714125) (lf 12013797408) (lf 15944730714125) (lf 15944730714125)) (node (lf 864793395117523100) (lf 1071941381092147226) (lf 864793395117523100) (lf 864793395117523100)) (lf 1639378441399517284) (lf 3211631)) (node (node (lf 1297071879269613592) (lf 792708306576998408) (lf 1297071879269613592) (lf 1297071879269613592)) (node (lf 126457663250566) (lf 8191345269503022563398) (lf 126457663250566) (lf 126457663250566)) (lf 16712114357) (lf 138553498665084)))) (node (node (node (node (lf 155655) (lf 1008898685708599320) (lf 155655) (lf 155655)) (node (lf 3557105699) (lf 5682236762817187397644) (lf 3557105699) (lf 3557105699)) (node (lf 128657491869900) (lf 130856648556636) (lf 128657491869900) (lf 128657491869900)) (lf 17249018101)) (node (node (lf 918828891648401540) (lf 9150449844055423057960) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12819243183) (lf 8781641047976964751372) (lf 12819243183) (lf 12819243183)) (lf 9224371956933029675162) (lf 9482770504547611443392)) (node (node (lf 10268893319) (lf 1112518859460280328) (lf 10268893319) (lf 10268893319)) (node (lf 2023575) (lf 8191075026037589147668) (lf 2023575) (lf 2023575)) (lf 16443613413) (lf 3506491)) (node (node (lf 10805813389) (lf 1466448) (lf 10805813389) (lf 10805813389)) (node (lf 12819325103) (lf 990879885126402080) (lf 12819325103) (lf 12819325103)) (lf 132507192090799) (lf 3408255))) (node (node (node (lf 73733) (lf 1135039057694261272) (lf 73733) (lf 73733)) (node (lf 11342766215) (lf 8117234002149041668108) (lf 11342766215) (lf 11342766215)) (lf 7449731087) (lf 9372081034554964132026)) (node (node (lf 927837191354310790) (lf 1008911881324724270) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 26941189365801) (lf 6493974567954688507918) (lf 26941189365801) (lf 26941189365801)) (lf 9298167940976811278492) (lf 3293453)) (node (node (lf 10330428900450345582600) (lf 1071955127001006092) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 12953526425) (lf 999880487445594132) (lf 12953526425) (lf 12953526425)) (lf 15504023721) (lf 3293515)) (node (node (lf 86441664369572614550765582) (lf 16577822828) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 106115691323553) (lf 8707755012281399296048) (lf 106115691323553) (lf 106115691323553)) (lf 17248952557) (lf 138553498501131))) (node (node (node (lf 9597689991) (lf 8486340029205837201436) (lf 9597689991) (lf 9597689991)) (node (lf 12550774947) (lf 8191075021639542636556) (lf 12550774947) (lf 12550774947)) (lf 1744981) (lf 9445872513900345131228)) (node (node (lf 1204243) (lf 1117015865776078912) (lf 1204243) (lf 1204243)) (node (lf 8855301943827497320592) (lf 8191246159524894654478) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 140202833862815) (lf 3244315)) (node (node (lf 85232590957988797898440714) (lf 806241100657721370) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 16845856923) (lf 8117360110635189665818) (lf 16845856923) (lf 16845856923)) (lf 16040960235) (lf 3318163)) (node (node (lf 7010483411371519295630) (lf 9445399573259522048008) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 15369674957) (lf 8781650074967428808752) (lf 15369674957) (lf 15369674957)) (lf 1859795) (lf 123156577779752))) (node (node (node (lf 756688309476966532) (lf 1008908581716049950) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1417357) (lf 8707754992490189996044) (lf 1417357) (lf 1417357)) (lf 1108007568553951382) (lf 9408965512754617893054)) (node (node (lf 117108257235091) (lf 1144050660901109880) (lf 117108257235091) (lf 117108257235091)) (node (lf 16443154581) (lf 8781650056275731136526) (lf 16443154581) (lf 16443154581)) (lf 140752589668572) (lf 3309873)) (node (node (lf 51129505521685) (lf 16577331248) (lf 51129505521685) (lf 51129505521685)) (node (lf 1135009372759752860) (lf 129752707727386) (lf 1135009372759752860) (lf 1135009372759752860)) (lf 1639378441399468076) (lf 3482023)) (node (node (lf 106113677910161) (lf 8191246156226359771144) (lf 106113677910161) (lf 106113677910161)) (node (lf 180325276237832) (lf 8781713137456840015942) (lf 180325276237832) (lf 180325276237832)) (lf 16443547861) (lf 138554572406908)))) (node (node (node (node (lf 548883) (lf 1080958478769815576) (lf 548883) (lf 548883)) (node (lf 6778429481) (lf 639588118269378572) (lf 6778429481) (lf 6778429481)) (node (lf 15906611405) (lf 130857722298476) (lf 15906611405) (lf 15906611405)) (lf 2056315)) (node (node (lf 9961448981879698046982) (lf 1117015864165466152) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 105015240155279) (lf 8781713105571002810380) (lf 105015240155279) (lf 105015240155279)) (lf 1567320846287716380) (lf 3227907)) (node (node (lf 10671546503) (lf 806229005090111500) (lf 10671546503) (lf 10671546503)) (node (lf 3825639465) (lf 792714903646765076) (lf 3825639465) (lf 3825639465)) (lf 1892455) (lf 3408193)) (node (node (lf 121506572181645) (lf 135804450734160) (lf 121506572181645) (lf 121506572181645)) (node (lf 17114325167) (lf 122056528871456) (lf 17114325167) (lf 17114325167)) (lf 140203773452463) (lf 16107307019))) (node (node (node (lf 9463472261) (lf 1008893188418813980) (lf 9463472261) (lf 9463472261)) (node (lf 15503515783) (lf 6493947545257412608012) (lf 15503515783) (lf 15503515783)) (lf 16040845519) (lf 14020102025499227619420)) (node (node (lf 88520417992841) (lf 1035951071677956148) (lf 88520417992841) (lf 88520417992841)) (node (lf 11215908654132681343016) (lf 8781370833098833657870) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 69825364451359) (lf 3244303)) (node (node (lf 88520954912905) (lf 98415820800014) (lf 88520954912905) (lf 88520954912905)) (node (lf 16711622809) (lf 120956211920916) (lf 16711622809) (lf 16711622809)) (lf 16712081637) (lf 3260753)) (node (node (lf 122606352326811) (lf 5903588682303826657288) (lf 122606352326811) (lf 122606352326811)) (node (lf 12953526433) (lf 999895880608383024) (lf 12953526433) (lf 12953526433)) (lf 1153054011731837104) (lf 702645114417414168))) (node (node (node (lf 10134610055) (lf 8486466129995403804700) (lf 10134610055) (lf 10134610055)) (node (lf 128654538801314) (lf 7305703363693911605260) (lf 128654538801314) (lf 128654538801314)) (lf 16443482325) (lf 115457138711704186634616894)) (node (node (lf 10134659219) (lf 1135039060378615872) (lf 10134659219) (lf 10134659219)) (node (lf 434227) (lf 9530114062) (lf 434227) (lf 434227)) (lf 140202699579551) (lf 3490077)) (node (node (lf 981871590655615122) (lf 98416626106394) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 16980074677) (lf 891797393983979546) (lf 16980074677) (lf 16980074677)) (lf 16040943843) (lf 3424615)) (node (node (lf 8191210140627843072142) (lf 8117261021547782684680) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 15302557828) (lf 1062958370958999622) (lf 15302557828) (lf 15302557828)) (lf 8389599349) (lf 131953878761530))) (node (node (node (lf 122891) (lf 1135030262003892254) (lf 122891) (lf 122891)) (node (lf 15906250925) (lf 990868890010124300) (lf 15906250925) (lf 15906250925)) (lf 6376104027) (lf 70927023808577)) (node (node (lf 6641530511650192507012) (lf 806221308240166920) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 93696104730989123072213014) (lf 6493947549655459119124) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 140752589652128) (lf 3424565)) (node (node (lf 10478164982626875817996) (lf 1062947930162167856) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 4362592303) (lf 8707863086577828479002) (lf 4362592303) (lf 4362592303)) (lf 8855504637150434525356) (lf 3375481)) (node (node (lf 106113677893777) (lf 120955406614536) (lf 106113677893777) (lf 106113677893777)) (node (lf 876623) (lf 15972810832) (lf 876623) (lf 876623)) (lf 991351) (lf 1144052853481914492)))) (node (node (node (node (lf 1204357) (lf 9150422813661565763608) (lf 1204357) (lf 1204357)) (node (lf 10773348927599370633220) (lf 8707502790911056789516) (lf 10773348927599370633220) (lf 10773348927599370633220)) (node (lf 6376005711) (lf 8781650099156684619868) (lf 6376005711) (lf 6376005711)) (lf 8523833403)) (node (node (lf 87420906365063) (lf 9372080988917983051816) (lf 87420906365063) (lf 87420906365063)) (node (lf 16040452263) (lf 81373390077966) (lf 16040452263) (lf 16040452263)) (lf 121510733455517) (lf 3547567)) (node (node (lf 1253401) (lf 1112497969007476748) (lf 1253401) (lf 1253401)) (node (lf 4362543129) (lf 8707655917696434176020) (lf 4362543129) (lf 4362543129)) (lf 15504007367) (lf 3547567)) (node (node (lf 1302559) (lf 130853897093200) (lf 1302559) (lf 1302559)) (node (lf 11806208975238511067168) (lf 8781641058972081029152) (lf 11806208975238511067168) (lf 11806208975238511067168)) (lf 8855513644349823500462) (lf 864783491928686632))) (node (node (node (lf 1155205) (lf 1008898685977034780) (lf 1155205) (lf 1155205)) (node (lf 11879653543) (lf 8117261023746805940236) (lf 11879653543) (lf 11879653543)) (lf 22549241934) (lf 141304224719069)) (node (node (lf 97316510998665) (lf 8412670162993851039802) (lf 97316510998665) (lf 97316510998665)) (node (lf 97318524493969) (lf 96766553096206) (lf 97318524493969) (lf 97318524493969)) (lf 12913288357382577569822) (lf 3178773)) (node (node (lf 720660063086346376) (lf 1112519959374577678) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1414197357163462682) (lf 8781641052375011262484) (lf 1414197357163462682) (lf 1414197357163462682)) (lf 131956832239784) (lf 3359063)) (node (node (lf 122606352326799) (lf 8707493781512778776584) (lf 122606352326799) (lf 122606352326799)) (node (lf 106115288670369) (lf 122057602613296) (lf 106115288670369) (lf 106115288670369)) (lf 2056437) (lf 123155504037912))) (node (node (node (lf 13356032135) (lf 1135030261869674524) (lf 13356032135) (lf 13356032135)) (node (lf 1417261) (lf 8191147079233580695564) (lf 1417261) (lf 1417261)) (lf 1761367) (lf 141304358887615)) (node (node (lf 7748434236364146507923) (lf 136355549806712) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1482931) (lf 1152999578523009038) (lf 1482931) (lf 1482931)) (lf 9371954918371161194654) (lf 3211553)) (node (node (lf 1286173) (lf 1112510064575086618) (lf 1286173) (lf 1286173)) (node (lf 12953428125) (lf 8781541976481743814682) (lf 12953428125) (lf 12953428125)) (lf 2056427) (lf 3260781)) (node (node (lf 35736342749209) (lf 87970057289736) (lf 35736342749209) (lf 35736342749209)) (node (lf 98531217821735768159698950) (lf 122059079008326) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 8389566517) (lf 123159664787542))) (node (node (node (lf 1206988890263601156) (lf 7084360464600666636328) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 26941189316623) (lf 1152998479011381260) (lf 26941189316623) (lf 26941189316623)) (lf 14832853203) (lf 141304224751857)) (node (node (lf 7822230220957683957892) (lf 891811141637423112) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1515671) (lf 8117261028144852451348) (lf 1515671) (lf 1515671)) (lf 15369789603) (lf 3408183)) (node (node (lf 10537361557) (lf 108859637760070) (lf 10537361557) (lf 10537361557)) (node (lf 4228341791) (lf 96767761055776) (lf 4228341791) (lf 4228341791)) (lf 1957999) (lf 3506553)) (node (node (lf 7084274890716363292816) (lf 140746616209416) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 876635) (lf 1071977664975962192) (lf 876635) (lf 876635)) (lf 2040055) (lf 7895909108658213191704))))) (node (node (node (node (node (lf 286725) (lf 1080950782188306456) (lf 286725) (lf 286725)) (node (lf 319523) (lf 9445795890026731372552) (lf 319523) (lf 319523)) (node (lf 1794255) (lf 1153052355081388112) (lf 1794255) (lf 1794255)) (lf 13872528070710259515448)) (node (node (lf 112711552868493) (lf 9150422822457658785832) (lf 112711552868493) (lf 112711552868493)) (node (lf 61027123585039) (lf 140746884644876) (lf 61027123585039) (lf 61027123585039)) (lf 14967070875) (lf 9482770506747171700928)) (node (node (lf 5838725143) (lf 16577003528) (lf 5838725143) (lf 5838725143)) (node (lf 1564823) (lf 720657309608706068) (lf 1564823) (lf 1564823)) (lf 15906676963) (lf 3359035)) (node (node (lf 88521223348365) (lf 16577511494) (lf 88521223348365) (lf 88521223348365)) (node (lf 12953575599) (lf 108862389141536) (lf 12953575599) (lf 12953575599)) (lf 13503584176538181550126) (lf 3416479))) (node (node (node (lf 89070240841860) (lf 1117015863091724312) (lf 89070240841860) (lf 89070240841860)) (node (lf 6912598055) (lf 7305577262904345001996) (lf 6912598055) (lf 6912598055)) (lf 5302181903) (lf 17114816747)) (node (node (lf 927828394321764486) (lf 1008908582789791790) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 131404458745999) (lf 84671925010446) (lf 131404458745999) (lf 131404458745999)) (lf 9298167940976811344076) (lf 3195149)) (node (node (lf 10330320810210796666888) (lf 9396215820) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 12416622745) (lf 9445624759837960749076) (lf 12416622745) (lf 12416622745)) (lf 9076870067985174806694) (lf 3195211)) (node (node (lf 52228882915343) (lf 14764925020) (lf 52228882915343) (lf 52228882915343)) (node (lf 11806492703664302850080) (lf 108863462883376) (lf 11806492703664302850080) (lf 11806492703664302850080)) (lf 17248952559) (lf 131954280783936))) (node (node (node (lf 1543626759) (lf 1008905283046899740) (lf 1543626759) (lf 1543626759)) (node (lf 828759099802173576) (lf 720652911562194956) (lf 828759099802173576) (lf 828759099802173576)) (lf 14698602707) (lf 16980549869)) (node (node (lf 792721505079378060) (lf 9298276008120105762874) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 132504104607889) (lf 891790796914212878) (lf 132504104607889) (lf 132504104607889)) (lf 123710025162911) (lf 3490073)) (node (node (lf 32437673631771) (lf 12013699092) (lf 32437673631771) (lf 32437673631771)) (node (lf 2056379) (lf 7305703371390492999706) (lf 2056379) (lf 2056379)) (lf 7449976939) (lf 3342685)) (node (node (lf 122608365592731) (lf 81372987424776) (lf 122608365592731) (lf 122608365592731)) (node (lf 581699) (lf 8707854091473201627184) (lf 581699) (lf 581699)) (lf 2056419) (lf 131951865495580))) (node (node (node (lf 92918464454789) (lf 1008901984646184990) (lf 92918464454789) (lf 92918464454789)) (node (lf 1450157) (lf 108861046964236) (lf 1450157) (lf 1450157)) (lf 118211661586583) (lf 9445881521099734106302)) (node (node (lf 83417800140907063963435012) (lf 1144052858850623612) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 7852171285) (lf 140747018862606) (lf 7852171285) (lf 7852171285)) (lf 123710025212065) (lf 3457327)) (node (node (lf 51129237069845) (lf 98418102501424) (lf 51129237069845) (lf 51129237069845)) (node (lf 1135012671697354924) (lf 1153006175592775706) (lf 1135012671697354924) (lf 1135012671697354924)) (lf 1639370194860933164) (lf 3285391)) (node (node (lf 88521357631633) (lf 96766150443016) (lf 88521357631633) (lf 88521357631633)) (node (lf 126458200121478) (lf 8781641079862801956934) (lf 126458200121478) (lf 126458200121478)) (lf 16980549861) (lf 131956697333860)))) (node (node (node (node (lf 286727) (lf 9150341748868272947224) (lf 286727) (lf 286727)) (node (lf 3557138467) (lf 5903597691702104670220) (lf 3557138467) (lf 3557138467)) (node (lf 1810637) (lf 129757271130206) (lf 1810637) (lf 1810637)) (lf 16712114361)) (node (node (lf 918828892453732493) (lf 9298023796645367906344) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 11879702671) (lf 8707863078881247084556) (lf 11879702671) (lf 11879702671)) (lf 1810525) (lf 9482761497348356702400)) (node (node (lf 14429659287) (lf 1071955126732570632) (lf 14429659287) (lf 14429659287)) (node (lf 9076653869361316282518) (lf 8707583860102396117012) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 1941733) (lf 3522875)) (node (node (lf 121506840682637) (lf 974928) (lf 121506840682637) (lf 121506840682637)) (node (lf 12819325087) (lf 1062937480238071840) (lf 12819325087) (lf 12819325087)) (lf 140203907735783) (lf 3441023))) (node (node (node (lf 1409392645) (lf 6641539521041959993372) (lf 1409392645) (lf 1409392645)) (node (lf 15503532199) (lf 8707529812508821061644) (lf 15503532199) (lf 15503532199)) (lf 14966972615) (lf 2072701)) (node (node (lf 79724190736521) (lf 131956429144110) (lf 79724190736521) (lf 79724190736521)) (node (lf 35737416622125) (lf 7305631307199385174030) (lf 35737416622125) (lf 35737416622125)) (lf 9298154428528259072156) (lf 3326221)) (node (node (lf 88520954929301) (lf 806241099852414990) (lf 88520954929301) (lf 88520954929301)) (node (lf 16711688377) (lf 1062930883168305172) (lf 16711688377) (lf 16711688377)) (lf 16712081639) (lf 3342667)) (node (node (lf 88521357615255) (lf 15973376110) (lf 88521357615255) (lf 88521357615255)) (node (lf 141300197744817) (lf 8781541988576371720240) (lf 141300197744817) (lf 141300197744817)) (lf 16175177905) (lf 138553498501187))) (node (node (node (lf 10134560903) (lf 9150422815860589019164) (lf 10134560903) (lf 10134560903)) (node (lf 12550791331) (lf 8707583855704349605900) (lf 12550791331) (lf 12550791331)) (lf 51132995624981) (lf 2089087)) (node (node (lf 1812111379) (lf 1135030264285593664) (lf 1812111379) (lf 1812111379)) (node (lf 8855301943827497287824) (lf 8707754993589701623822) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 140202699612375) (lf 3277083)) (node (node (lf 85232590957989897410068490) (lf 891797393312735258) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12953542829) (lf 8191147086930162090010) (lf 12953542829) (lf 12953542829)) (lf 15906726115) (lf 3342687)) (node (node (lf 8191075032088930599054) (lf 5903651732698609958920) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 15302557900) (lf 13288210502) (lf 15302557900) (lf 15302557900)) (lf 1728691) (lf 123156846215212))) (node (node (node (lf 756688309946753158) (lf 9150422816960100646942) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 1941677) (lf 8781541968785162420236) (lf 1941677) (lf 1941677)) (lf 1108003719927611542) (lf 2105473)) (node (node (lf 117108525703317) (lf 1144052859924365436) (lf 117108525703317) (lf 117108525703317)) (node (lf 1098979476296319124) (lf 8781713106670514438158) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 123709958095008) (lf 3326257)) (node (node (lf 51129505521677) (lf 990890336124108848) (lf 51129505521677) (lf 51129505521677)) (node (lf 1135012671294636188) (lf 130852219371546) (lf 1135012671294636188) (lf 1135012671294636188)) (lf 132507057627309) (lf 3391859)) (node (node (lf 123705863954577) (lf 9127460872) (lf 123705863954577) (lf 123705863954577)) (node (lf 22012280840) (lf 14764703824) (lf 22012280840) (lf 22012280840)) (lf 16443547829) (lf 139654084034686)))) (node (node (node (node (lf 548899) (lf 6862999526919656341528) (lf 548899) (lf 548899)) (node (lf 10773132750418941853700) (lf 78074720927756) (lf 10773132750418941853700) (lf 10773132750418941853700)) (node (lf 14832738445) (lf 140753327095916) (lf 14832738445) (lf 14832738445)) (lf 8523849851)) (node (node (lf 9961593097067773902854) (lf 1135030262674980904) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 131404458762415) (lf 5682263785514463297550) (lf 131404458762415) (lf 131404458762415)) (lf 12839492372788973043740) (lf 3260675)) (node (node (lf 14429708439) (lf 806241099718197260) (lf 14429708439) (lf 14429708439)) (node (lf 3825639449) (lf 96766955749396) (lf 3825639449) (lf 3825639449)) (lf 13208400242012121219110) (lf 3440961)) (node (node (lf 14832345237) (lf 122057803939920) (lf 14832345237) (lf 14832345237)) (node (lf 17114325151) (lf 129753110380576) (lf 17114325151) (lf 17114325151)) (lf 140203773255855) (lf 16107307075))) (node (node (node (lf 10000343173) (lf 6641584557038233780252) (lf 10000343173) (lf 10000343173)) (node (lf 8486285992611741450374) (lf 7305604284502109274124) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 14966972559) (lf 141304224768221)) (node (node (lf 97316511015049) (lf 131956429193268) (lf 97316511015049) (lf 97316511015049)) (node (lf 1369121227842879528) (lf 9445453619753585475598) (lf 1369121227842879528) (lf 1369121227842879528)) (lf 69825364418591) (lf 3260687)) (node (node (lf 101715631349909) (lf 135799216144398) (lf 101715631349909) (lf 101715631349909)) (node (lf 1531963) (lf 129752305074196) (lf 1531963) (lf 1531963)) (lf 16175112361) (lf 3293521)) (node (node (lf 88521357582479) (lf 76974940848136) (lf 88521357582479) (lf 88521357582479)) (node (lf 12953460897) (lf 1062946276331094064) (lf 12953460897) (lf 12953460897)) (lf 958547) (lf 711652313672171544))) (node (node (node (lf 11208351879) (lf 1035951070067343388) (lf 11208351879) (lf 11208351879)) (node (lf 128655344124076) (lf 792710505600253964) (lf 128655344124076) (lf 128655344124076)) (lf 14832803989) (lf 141304358985967)) (node (node (lf 10403094675) (lf 1144046259633373248) (lf 10403094675) (lf 10403094675)) (node (lf 483379) (lf 990869989521752078) (lf 483379) (lf 483379)) (lf 140202699514015) (lf 3440927)) (node (node (lf 981886983952629915) (lf 135800021450778) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12550774941) (lf 108861986488346) (lf 12550774941) (lf 12550774941)) (lf 16846282987) (lf 3457383)) (node (node (lf 1318945) (lf 8191047997842755108872) (lf 1318945) (lf 1318945)) (node (lf 125358554316932) (lf 1071965570347958342) (lf 125358554316932) (lf 125358554316932)) (lf 8121131109) (lf 1116998270368809024))) (node (node (node (lf 221195) (lf 1135039058096914462) (lf 221195) (lf 221195)) (node (lf 130304007577741) (lf 999876089399083020) (lf 130304007577741) (lf 130304007577741)) (lf 6241869851) (lf 70926889590849)) (node (node (lf 7822122132367603810436) (lf 806225706286743560) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1515699) (lf 7305604288900155785236) (lf 1515699) (lf 1515699)) (lf 6913040483) (lf 3473717)) (node (node (lf 88521223397525) (lf 1071955129416925232) (lf 88521223397525) (lf 88521223397525)) (node (lf 4362592287) (lf 8781713113267584204826) (lf 4362592287) (lf 4362592287)) (lf 9298240007368015970476) (lf 3408249)) (node (node (lf 106113677861009) (lf 122054918258696) (lf 106113677861009) (lf 106113677861009)) (node (lf 647179) (lf 17180917840) (lf 647179) (lf 647179)) (lf 1040503) (lf 5829873772398985314328)))) (node (node (node (node (lf 1335429) (lf 1080969473886257176) (lf 1335429) (lf 1335429)) (node (lf 3154452519) (lf 8781289767206029213708) (lf 3154452519) (lf 3154452519)) (node (lf 7449747535) (lf 8781713149551467921500) (lf 7449747535) (lf 7449747535)) (lf 8255266875)) (node (node (lf 96216999387271) (lf 1008923975818592300) (lf 96216999387271) (lf 96216999387271)) (node (lf 12819226767) (lf 8707529813608332689422) (lf 12819226767) (lf 12819226767)) (lf 123709890928845) (lf 3383707)) (node (node (lf 13745439023113) (lf 98415686582284) (lf 13745439023113) (lf 13745439023113)) (node (lf 8120705081) (lf 891794095449096212) (lf 8120705081) (lf 8120705081)) (lf 16040911047) (lf 3162439)) (node (node (lf 18144022454287) (lf 135805658841168) (lf 18144022454287) (lf 18144022454287)) (node (lf 11806492703664705568816) (lf 8707863089876363362336) (lf 11806492703664705568816) (lf 11806492703664705568816)) (lf 9372026984762365821102) (lf 1116985074618007563))) (node (node (node (lf 1220741) (lf 9150341751067296202780) (lf 1220741) (lf 1220741)) (node (lf 11342766217) (lf 8707556834106585333772) (lf 11342766217) (lf 11342766217)) (lf 102157552558725185994768402) (lf 17249050869)) (node (node (lf 97317584773261) (lf 1035951072080609338) (lf 97317584773261) (lf 97317584773261)) (node (lf 106114751783057) (lf 8117360104038119899150) (lf 106114751783057) (lf 106114751783057)) (lf 12913288357382309134366) (lf 3195157)) (node (node (lf 828750302635278484) (lf 806241100255068180) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1564859) (lf 7305631313796454940698) (lf 1564859) (lf 1564859)) (lf 136354878750888) (lf 3490135)) (node (node (lf 122608365609119) (lf 8781280757807751200776) (lf 122608365609119) (lf 122608365609119)) (node (lf 141300197695665) (lf 129754184122416) (lf 141300197695665) (lf 141300197695665)) (lf 2007251) (lf 131951597060120))) (node (node (node (lf 7305658333200028598407) (lf 1144037461124431900) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 3288702989) (lf 8707655913298387664908) (lf 3288702989) (lf 3288702989)) (lf 52232641470535) (lf 141304358756543)) (node (node (lf 1220629) (lf 138554573062268) (lf 1220629) (lf 1220629)) (node (lf 1532083) (lf 120955809267726) (lf 1532083) (lf 1532083)) (lf 9371954918371161129118) (lf 3277089)) (node (node (lf 18143888236565) (lf 1062947928685772826) (lf 18143888236565) (lf 18143888236565)) (node (lf 16980123821) (lf 10335420442) (lf 16980123821) (lf 16980123821)) (lf 1941613) (lf 3309933)) (node (node (lf 1297054836638056472) (lf 8117288043145546956808) (lf 1297054836638056472) (lf 1297054836638056472)) (node (lf 127008023044231) (lf 129755660517446) (lf 127008023044231) (lf 127008023044231)) (lf 7852564533) (lf 131955757809750))) (node (node (node (lf 1206988891270258698) (lf 1008905283852206120) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 61026184060967) (lf 120955675049996) (lf 61026184060967) (lf 61026184060967)) (lf 16846135515) (lf 141304224686273)) (node (node (lf 7822230220957885309060) (lf 74772159815688) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1564851) (lf 8707556838504631844884) (lf 1564851) (lf 1564851)) (lf 1053968771944571042) (lf 3424567)) (node (node (lf 121506572230805) (lf 135802974240838) (lf 121506572230805) (lf 121506572230805)) (node (lf 8523341883) (lf 8117360113933724549152) (lf 8523341883) (lf 8523341883)) (lf 69826438324271) (lf 3539321)) (node (node (lf 8265006124671624773784) (lf 8707854069482969071624) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 12175328519692063621130) (lf 1153042459476590672) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 2089207) (lf 1008892088638734360))))))
set_option maxRecDepth 524288 in
private def p23415 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a4e34980188d2b1a5400c46918d22006261dc42700ea30ea69bc03907a5328e2248ca2988717fc62146658bfe1992336c5ff0cd9199e2ff86668cd717fc33540dd85c60372309c5fd0c25149e3008526988310c46204c258c063092235c60308d511b6301846c88e3180c2384c4b887234da3b3c0b900b210cc625474b8ece1d2a647c07302ca033c64780809a9f00941268158980311fc6004769835e0c3a149c293061d1d363a687689a9b142428885d09a9719442c24cb3886e11ec2738cb29a9308340734d47877a35060278d409a8b0eb414b82ce9a8709a40474d3d817634f26a0c051061d34fe2a3858498df103c05f8c6e9a7b105c0c78035011534ee2078c6e91db05ec4764071848601be037801b00e134e62ac829104a934de02b82a5015134d60e0830e980311f42e84bd397a6108c2128c0099fb0914187470585ea1c7438246cb8f061b2a3a1c55b19f91b7636e87429a67150c2a084f90a4d1836306868e9a63121c0e28d308d4f1e0c3534d3182aa34be01080a69a5b18a43344c5f98be0aea695c29f061d34a61518c2a8b1b16340554d278546156412a446f8c0611ba3aac77b0ea934962ac82568ddf1c443774d2388821742690c5a70c221a1a3b7c76f0b7133be32d8cee9a0b0a8c2ac8d048db31d4436c4d179a2e174268fc10b06613476678873299b7071466d475b8eb61e0c3994d19881e346235fc7830d7d346668c84a69a3711542288d089a3311542288d0a8d831dcc3604d178ab6103268ac55d1a27156c2e846c98d921e0436d4d11809a02bc0544d0f854633b264fc47b193d34360268035015e01aa370c7110dc1342e684840c9917180c6454d098aae15542e84d07837a330a682c25b004602b2681c2b903c209ec0ce80ac97a72fac5eb842917a52fae20f841d17d5340619b825899ff121c0ab4cfd8416096a661c4e9198516362c6840c9923196c2cf43f787ee0fcc6484cfb826a01a267cc01d02b133de226849699eb121c0ad46af8e221aba679c0230151195e2d386570b3d1b7e3b386de99e31e0c3a14cef8b4e33b62ac859e99d715642064ce38dd6338a674c47b09bd339e02680ca99cb11ec32d84e509bd338e11d82ba99c3013405a80a699bf00a46694cdd8ab2096a66dc0d719b3121c0aa4cd7805201f266ac6ed0e6d334e1fa83c099a3180c2ff84e2999f100c20084d98c0617fc26c4ccd8b521672665c0b9053202a265cc1bd197133261a28156998f058465580cf191d1b3e3b386ce998b16ac2cf4cc38cb6137a31fc03900d918e631c863f0ba1330611d82b6878332f403e43b187620f041874cbf85c60b840134cbd985e15a265dc13b00d132e615180ac996f0a8c05446ed8e9a1bb265ac1b102a932ce0de84da996308bc18783e507ce08a42178027089211b2657c245027201b2656c03f081e115c1e84c53882a314a655c073005e05ac03d433180d601a4198813e995306dc0dd830e994f00bc0408c2f0acd1d7e3a6875e89c3104c04844dd89c2101c26e4ca58b22162c2064ca3822611b237dc5ff07221bea334c5ff0cd11ac635887810d413286522816916fd327e27384ac8e5f1cbc1ff4c818d5e1c4439c46a38ee61a8a3c4cc810f1132763598c9b8f061d6a63dcc7b05d132661c5867b0789325e0b78b4c86770b5c0a3833a992b0b5c19d478b8f161e22649c479034e0522648c0cf0291323e0a48c8d98661a92645c44108dd32263a487810e611bd63bd86f4990f039417447078f161c1a34cc6f506721a6438549cf82d2273a283c5070ba1074e0e982e8990b0e241e24c83872a16722f5c5eb05dd0ba616a82e899031e2c3ba4c7f8e2e1de63bd8778860f1a6c3be41d38de61dda0e7c1cf060e074a519c16714651db60ef871b8d4e1b763c186dc8d3b1a7438d47578eda1d5a63ec6c3025131ee38a86f38f0e1bca37dc62b0cd11a7e34f86fb05e91d4e3c5875295e705bc5794b0b8c4217422f7c5ef05dd046e08d830e8d8f05a40b08b0a8d371a6c3634c7985be17fc31585d085df0b741774c7786f631d630c83388e7b1e2c39e4c438c42199a476c48102a923ae301810f088211b21d2c375074a0bd46218712828b16f42e4845a827b051417e813c91a7234c475867311d931ce0da8c7181ae0552637c18f18db00f40454c6b830e0efe01d808a875f0efc1d7830e88c717ec2314c69882e00ec0ca808a985300f46144c67807a104c0464c6598ca0c1c33546e78eda1b9a0a1c10f028531962ff846d0b921992631c03104be01f4630c2b718bf1a9c3c186ea98bb029c054806b00d2045c1c98331045d316e148859c98b31aac3a2c7670e89315e22185d098ab179c2e84c538aa61032628c13501e91b963a686e48683120c2e841b3868206cc0a94c4f85060262626c48708191b8e01886e300fb01cc03e409980ea0262625c28f01513126011801f188f090c0354c45865a0f1238fc7810e3d310e3c586fa9883008c61fc51f07c930f609081de9877012c04c4c398d4a30de3c086b0986b04cc1874c338f021b22618c6cb0f061aca617c75f0e9a1ab2371c21b0d521dcc371433985ae0ce2616c4350b4108be300822f061d30ae21c80ac9853104c1e941418662043c2378c25028210bc613c05307c93096087846c9847090411e830e873f0c4c1cf451789ee145a302c5f50c09) (q (ReplayFast.packedGroup 6 0x31ca2bac57b0aea188c6ea4e698a1e35722d2c50f0b49399e21b81bd014d39960de82009cc715442a7845508a21742730c75f0acd397e35d87389b3f033c6cf4e5d833e025a72dc65b09b9190632084a69cb3320403d4e57886e136a617c0290ace30bc03e4e5588ee1c926a9c1bd1aa5394e017807c9ca337842e846e9986e1ba227ec4fd09f2009c1f383e5085e328a727c42b0346026a726c523061d392e21783e49c9330dc71e4e47804201b2722c48703a9390e35d872e9ba315646e84dc188323702720c1c9014d38ae2428e2a9c7f121424185068e07159c3af87029c7b012c21380969c770a0c04d4bd38866014c1f28bd307c5386e01a8e1a989f10b4627408b882e060c04546078632181a71cc27b04ad38de25684a90bd2188c2e84e0b819e382a71ac62b0722199a3f0c38f02b11f763ee83db0fc138ce220845a9c63122c24485069c3300f42098e189c5f36c46fc8e2d8d761d1a715c55d081938a63a686b89c4f09a40644e2580860fda68fcd1f00d1388e0cf8d569c43060c70f4e198166386270fc2690121387601e84131c3702f470cc2690119367e03b83c70096067c3498d9e9c2f10542ba4e158a8e159a67ec23f19f9362623b8e0b18663622709c47b18a534ae21487008527029c14980a8854b0a94153830e85370a6c6954e118392072c187429387260a4a707c44908dd05fe0bf80d702b1036606c844b88ca112a706c11d03bd382e0d08e0988f205226a4cd490d21381e02a8057061d34d60e18d349c0b375c2064e038d92077a6d1c477033e368c0a44e01819a03a26ffc59f0a52168a6fec65b09e937ee02e830e9bf310ac6fc43f7833e0fdc04b4df98346025a6fbc04b084e067c0b08df5812e30e403d4df3819a056a626c559189937b620c8dec9be3143c6144def84aa007c0484ded84e202426f5c52307cd37a612f807c9bcf082c27f4211842203aa07fc5e501fd37960d387829bc710442878d3680e30304038428b851609526f0c0f50be203da6efc44508b5377634f812b8d8604aa670c1bd086e33826edc0b50872312c6548ce09bb302d40268cb7887232da665c4391995375e2a88dd58a9e17426e9c0cf02ca1dc26e8c2a304b5373e208840c9b9b10ac6a846b19b021ac40324dc38856370a07fc3290c2503e607f801d01f1372e2a9826b04a937260d880ac9b8f12242e842cf8172354c14c8c4b037606dc6548c23077a0b3a6e2c1651b41370e0d380969b57154c1358daa9b8309c40464dbf987230ea6d4c0391b5115c620a86410ae136f635986a700fd02fe05f827784ee319a6ddc01b07a536e635280808a1b02a40f380ac8a0f14342834757880210242ba46ff8eae1bfa6dbc44108d936062168d809b6b1b3c1ff45a58a9a16942ba4db388ee05326d8c475092530d609d8c349b5f1abc03d4dad8822144c2bc85e907ad36ae20885af0a1e15d26d4c05300d1369e0678167029104560888115004d369661b80969b471b3c35b80969b43033c0a44d9f8d66025a6cec62f0ad5366e319856c9b33147c1f04d97840a3372626c4351899365628083d29b27140422683d69b23014c0134d8f88161dea6c6c6330ad1362e47583e29a03033c23b80750d9a09ec04c86b30d961a4c6b082051a011b3612a8257040a0cdc34a86cd029936263a084929b0f02fc6c14d85882631b26c1c26918cd36060218c4e9aff1c7400d83d49afb05dc6384d7b8182090c1674d798b46137428a8d7788ba0f726bac407051e02aa6b9c43300b235c613d80ac9adf11dc0a54d6d88a61742387c70f0f2135ae0b8802f0101117e01f83d6889f007c12a443f890e1dea068c44f08be034421f4d69824601926b3c03900a601aa6b1cc3308ee358c0a44d65986611dc0a68d63802a1c026b0c4771a8f033c0a643ad875a351a6afc02900f53576207803f08ae0f5a6adc4310a3e16726acc4790f05355e02180969aab098c66b412f825e04dc1874d5381720a6421c80aa842308443484d5180860262698c43300b202b2687c521046d341e03e8001013134161418c3a99cb069c3b88cc7801a025a661c54705061612657c0590e39329e2198059014d324e0218c8f8d4a30dc04c4c65881e34da62ec337187f10e46824beb851e02b25e9c04d18b91e1e03b8cc68f0b01cc6534141888205023c1c02f191d163621c858c8caf155c32b4781806e32ba3bdc43519851dce21c8d068ee301dc64946c782ca1b1a3b7c5ff18c9145e2fc85168a3317e428c44618bf61182305c5f50c15181e2fa86068c1317d430446558bee1952329c5f70ca50f761e383dc867b0b5c19e414f80ee053a0a6c0770299052e03b814a829301dc0a4409b80ea026a04ac0750129025e03a8096873f0dcc1cf407b80e601ea03fc07300fd020603980808e931d245e947638872343a3a8c4371a611d2620d8bea8e3b10c461f4711886a3392387c71d0e1d1bf63bd86fc8da31c4436846bb8e221aea392c7830e491a4e3c186928e7f1d4439f47238ea21c8a36ac7510da91cee3c3876e8e5b1e1c3c247098f0e1c2234ac7730d291c063c087008d231e04348472b8f021d8a394c7810e9116e63b885b8887f1cec21f43ff8e560ffa393c72907fd1c9639383fe8e071cb41ff47018e4a0ffa17ac70305e91bfe38082f48dfb1bfc17a46978dfa0bd200cc6970031) (ReplayFast.packedGroup 6 0xfda6d1c1631b45359603b8d649ac701dc6b14d078842341a775c1691dd5379623c8de4829b05940a64d8982c63622068c3c701a1050630181409d9f13a478d46c380561b0a688c0371a210436275810c9d9b0dfc791451b8ab6146a158c4eb0561350e20b8d4288cf0c642334e8786fe3a1a21fc1b5087d35860b38d609cdf105c7374eb7807a3b3a6f3c4131d99328e2ad8de689570c9c255410f821e322a3fac60319451fce75b843c8fb71fcc3ed86770fe93d6e06083b705a13d661cd82b89eaf0e1c1544f5588ea12ea644c5470b0515fe2bf84bc8de70d143798152846311d42bf8ee3191212f20d7c0d703660edc0bb8625068a099c2058f3304b20d9412b81af0046007c17582309ea70a4476d4c83990616627a8c47b1e9f139c25444e1807a1382073c12101cd3d3623f85069e9712040c284ae836705e40d94f47836a3d1a7a4c267067e0a341294f47890e05e40aa4f4588ea3a4a67dc03719f535de28a8d7709b53d0e1418c629e83098c640c43d19023c62623c039188d3b0605882711d813cfe2d084bc9c2f154c70b4f3d808637e207fc0ff0a85382e0af8e0a9e7733c464d849307fa159a007c065001e086a24dc4510936342a62dc5590b52316a79cc3c708ea108c3804c73890e31ca79bc50f07a53cd62a982549df300e41e84d2b834610ac23a8ef88e1f10ac04b465388ea34aa2d0c37f0c3a0ce438786528b371684204859a9e67035c0a946358c3218d22efc5df05d13cc608281289e5f17741744f2d83223c92795c3950cd53ca630b86549e4f10846d2cda51abd161621685849dd711dc7758c8d00fd3c9632284ac9e47187432a46fd83462daa321cc8100fd012602380490df916c62d88b4102d22e4a2d8c16102de2da22bbc5b10c8615da790c3af0d0d3c7e78f8ab103422b8278fc1a7033e2e5278ec16714753c6e32f81bf09bd3be677c84ba8e9f1aec3a746e981361ba415c4f1982de01fa2bdc2a30af53c5e1a58cfe9e2b0adc18d82b89e2709b47254de9806237a2788c4810b6d3c3e32485d0999312040c28cc89e1b08ec785c25f05753c261a2815281a7034c08181488c4b05f43124f0780b2009a782cd8105063c0a779cef319b93b162158ec49e071ba415b4c3d82da30f2780c5590b453b9e02c87371dce1d341fe85808b0b161404c4eff880a096277ecd1d09293bee1c584370cd5161635c874d0b093be63a786bb012d3bde1298ef5804a0562779c6fb0b453bc60ad802504a53bbe23b8782811309b40c680889ddb05f466d4eeb82d20522774ce250d893b9e21987370e621d3439484bd0972067422e80ad07d209ec28a85869dcb02b40f780a89dc7107421e4ee180720f5276fc2d706fa1c1227bc22109ee1462666c4390532333276ec41f08793b6e1a282568f1f1e3c32a408f883209e40474ed988ee058c0a44ed78c5e159276ac26300f93b4e1fa82650acd36be1318cd28e8f12546d787469da317a422d4c59816206f4653464188f6139432042f382de04b662c807e824f04b417981269bd701746f54dfb80b637ea767c41307a11dfe67286a48c131dfc3044ecd807a0f5a765c025003e03ea764c893042a22da763c05908660f8a6ccc4311b313b160d38d569d87103c1e74ec1882e063c0474eb5832e03e2758c3970cd5392e20b8199012131e62378e4b08d903c62fa832102061bf2076c0f101da009a0a6c0cf005e3ad40a6463d85be0b7463c460d8c7a1832757c19106d50436322810c895703cc758410d89560eec7574109821a04240134ebf8316115c01f80fc9d7b108404c42a1853a0a8418742b183220ac263cc191077619141b444ab895617f423e840b0b4e06441dd86450d16146c6008c791d770b741b4451b8a12146c6f344ab8c7a178c0c884aa9d731cc421e4ce5986630dc2158ce49d6f1b3c39a4eb58d9e1aac0404eb38816101c30085ff0b453ac62f882ee9d5f169c3474ead87260e3c66e42b18c8a12aa10fc2b1043e0e92755c42101353aa601b803b0189181e2ec86069d4f18042ff85989d4b102c2018091003e0962751c05b07c93a8602f8cbe8ee330c43b84e9f9a8201b274ec6a500f93a6e2a3841f0e0136960218da50d493a662b3850107a9331632d8cc49d2f05e439e44bf833a117425f4e9584c615a2700c11d1c013a4e0b886c518b3316424944b188ea107439244ab8956100c25841518816054412d4e91880a096a747c6510979350e0cc8d429d1b1abc3b54cbd997a02025e9c03917a5369e23b8da69d17154c12c4e25990210f2688c13905d603d239ec40508060d140ac86f3804a0962362c02f02e201ea361c12102be033c07486bd186e30cc712462581ae16de1a281588af710e468845738ae610142bd4461820a0c5c09486c30d8a1cf437984610b6e0ba2118c027197e08c418746238c4618942064e8980a61c722e6c40f0819119e2ec86088617173418584670a4d3a1e30e8c949d0b016421980a89d070de41d04e818b1e19aa73fcca50ccd188631086689cfb11d424a4e4380ea069c23c8e43012d39ee23d8435081939e60188e7784ca01f273ac3f50acd30b632d8c2c8cdb0e5c33647e18fc231c2167c5a9059d39ce0bd8481095139c613d8c3a9cdf00ec0ca80909adb11646b64e6d805239ae0b7807a9bab11dc24943ff87fe1d142484c7382ee))) (q (ReplayFast.packedGroup 6 0x3360668b8a889f0f3c1ea8405089d16de05682bd014d033682d85b714e636ac8178fb1165201cc0168045078e2fbc5f98e6d0a8e1a943548faf0ca61a8c360847308ee2fc40328b5f038a35240668eae8b6f416c69c8a7300e63ec40168045078e2fcc594826500fa05ac35286a91f5e1a8c360847300ca352406680cf0b6e2d7a82dd05b20a541862a98dcea0bf02dc4db4e13886e384a679c3451db6094c2048cf2a0bb099c80546438c8610f282dc0b7136e02dc4e380b713ba41666558ea58d4e3a9282bc50f079d41560d08d589a7309d42878d389be706746f95053816e27ba828c1c51e35413e06b82b2892b11dc0b184948a8308e42a04fe58c663f92826c3b90d1d412e1338eda9b6b36d46d34ef78902061477b5049868a3dc2823c7591c29411670c8a84a08700e465f50419b0a00dc03480ef1d6d3dc61358f70a07f00c47e6503d868e141a81dc03100f53f367e68ee29f9700c47e55039881e12b23adc75b1c29390621b8e409b970a3c6e55037883e1074548502182de40827eec28f1fb940d60b0816b15fd40ce0b0816f16c140c62a886668bdf17bc1b34f0f898e11b2624c63b1e1d02de14780b7009a3124054840913a92c16582816b02c22bda817c16b167f05bc5954b05967e059458249d584ce09524e7c9cf02de05844ea502d9c8a0562663c19f198e3b62815c16916d940a61a8815aa04f0814348502581b6056277bc3451ded3abe1a2815a9a2712040c883451d5e056431d8649004a036c68982589eb705a4672417781ae05dc0ac4f4f848616bc13a8f5a8aeb09d42b986470ae9062e23d818b1e9d408e20f8aeca04305845b9501f81ae39460bb80f4968b2e6c0b48b448217082c0858e50a03b067c76c435586aa03f280bc4870c493a3e61b901693bf192c20a8578939f273c4ef47578b5e1d5a70bc42d08f2069c7474d398b5e385a07dc2e301f534ce0be8c7085a30144121901b04ce34e47a482d11a6635041dc85c10c25406e30085fd0a81406613d900c87530a341d482c8a02f09ec04d4f11830a3c422dbc1850b6d405613390109deb0d1476d825308163bd2809c29119b933b632d829119d940362d9900ca02318942058eda8e371c6c03d500f851e34c2806c3b90595402e2d983b9059935ee1e185b31af540260d8815aa00f0b7c170825aa00b18bc1b3500381720a3c7ae50018a3e36647518599190611b42e486689fff10ac3804ffd8c663e927fdce8917c53fe6148826705953fde1338d389feb13142cc4e618d5a151c7304ff395ca3fc603e8fef884238927f6c745092d3fae02983e69fd317243264fe786aa0962651c51d19453f962a385649fc70bac1874fe185ba0b7c1b24fdf87fa12427eec26705913f6e09a80709fb317f42ff868c99ff06d40bc834519fd1976317868e852f16cc218851f0cba3a8c14b8c228cbb16cc32e4fd79ed2056a616c51f18591976218851f0e3a1504751805d0c220c3c14bc2970cba166a7eac4310a3e316a7e9c05907c53f460b784958c6612522fbc5f70bf216027e7c16500f53f360b08e5888d711ac22081891f353f2e0b28fbd1b7133e62148cf89f9308ec7e3c27b18c53f1675289fa9f333e645f14f8d82f63e327e1c3bb02f207fa7e0c1710c6632f27b9c4231ee503ee16e80fa9f7f12040ad4c6198c23b52644c41f1911308620e8c209f7b10a47b94187830e03d27ddc437037a02b27dcc1790816055a7dbc45d033a3d527dac0b105463d727d9ccfd186a01ba65cc1b1199123b621b8cb88def06c4476436f86de092c1b446e78dce1bda7d8c12116513ebe2a384250e013eb62a384250e4931760ce8c5c9f570e2c3354fa9883e2f027b5c43905461d8c7b580ac82871fd407e80f7064e050a7cfc0771f3d3e9e20f89fa9f4b151c2b44fa3887217fc3008f0185463c027d0c64f0b453e7e23b8e9a9f3b106c20e8baa9f3700dc09880d501ed21e60268d28856705f40ac42af85660abc43c4e4d8f0239341f24d73833a35ca7c0c4331f0134be21b81c51a5e056a6d0c15f1b413e5e23b8f969f33196c2d387629b2f0cdc6cb4def882e06641368dee801f1b94351800e9f2f058c2494f95854e072c6154d0f8412343a0f0c39b03c13e4e00f8cdc9f2301dc23b843d1d361cc27c7c43d1ac61cc2752c7331db9021624381c5086e0a8c05680ab004205540428cea99f3068423c84ba812309b41a281810e7a3a9467c80909f1b12040ab4f7380ee3dca78dc4871e353e2e1a2836a9f1338dc2064f878ebe1cdc21e4f859d5a07425a1c19d1a612bce1cd82ba82ff12040bf46c78d8e2bcc0b5817116852bce3638af315f9390602a8e409f0711dc0b48494852702e402c8ca7036e0a4a7c0c6010c0601641f44f7f8362055a7bec47708ea275a7bdc41f083a30721dec3bd04820b425c4c41f08362e227bcc60107d13dde0b78db09eeb10747b9c4790e012d8e23b847516c5052e23c81a102953dc62a9828f04ad3dbe17182df02b13db62a287009ed7067432784bc9ed3122c6e34cfb809a02d467d46f38aa61bca7b3c02502a53d96201840b0af13d8e3998ee29ec310747124f5f9c4a01ea7aec437037a02aa791c43701593c6e06b815a9a9710543258191193d0c6e2148d4a84630fd4118421f8636087a27ec5c309f9390e2158e429b3f109c6cf43f782be) (q (ReplayFast.packedGroup 6 0x5a403d44498892044c06e470f80861c3a82fc5e30c251dee0ce877aa087404c4d7503b80b210cc1f24e51806e3942635c41318d5394616e82e3026a3942819c4211aa1314601b8c50992310d4648418785ba0b8c01d8186811f06340474f598476318a783c2e105c63c1a1b0c17b06c115362a684151cf5377618b8ddc9d170b7c16e82731d1526ae16f82e313553a2e1db836499eb0b7c17181b1135705e40a9498392ca26aa066c25d051e094a04fcf59013e0fac482409f99ea3a2c04f80cd05563d640658e8513053d6663d8e8a99eb3a2c63d80cd19ea09ec6318f2784762412747c2e105be3742745c9391d1609ec06682e105be0a0c66e89ae9d1733d406682ab11ee097449c84211d7238946834cf5813e2492673c43919ce30aa66accd51eb1339e67380aa991f0fcc21e495f84ba257a4b2c26f12bf0b8416f8e8a921f243c01a804d197d243e13688f6813f0334155864304da027c02688f786020bfc17082df04a609642ac82a881f708ec487409f8c860b8416f8c6704a6027c06440cd92d603344b2903301f5190e01e8cbe81f724e421080fb0c86067c0b088f704ba0b8416f803100f61a94747825291ef03ec321816100fe23dc210819f0d4a30dc76c809691ef190c0cf80fb02c23c9c482464381f623dc4ac84211c8a057432148f791ee012c07d842105c20b7c12e826512be39140ae8253006209ec647807a91ef256467a80fb1c8a3fbc0ae8cab1abe05f447b4cf581f633d435290431c8a057481d50439cf2257a7dfc2df05c63efa67acc3708420b7c1718ed9012e37e40ce89d119e93b66020904299eb254467a89888fe709cc27040fb924a03ec4ac82bf8302391207dc2bf124a067c21080fb019e417c3f98ed8a0c700d46b9505fa0b238744845059a05e1b0a07dc19f08420b8417180fb006a009c0208f6f812e30dc39886db884210f207dc0fb20ae23da07dc19f084200ec82b890902c611dc7b786db0e82077c249811d089a03ea82bc421033e355c75ccc371d710afe49282e105be0b746a1819904e60d9415f8252a0a71cc476e501385c20b7c80950339f1e25aa7b7cc371866331a722c2ff06060b7c17181531c8a3dba724ce490d493f4e0ce8f1a9f1f0b8416f826b1d153b2613d8cdc819b25944b58ec90199269682f8c3c819b269424782e105c6033402c8027007e17042e7845b0e3a36444d781db135536462089056934b033402c89a50e3a26bc0ed8d391355033606683eb130503366c880cc8b37115c4d244d589aa166a7b0c9ab05c2372a764ce1912d5364617082df1b213abe2368ec69bab05847b08d5e819b02dc48780cd11f9364614c8cdc9ae70b841718d909a5f121c6974c7b809a410a1cfcc7b073d27b60ce8cf493d706141b049d180a6410a31ac5dd0c69207e0678da286c312047b741dba0b6076c1b0881f13da299c20f80b71baa32b44f5816f087a1ccc3988eed0d4e27446b9807a9bab107c8368cad17b52f961328e611cf127b640f836103b6416c53380b717ca271c4f64be5883e41b465689c717c9207e1b081db195a367440f868f00b210cc1f28515083e151c76e87370e9a322413d8d31033a28ec53f889382c63e3a40fc1db06c2367465680b71126207c4dd489380b210cc1f285151fa632b401f80b71dba1cdc3a68c8904f634c408b84ef08da114c1ea81430a5214b40ae889300c641aa005c00b00223a6a6ced0671db92fae2808d9d094d0d861b0905b179d0d861b090528b6f11341ea42b381ae0d24159436194e6076c5f58029195a016401f8cbf08663e042a38fd307ca11a4291868f206601ec356875f06c213d426384c50b660ebc69885b7052a0c3c30885431d5e1a1a1b0c0290d1e40cc03d86ab0e8a1ab43af805908660f9401f854706c216cc29483d5089a37541328ffd17dd37565ff8dd516cd0d86014903300f61ab43af88590fc609942b388a1058a0d847644cf98c72197a5f5c1db005232b42198fd308ba418c819807b0d4a1ca45f88cf916bd1a3e0e2900e8cbf1a3c34586110cbe0c3a0edc1db17d6416c5339059164141b67128e6c9cef3b8c5ee49c7a0ce3b8a0edcbeb016e076c4e34d7380123e7a40fc9b908ea3b7402c843307ca14547e9845d083e1cdc398874d0e5232246b984ba83b7076c5f58a2b1dba1ccc3538807805239da0edcbeb20da416405b813d024241bc0af81db038a28ea0edcca71a620b0c15f880703b6207a837c12100b210cc835851507c941b65f590590242016421985471fa60f9428a8edd20d61ccc39b815d02da326c3a68c8904f634c408b846d088e110453f840f095e3abc761506b9dba1cdc39c86e10e9a077c6b98c8897d702dc4f78b2917d629ca82fc19d201d2fae82d8beb179d1c6636c871897d732ac35586df02d60484219805917d5271e4e3905920bd2fae0ef819d17d5416e05b80cd13ba0fac5c580cd9c32416c0669053084a02dc82f906920d6143c4fc506b807e0f4c20889f8a0d3099471290649e6f104479b50678e661a9c73c5065806201f282dce1907d6416a831c28f2029416e6d58a73019a418c5f98073078e416c7d784730c4a2fbc23b8b5ea0c732b4066505b8d4a39b45f7502f889a3ada066ce1901993d360e280ac9caf121c0e28e569daf1cd421e4eaf8a023b5a066d05b07d603326a4c47d1e99) (ReplayFast.packedGroup 6 0x30dc357826d12ce027c48b8d6b127e0bc40b4894d19ea39444d58c73125e23ec0ce870f12e50bc616f82dd107e20dc41c839f10750b4e4c18547013e075c47882d302ba06340bc8189122e253449f84771ad61e14017814d0d4a32f47cf85db0c320f2c1e4879d0e761c541d142b59d921b6c4c682b5013e0cf431e82f1135e09ec1418939013e06240bc818d05c20b7c1b9825a86ff40141e0437398f605744c1809f08121014286801b00b20dcc48488f911ea23f423b80771bd23a64352437393060fac48d89411b2a1e1219ecc63013e063449242f19306027c17082df0a8a151c0c6825b1f8e24b215ac9830db60b8416f82b50a8a151c12d825904f609b4631892c856b0b7c1b982b511061a1444242b586e6260c33783a10c1619e4341871305e20dec1be837f056a1bac64d86cb0ad20cf4446867b11350cf630c8607113e1ddc396833d1b4e18d233cc66f0c5e19fc33c867d0ad21e743cd8891111a1d6474386071eea1e22389c3730742182c3898c75111d1c4e33d84c918ea2272341c2df05ba1a0c1b4460b8cde0b7c16e870b0ef2181c30586830cfa0da2305c88d0d0a22521d0c2dd10fa1a1443f4373813e075c16f82dd07321c4c43d836906e619bc33e8881063e0e8438b87790c151c4e1cc809f03ae260c337831310c60dcc1d087170e261de4383878b0c0e221c31786790cfa15a43cf87a111361d647438f751d99221e16f8eba90c70e6416f82dd013e075c1b483130cde19e433e8889110e218c7414ec98db625942da45cf8b82173c69e845a9ceb1d7c73a4dbf9d1e23da499c45b1bcd24160c68d848db716a436d898d1d1e25ac48289390842010c17082df04763b24781490f88423c0a36dc5a9121e16a4744898305c20b7c66e8e8f04f636fc4928e790d4e1ccc70286db1265381620d8e249b7f259c48f897b1b7e24d22abc71d00363664202855707a20f4c2208d4c87030e04081869e969f144c7024b1b969e059458d50b7880a0f42516c38b0cd11b1e3638a25147a28b40af8a4a94c718a41a04a3394c618cc52f45c58b8a116a512d0b71466289285bc16d02c6288a810c16714692d168108b44a09f097c1308a8a9b8f413c1598dc6967f2cfc5834f1d94563c7453f50b58a460f92859c41107ad0cee1be833aa1630134052445f8822117a857c02504b50fbe39183ee8f131e2476650ad8802100c26f50ab9846150a816c40107c908b68168152845308b41144c6b816231aa84cc0af17a5323623c8c8ca08f3e7c823507da0fa42620e3c469038e393273ec6331cf942a661c8df89edf10840cf8f6ea14f098466050a5806a02bc0465027834638ea78fc707074d2aa6813825a8dfb0a4469242298452009a2efc0e30bbd11c63138664843b3c7c5a086fd154d08660168064800f0874003821887bf2dd40d18aa8873f0c7c2ec839e82331fd401383df023211c2841c1932105381671f8e04a147064c7a550a18ab241aa84fc4111df1427601f850707a5426e01f8f36a0a73a6c8294f538e0e132263fcdd318623b12047c0b1011d1d6e3ad8edc91df00940ad42a7854e30aa46bc48b091235323bfd06702d21dfa1d3c37d18e90e8e1d382f10745228e20384090c59227e2ec81d30c0d218e63f8606896f227c43184b71145234e7a988d311de235a84cc053007236a403588eb0a5a3faa84bcdf91cbe3b8a843c0591d0a3eec065418b881e062a7e7c0391ee7014c0364f538c9e421a745c6751f9d0ea613383a89a1f0f1c7b9429d853a343a379c26f0de50a4e7c0829281a311d40684cc3885a330a707c18d1d151f8606b87e089930dfc26440d9890603625e9cc7b17a535e62ac8f528227044c7074963813e258a680c1671a011b3603b86cc842300cc108449f886a35e224dc49f093532c66fd8cb09dcf10a47734e37881638da84ac6270819424e2298d4ca12306c405c8ca6a11f17b422d508d8182311a75cc41b1d7234127d7c42b00ea30dc38080111bf139360298e4c9e37151c21485829d330f1c7d74cc582d210b40cf8d630d4a39ac00080051b450d2e21a8cc4838f071c1a58f1a825b04b4356844d0ebe3a626edc2a3038a0d5265dc04d1bb602d465d4d8b9a6e3b842008d8aa1031ccc8408730993b385464e8d048933057424c4e958a8e3a52837c2650a8e41ba71dc42d1c7536de7518db69ea7099c7a941fd826a06240fe508b8b260e5433350898046007c0354dbf9b7e37a2843c8d3210e23be33a88eea10f19c446a48ef8cee23ba7e7c671119d1df618185cf08d91c8e391877c9e073c0c04c4f4b84da1382159c48b056532360178dc5191a3f3a69dc0b11a751db60b5876d195505fe22b817f1e951cd623a84930e8a1cd4771508588820f8a841c03b1bd942063658c37198d41fe61b8c4e9cc7398c2e6507d885e41ee02983e50a5a01aa0c5c457031531b60cc8c6c877f064c1df424b849602aa83cc1c509bd41de00d83d099db10d46764d1b9a3641aa83ac2631e321ab4355875f0e8a36341fe8fd0a0e713442cf4f2382d2357a76fc0290101190620a864086ab01347914197833e38f20bfc19701ae0d540bf446b88d611c2304c1031dbe1822719c5e31c651f6633887d8a0e31ccc3538de8a0df18cc1e0506b881e39ea30ec0a90726029a264c61d0671130626484c108190a4e2198292a0cf)))) (q (q (ReplayFast.packedGroup 6 0x2dac3bbc41d0ec341c421e4701986e151c3808011189d1926324872f82ca2d7a396c16516951cae6008f888e2b180c30083e08e2735247b246db8c5e3a5236cc26f0aa6314c6a489de8d0b3b5461c8c4e8d070a0c7ac46498cae05ac0b28b4102ba0fac4ad895916ae13fc32484e716d610747128e791bd22db469c8b4a8c9325644ad840f095a12a431d86490cff11442e88d4d194513fe207847d08fe35341e78455080e102c600851d09fe008c1f2467d91ca239c33b88d08cf330042288d090b99195e0b2817116d118d659a816915f505fe01f840f02fd186e13d86568c2f11d431984908c1706043f945f788a23b0a2f2c37d192a06ac36c870c8bb70e240ea45cb81721bdc0d880210149161e328831b0b0e0ff428a84b908ba3faa2e0c47b1e59166e2d482430182351407d454d84c638543ac8761186e1abc62780011da9135621e87330d4e00c473544b5807241f2252c261093708ec7824419807e35f420188d707a5105605a8bd287ef186419d43a18ee23b121bfc20f01d50de6428885b0cea217a1b3c61d03a10bde21c82f68653106413890a485ff1d7c39b8edc827f042409f42f7894212742528d1885c3115424d42df882200fc85980d9169d0b7622980f685a301d47ff42c1871634b215fc4150a9a40c42604229807208a431f42b58bca0ca41774269888231e207dc0fb00a2013c7d940fb80d201ac11f8c34819b151c216872e812b25ac04a805f81f6017c7ed809e80bf017c07d80b7195a264c01c8073006203344aa816908ee404c6b98983133a25ec13282c0819b24d4656899300720b7c7288d7312c625ec73586a5186e033471e8fd3132d03ee15a805f130609a41328243128a02dc49a803905ee0c0c16f82e3018241944b1813f0d4a3f3c03680cd186e30cc4bd8041132e38f41fb80fa856b023417b82e1188e27441684269811a0bdc170809f13a20304168908c81f727b44aa40cd986e3b646fc409592d6025417082df019a03ea129c515191103ee4b5805f0062025407d809f01720b8416f82b504a601f4352828f04b61d9c7ae854504d2343c1f5890a84d301cc04689890f2e3dd2129c8f9013e1d9c1f5895081f7017c03c82e105be24040149013051e094c4c1899d04ba01f4134837f0d4a03ec4aa82e105be0a3c3b3825b1eba25ec2a282be85833a646dc42bf9a1e265a04ac96b012a0afc0bc83b704ce3f8215fc96b012a017c15f82c102ba0b74171895902d205944a4803f0b3603f2160c2dd05c63afc4ac8165128d0afe4b583b705be0b7415f862f06f10afe02f803100f61ab43af898300be09944c18fa52085025602f8079013e030c4b18901126a0afc02182c112aa025417f86a51cf2260a17fcc3718660fdc6568944812b258c04f8955033e05740218029011a264c73684771bee1a94355897b186e33943a280951c46265c4c1827b085a3f444ce8c2d13410b0604f89351202010c4b1808d05fe0c0c160819d03aa27ac4c98e6d0d4a30dc04a8e3d012e09ec4bd842d133a366428f84d48583010c16f82e31f7e056c4c984871cda42a44cb42bf813e24d44b182ff060639144aa81cd02c2067c3e042b5817203ee0d88d7505be0b8c804405f81f6249470c82b50c86104c18083031c36017a15ac03d20c63c1c7078901126a258c15f895520b2428c4a240fb87422492046c2c101f6259c04f82b512ea023412e8265122e06346df8fe1077616d2160c08d04c2260a15ac95f011903ee7c78983011a09742d982b501f6027c132891e856b16cc046825d0b96170417082df05ba094c16082c306ce350c32640fb876e12d2046c0fb056a3d8404642b581f60ad42ed809e856b03ec04682b50bee416c134897b007a3c1a2fbc0fb0bb716cc2af83b704ce12d62e585c105be0b741b38365032219321cfc43709ce06f4674437f816602e4134c1db12c502361cf80fb06fe247c13480fb096a0e7c1bf891f017a00d417082df1dfe02321bfc2b501f6260c2a382e105be0b74018826704a60b041bf44b5873e0ad407d84b5126a240448f842d04ce0b8416f825304f6173e6498cd6896b03ec13480fb05c20b7c63382c304a50e86707809e873f0ad41cf8ea520c90e7e04f80fb1b0e24921bcc26706cd0dce2808c2e8573398466b42b58db626ba0c3c283085a3c0a07dc0fb0db60c0417b8537048e0c0417f8c7b1a6e0aa4202900681f71b6c4b580fb131a0ad415c8c7b1306037c18082ff05c20b7c1548187125a00bc03e86ad0ebe096c2a284050ace0cf62808d36830f061c04f42b998f6027c18082ff05520cf43ac8761186e1abc1b94049883e151c3ac872b0bee1d843778c370506330c627809b05723c541bc800b096a012430d878e86e7037c0c38e5312223b646274369883e151c2fb8c370506330c627809b05723c5430b8379001612d4024878e867b260c70a850105c20b7c7488d36856b25ac79382b485a7012c83f41878b9e3ada07dc98d12d60ad436d89830abe16d44a3809f0312061c04f82f105a603ea178c2dd05c63142169c983013e0bc431782d31f490bc616f82dd07760da2169c7610d5e37a449241879306027c0c3813501f6190c63580411852140470a8759186e313c49c42b58db60b7c16e8ec90cde0ad44bb8967013e260c31e83bb12de0b4c1b483650c5e19f47d287590ec2) (q (ReplayFast.packedGroup 6 0xed402e867b0c52074c845810108160b1c183835d069e0d6c75490af01e904160ec805d0cf60b041ae835f0806327c243817500c202ec078867b00ba18a484581d903f60d74421838b0cf6017431486670b1e07640fd835d10ae04941bd835d0cf6017416084cf071618a4333858f028e07640fd81d703a60b5c163830706be0d6c11381050256200c3fe810702520b1c1c5867b060e0d741ad81730ff504ae4238103062e0e04095410590661fdc41781051bb905d60ec83b500ba19ec31481d321160404163826d018905ce18c8315100214ec3fc41478bf217ec42a41298d2e1c241d341278bf60bd439f8462820319ec1c585ff011a021c2c88efa81e33c74072c1650c69021e70380ac80bb0b1c1c5867b06b60d741af812503a607641da81fb060e01743ff883510ba211c2e983170bba021c06f80e510a6210c82f885b0bea03c4333858f10ae089c30440f1a0720512043c0e31e3e1bc202ec1d9076a07ec0eb81d3058e0e2c33d830706be0d741ad85ff011a021c06f80f901e220144358875062e038c37c869b1e6221c4220812902020c3c236846f09a601741f2822f024e018c43040f1858e0e2c33d830706b60d7404380f9089a037c0ec81fb03ae04941af837d028e03c441488bb0f5e1eb408181750da61b5c3858173035206ac19d842b08ea187c1ff4175862e1bd417485df0bb2236c29a88e281e304940a382c7071619ec183835b010e037c0ec81fb07ee1c2c37a80f110323cbc18c8215104d03c637a81250c320df41c5867b06b6037c0ec83b503f6075c16b81030bca12cc5168e811f5616f42c980e3116a229411380f10c2622e2071c3171e5d021e0718125057e051c163838b0cf60d3c1ae835f03a607640ab81fb03ae0c1c414861907ee1c3436a84c10ade021c0b28b0102e618cc57f4087810e05d416a8310898319ec1c58ca51cfe3eac31384b3081a1794269810710410c46043856f147d085629a853b1046085440640e3824a0afc0a382c7071619ec1a7835d06be074c0ec815703f6075c081903901c60c446528fab0cce12cc30a85e486232c0457a8afd010e15bc57c8a2315fe0bf6018872c81c719ec1ad835d06be04940ec81fb03a60d3c0ab82bf0206051c0eb816501c622ec30c83f70bca1c3425986d5145a3eac0ba86270b2232946e78087147e0b563198a42857f0b1c1c5867b06b60d7c09281d303b207ec183880510d621d418b80e31e5e1bc43838c770ba6219a0ecc26d058e19ec0e980c70b16164c67341d38cf60e2c16381ed078a0bf40e981d90bb613446528087018d07661c5867b058e0d3c1ae81ed078a0bf40e981d90cd2134465281d3013a0e2c33d82c7069e0c1c0f683c50b26021c0658f93065601b20ecc5930c52198426041d3871619ec0ec8666824b19ec1c582c7024a07b41e282fb03a6164c05082a883a70afc09281ed07160b1c33d83c506220bf4183835d069e0d6c0e9862905aa3eac260c1d102b20c860128cdc85ab049433081d883a719a426681d310350afe1c582c70cf604940f683c5065e0d3c15f8669099a230a15fc38b058e19ec09281ed078a0d3c183835d06560bf431481d90cc232940ea81d1010e02740ac80cb003a01b20ecc6270c520b1c33d8fab09ae20ea092c35f06ba0d3c163838b0cf60d6c15f8321098222cc437884f118e0b5418b81d90206038c79786f10df21a6c09280610a2e171c31486270ba622ac1c088c50b1e3a0429382fb046a16d464c8fbb04f203122e9c67b058e164c2c5c26f0b69145e84586671156163c46283818bf20e02260c321058e0e2c33d834f06b60cbc64c81fb0982162c2e985bd0bc6178484586670afa21b445882c7065e32640fd835d069e1dd440b86f10ea6145c11388a6902f0c5c1748c8701c621223bac31705aa17e445e88a9190e089c428458b8cf60cbc30944c1865e19ec1c586130b7a199c2c788be86430d3c163838b0cf60c1c15f881d065e32640fd881a857f0b1c1c5867b060e0d741a7835b057e422c333858f0982075c0fd881b0bea0c842c58845109a20c43ba88408b170c842c5810310bd162e190883f116113061c5867b058e0c1c15f8667211619a41ae834f06b60f14188858b0982074e45881d310950e0611383808b17206c260c58b0982021c67380c6860f07dc62242bf869e0d6c15f83190642205a15fc2c7071619ec18381fb09ea13cc15f86610b69217e0e98868860f0d3c1ae884b10da206c0ec830690a30e04378430786ba0d3c1ad88b11096206c0718103060d20fe07183068a4f163c7408527085e20ee206856f0b691dd611382d50206119c183877501c60e04420430788ce0c1c09441d38bb2038c0e98466907338ac68b4837882242723f9c41107a11f0621087a1a10210f2396c6330e591e7e1518ce68f3b31746d9479b882602bc1df47899f0e366a396cdaf0f15192646e88df0cee232a0b2c64902ca1cb44e9472f89d63c92396c72f02ca05ac5a0872d1e9e02dc5b68aa70ef33fbc73c472d8e5a1de432b816b02ca2d04017815d0f12139c2078d370a021e6c3bb8b748f37098c76a878b1cea1ab23c4c95b12b21e223c7c40f1df2114422a8d3700a600e4203847f0e2a35cc27e85d08f17389476a4789881e00e469b83d10a1214442288c01189212b23bcc16502d62d0432b8b4b1a96) (ReplayFast.packedGroup 6 0x19ec1a04197a05e065a33dc0911d6e11345b68197832e38b47cb46759d66235a1a0c3410925197e209826d21490d0657181419d6e104c69b8035015e01346868069208214b40a087dd09de3904198420f88a60acc6a640eb89260dfc32f804b013e302c2098d371d6e140428485111c360d044b880eb0cea425c5e240eb9d6e1134075875b179103ae12e84e10122428c0ae8b4d1632065c0198d9f019e1acc10786bf01d50d062098d370a2214242808eb70096027c1309097193a303433d83410122024c0e78b71033e09b443243418ab210d471583408cf7012c84b8413083619ec21e8731186e065c0488b708cf714a42d385590a22142421a8c4d1c561034221835d1a9a168c4d8895d04f60e6c0cf86e88ceb10d46758e2b18ad197e24984131a6e3adc56f8035015e013468680690a5a14dc08787e907b61f7a249c37f0926024c1f5865f0ccf182c0c080c91b09197e0258f6f13a5124e31583eb0cbe124c20d83c71f2202444e944938926270470c89e689270aac24984d78192145a249c41b06fe10f439989fb19e2098426b84130872428c333816d19d611cc81784928ccf09844e685a70ec609b432d84ef1141197e1f589f88caf113430b4635889a3e5a315c3eb13e9189e4e1905b1409187e1ab82ca8c33007472346139be218266f185fd87d626da2fdc44d1b110d0621a8ea7068210322fcc0c91b81171e03b8e548b6310d471542e198ca0f44288850908a20bdc170872a86ff0dfc5c345959bfa138a1bfc5950bf2171c6f180b706fe2e5c2ac85b120d639e43528c37156238f46bc821c8b6300c42fd8d790b6117ee20d8f5e8bf3171c1bf82451b3a2e622fac6010bfa14fa24fc19d04f6127a2f2c623091916565be859506fe178e018841b0f1516562ca89dd048b378c5cb423f847208fc12282b71a6a35c22f0c7311dc5177e19f829f04ad0bfe17f8ffc8bbb121c8148cd886ff0dfc524434b84f60d2a2ecc7711b850dfe1bf85168b5716ac67645ad88aa14446f3437f86fe02f42e3437f86fe16b40648391806a3c4a1bfc5ad019217645bc8aad16fe0f1c20d804b06fe0e442ac826d2146177c581437f8b5a2ab403a8b790096106c1e38b831bc62e042a384131a6e3adc280844d04da428c04884e116062d040ae803308ee3e7c06790470e4e1af41bf86948bb316b406485dd0bb22e1c5c98091168209b4851855908420f1c02585df161117766f18b87072217742f18b8908ee012c1e38075082634dc28085e11a0a1acc39282e30a8a09b485185df161d178623b804b078e01d45d1826104da428c2f085450e05178e2d68aaf156a2acc1c883c7082634dc2808261208d17765ce8b9b082617722f0cb110bbf00cc68045dd9a6e176e28082610eb517662d68ab08ba730dc6e145cb807a3c4a2d6c5cb0a2d042602680690662347c0848249216115c62d685708b9702bc2e3c59513b917060118ff68b7b00f42d2c2731c9506560ca8e1e810f3844043459587d62e1a2c8c63319be10f22c7c19d038a369c5a0458b8826146c675847f08fa30046a684551bcd15de06187c2864b05e41a28f7e85b702d485842d985b20b6c34842ef8be20c941774395872a1654621456f834e10ac0b48df48a9f153c6e7453b888210441e9803f08b5149e2f68d228a2f09b463344fb81622412272c4ef0fc513762268ee089af18cc75b844d09ae15a41fa83fd087a347424844d78eba1d7c3a28737191e124208ac0d7007605543f081d51a9e0452269cb5f16522b545f88dd314e5133e33986750fe1133672f9026846b396476e4233846608d401344c19a5a42543344105863a041463e4463881e10dc111411388f6044a222c1611b7a065a1ffc3ff02c2325a1ffcca11681094e02c8e85086609ec12983e887ef1a9473c43a7868a05e47b3825a872302445a0422782de089a1c5c04b1a550e265cb8121166d0e1e0c08dec87030644397437d84ea15da1afc4e50b810d762ff8a6286b7105c636433b8822169218bcfd90cbd0c56218900086230d846894307805e3f0217ac4051c6d039e01580e683b7075c0ed42e3878e3eb216bc1a716810b560188ff0858f09bc12c42c186c63f9a054c0a903da02b215fc26f0af1089e0d18df4844b11dc74c41f388222d3a027c053009e11ba0f5c05307c504ee21a8cee822700e420184831a6e423c1e840dd826a037427381f303d604ec15f8405080610040128f170892089427140dd826a04cc01c8227080210bc21a83d1057e044c22280dd036a3e3426e862b07221704333422785c604d40998039044e34dc1e882bf08aa111423d85cd01ba136427d817b0e55089e0128405044e06fc856822587220892113cccf08060b8c0108c35044e07a426d90b50225089e66782e3007203ea09dc2e3004204d4099813b0072139c0fc806b045e089c15f84010806138c6138112857f00e469b83d10bda377a113c2e3007207e42ff80fa844b0e5412d422388f611542288838842b154c1a2826f11de09620ecc17903621bca0e9d0af02b106ae14785ca830f10e415180868003098c0c38283000231820d4cc9b19e218cc7ef8d8c82eb0894111869482e7195c8108a5a809301247d24147890e10dc83c412b977e04a65718125816e27e2083c389070e02aa082c10306ee1a7a080c1171e1d0176082838b03b2))) (q (ReplayFast.packedGroup 6 0x2b92153c397054d0a562e08cca828f02e4732412b88f602e46a98f5d086e0e7c6e78295206101c61f58070825313b43f1411b84d604aa075cc35023501c60a382ab07b201c407580950c1226dc49480fa824b06746b14071825200c40a3841b024a01c436a803107d61a7c132867b0d7901c60a383d906fe01c416a83eb04ba09941d4862b9b5627e21d4cde3048603047ed83b7059209ec61d86b30d4e1b1459b407187b20dfc31581470556025412180c100e2423402889a9075230d2385c48703851c0e6bb859c8df3121c69946e9831207fa092c14707d60492313cdab1815049631386e91b56049235ecdab13fd189e3748dab15c50b3e21b823d0482021a095c0b9051e0edc1664129859e0f641bf8031028e1af413281291b5637dc025841b16da32b46648b37033a05ac6fa4129828e1af4132825d02560cec1f581288257051c16786bd04ca36ac09583eb0c4d04ae155806102551af6018869f9c0a01f2167c2cf1b56051a167c2cf028e0aac04a83eb05aa09944fc89ad01f703041218039075203ea2cdc5a90556025412180392036166a167c1471a720fac0a382ab012a1a7c05b812b120e39e416786a71f891a7e15580950256270449d82651cf200e463286ad0b3614043af8e1515c91a6e13787ce828f18240a3869b14b112c62588f628d37051c35e414b8a1e0b8a0a3c14b028e178e7528de885b7013405a82da828f052c0a3869b1bc6178c60a469b87d627ea16dc61d01f5052e0a583eb07b203ac3048925125226dc01c80b501f60a7c0dd82da8297051c3048a851d72285a0a3c14b0d36051c4b5896d0df20fac34f89e68df300c420d83d917760fac4f38dd906fe1b560b78f5e8d3f00e40c941478d36051c55e469b8d3e052a2e9c0391f46064a2cbc479029a31746ac4193881e10e41e883d308aa142433c414b828e0f64075814b1bb21a6a0a5c609142d051e36a81930b2e103c6f18039195a34dc1e885d308a2052c2078147181d052e4c18bbf135a2cdc6f4825f1a9a3794352814b16d9174e207803907a2114469b8cad0ba6178c0a38bbc8ba7178c4b5896d162e353473c82651bca1a945a5814b986e052a2cbc1930daa0f640758597081e051c3048a808b2f012c304841b081e34dc28489290a2224946008ceb00720f442288d091a9a064462483470c5a165c21e81d30e62174c51d419383260fac4f341938d361b541f58de90d4a30dc71e8559033a41ac4fb8cc903251af635e8de3177e1ba620d90688dab1ba436a86bd1bc61de45df46f584ca3fc2379cd8f19211bc623b814d019e0cdc554414b8916052a374c6d50daf00c412f8ff08dab182452c860914fe1af436a86091bc62a0a36ac3d901d61b5435e449f809630dc38f8099093e38f236ac6d508361b5c13081a9887a1ccc3c481a909bb140426e46d78096182420d843d0e6230dc04c8a870ab2169c13d8c9115011b5620d804b1dc61cc461b809904f6370c71e83c700ea1ccc2588545033a18241d38a3a8da7100c2418d4d1a6d1af61f589e70d361a7e838841b08791a6e1f58609136d1a0631b84ac8cf7378c605467588ea3bf477146138cb23532304c07907b217f4075414b869a052a2fec18d1e9517660c68dec811302ec01a80888a7f02bc6e041a7809617620c9c1a713a500ee0c984130076387a249c4030802198c0df84e28683326c6cd8d9303510c86242840c85c310dc7a642ad855a22b20a0c43919d503ae1bf80eb02820c841708a170096428484b8a8085c3027c21c8929081e0fac4db803905c108fe21c840f047d0c860a080eb06fe0c84542834107d6027c49489b7081e00e469b83d10a0214442288d4d1a2a3b743ad873104ba30dc61d83471c710d06542840f142e076c52c826107d61d6c19e89b68643050454181410c110b8e2a9826f13bd08fe23d8cea828f156473d41418b9603ae1bf861301d6051c0a083eb00963dbc04f8a3b047e0c84171423f80963dbc11f8a3a8643106c21e8731068a30dc61d814b04f6100c33a8d3685c7425c4dd423f890e106c21e8731068a30dc0a54141828e0dfc0a0804b1ede01d430980eb047e2a1476e87330e620b8c61b84731c7a30ec0ce827b053b070c51d423f950a3ae452c41c384ce0d14778414b9c7a30ec0ce827b0642056a0a3c61301d6285c1a0861301d602dc52c8341009a0dfc11f81410c2603ac20d809f087a1ce4370814b028e3e8c694819d0382070c67e863f053a047469a81df0f0205b4515414786fe106c21e873319e2051c1308a850eb6140469b8ee1080611345408db102da18945154147887a1cdc3a686ed013e10dc24381c506aa334413d8261032e2a146448d3f0eb6145432785010a7a051c27a86810a7d052e20d843d0e721b8404f84930bfa28ec0a58a808bfb0134694819d05463e8c21c81c9039633f431f829d023a021c0ef87810d8d124e20d83c7150a3e4451d43418c2603ac2fe423f8c2603ac53f4197809a08fa0a0c613150603ae1bf849301d60d040a080911d6e104c69b8501032e38745a5844d083610f413087331e7605747a54141868203ac249837f0282024475b844d082634dc280841b0cf6387455e467b887a09843998cf11e763e5c0b690a3152d052e1e3841b087a1ccc23a87390dc21cc439486cb02c63e7c0d0814b03c23cfa1a0c0eb06fe) (q (ReplayFast.packedGroup 6 0x2b52086cd550d4a1ca4356874d1d8e40ec657845d0a2a04345fa40f591d603d2086c43308523c6c13d8d310e26067433584ba81c301bc4f740d18e3a178c83b401386f601bc15080d113de2fdc6568bcf14e6011401f826100e600a46aa86ad0d4a1aa43728c330d4626444c68bef047611d410c8e99023a2fd428d80130a020f4c1ea8c630802186c6b64013800e086c1728013203e2d7c39781691c121e7456a40d197ee0dec03782a113de03445398bcf1aaa1aa435184eb081e011411d8219023a06441c083bb0c8a07fc23f810d0cda1a2a068c26117de2f3c5398045078e11d403980291aaa1ab435286a90d561abc3768f3905b21a8c3a2854b0a92263c594823b02e2034410c811f02460b9c28285610e76125c6318f0d01c205d41ba869685cf048c08f823b0a92152c6aa86ad0dca1bb4014800704360b9c103873b0d2e318c1ba8f0c86f701bc065837b091e13921bdc37b195a2fba1bdc06f019604f45c587bf06733ec44f7406f80de0224037833906c713bc130826d114104262098039015e0134852904102110ce61c8806e866b34542064069809a02d4034406f866a07dc0378a7283ef04fc7e781f711d607ac7f584010a5634da0fbc0391df20f54200852b184d07c64c5898f15aa011c5fa413f80a614e4299902d1a6d01be19a8e8904c201bc09f81eb1fd6100469b87df0a0214b47e781f903ee00c476a86ad0ebe38542b6865d180d04fe19a813f00de00e43fa8339026a23ac61280311df20f54223840120f607a40f88ed502aa1f6a19cc3351d1204fc01c8f7304722b547a18bf4866b0cd4539424d84f606741264335854201bc09f8ad5179e37a402586a5186e341461d8e3d1b862fd413d819d16be09362ac83a6834f06741d3419382d2069a09fc26100de00e403082a1016a0134035813f18ca14e419c413f99f6376420a826117de29cc5e78bf5165211d40398e990d4a35aa037c03900c209841268cad18ca064c06383390a7242240378335027d064e126826118f6064a177c4ab05de01b20c9cc650a0232b401c8991171629cc594819302d61e142a38bf4849b09345f743398fa21fac1f887230c0a119c2ea87d306c61fb2126c2a104c213bc450803900c21f8c21180c707b23a24763903b07da04643908707049a09244608d31115e0dec7a9833911c21854336442389de1f8c0638bcf009a11d42118a731bd201cc35287291d323dac5fa476591d63b82150c2a1177918f6275840f0c7a0e041dd8fd909fd0a8660782a117e2168461485011d6e20cc2f1c51f086236dc6cc4541807a3c1c6148eb71d8e14240a285268543303c4188bf10bc62b8454086bb04c6304428f84310e3a3664751871500821df42ab83151ab609ec150890f0c2215022f1ccaf1502178c60846bb800208e414182630a9a140429e851519121d943b586a70d76341a3c7c7370f1e1cc2419c2610eb63042418c5a117e120be1418c8890470324272482188663adc614805907ca14747638527214605123efcd37096a3be23c7c0490dda1d341b446ff881e00e41e884511a6e14443c78f810866172668a85cc8b4301c45ee44f789de1f7a1c2cec71d120984110d03b09de04644508249049a34c4460811708da1724220866d07aa2384280875b0b41011e1318547050610b42a68001189e330c6828e3b1e2a160c11084f7008e0e1437f481d82421efa40dc10d19d5205e35d80cc900b13fc6c884331cc5200e84d8ed11b211f5e46981fb0fad1ff601887468b0f10b4711447188e21994314840c897f1cdc398874d0e52161a1f4cedd063710cc02c8651083a1cc418d8ee70e5209ec28a8d31097e0fa23efc0c70fc519ae5b1847916c10c6e21980590852194439b87311dce1d34394851506360fa41fe87de837702d43358f2b037642c23edc6a51866134a3a7cec50e9e385a369c17920490abe3a383f31ebd059e0b382af02ca2c8a242c4850da50ffe03c83fe8b1f06f42c7475d8bfe1ff2293c6030a4d061e74781868897120c225441b88361d722c3c4290b0d1c0603a87008447103c11146d9883e3e420c3cfa3030d08a64b286d880a3014411440cd80ea0332157c16702d2059457b42ad855e0ab444547d986fe2e120b3ca69144e059c51b467d91ba19f446f47d78fd61fbc33887ec8cfb19c447044cf8fb6133c3ec87d689830e5c26046738cfa3a2c4718673119920063018f788ffb17a458547f98c8e17420eec7f9111504160ee81048c430e5c31047fb8cde13b23fcc8970ce62262389c0591d0a3724065464b8c961c4a3f8c9d302d23d7a3f4c62513891f7e22e84b88fbb36ec7dd47cf8086089a1b3c367014d1f0e0068df48cf3115433c4727806e1c9a3d7c0311ebd1eb666a843c8f4310845d487a1168d1dd60b48b4a8ee309ec0ce8eaa8ebb10742108acc8ea731cc55240198e8a00620d3c1a719ca00146dc42d783460b5a39fc51b1ad90e1e6398b48867709bc19d4035806a0e1a397cbf10ade2d7a2fcd0671cd62d022ecc5d90bf11cae0b78f190d5a1aac37686df0736340a392c7250d591c9e06b80268e4b1bb4579470d8042054a35ec0af18cd1a7e0b7816b16751906738859e8aa30acc6b6415782f20d240ab43218aa20c82304c55304de3b6a2e0c9bf016e287a1d4d051049e0d521cfccb31916190216ac9fb016e) (ReplayFast.packedGroup 6 0x1a94376874d186e26144c08113008e03745f0877b07ed0ed661b807101ba254c0238b5c87572f8421a865b0e2215643b8859e86bf1474178cfd919f1062e000846b03162f0c09a84e9077606240ff81bf03723f644b5835f0ba9062e000846b03162a1c67086d715cd0ac61da83ab061d062e1588071026a13a40c483bb03fe06fc0dc8fd903160bc41af8bda856304d42748189077607fc0df81b91fb20bc4158835f01c10ac609a84e903120eec0ff81bf037206747ec82f118e633841af807114ce01c413182b087ef01c42108b57070f05a477580050f850d7e2178e4c85632d5c0b48eeb000a003456484211be900060448de3000105d60b88169070e2c52000c001176103762748f47036a03747e14001800229ca045c40f04460f42000cbf717e611ac6708ad508d60fdc045835f00a610bc400817517ea000411c8cff02ca17ec4a28b2b04460ac22fdc037026a3dca1afcce106be2b52100c17904010d7e0ba817102d233fc57c8b65026a000411c8fce8117338404585fb06be2b5a2fdc3bb09d217ec1afc40f06bd17ee5fe85fb17a105d61318ce102ea01fa2e2c6a5186e1ab43a686ed0c0d022e67085c5011605c40b48753153517161dd84e9011605a467f8b650bf62d52045c4e919c233fc131807f0776186c04585c5033a04d4374460797ae25e44be804687ef11ac7448bf30c0e0fdc5e7460799c22b5224fc1350c0d0fde32d84e9084e156424f83f68bf70a0c2a3804b1a0a1614359864f19361b6c34545c58bf616b436286a5186e171430dc6ad0e9a1d7c35280731d2a18bc345864f19862b1c1128aa48b5b00bc0398c0317ae2b6c5b2826301020f1c21384770b5a3db435245fb95f22cc458f8a9b165e11dc1e3822081172f5c0458ada8b8b2b646828bd48b5b35ac3528c37005e01cc5eb8adb16ca0f1c02585ac8b772f0c6028bd914fa2b745b38263078e01cc0178d6b00961a9461b85ad9ce21bc22a5c47708ea2d62235cde301050b660388be085432f6c3628b2084371084811408b9c9201fa041c08300262efa041c21b007a104c009808b05422ec42ea85ad1d6e114404142a18116086c23580130b8a13bc2ea9099214604f4302882483071b2461e408b843611ac00982a10a962af45d8803d16fa068c0c180c9011631a40e7813d0c0a1eda0c1c1a30826175477c8d370a02060c270825d1d121d6c5e041838306128416c454b80262eec0098abd08d613bc150801304362df40d1854b01921f2c33381ce8a97186c23584ef054211d400980750a96086c2dd807115720dfc0488b471ede3adc00685fa8c3711ac10d801305422dec55d81a309de158e04882d888d717f410dc01314b20a844e385c4800705bc20e8c811ebe19d42b18002836701c452a40eb9b52014c10d4051831204d406b846b036634440288d410ed203aa303c189040518165be89e702422c5a1f3c60107cd17560388ba68b8b004c5d845bb9d122f021b3c367022e3b1a2b0c5152075152e3d590528a931bb43a68c37008d13de1318e52899b1b5c54144b18086425a255c0711425125e35d8c18860731c43f08f9b03a90c0618183011d4110a62668edc87db2c3c7358a2e87cb37ec1f24385826a2ca2110c8171a0902ee56f8c0d1346269c023404984f6108a009c0bb0092004c070c07117bd02ee1c280e105ce02ec2e5841304423be2070c385007a104c0248983085216b475b8451010603840648d8509421f8a070cc29007a16b42098eb708a2020c0c784e104ba0fb448680e1140d0fb61f6846789362b8a214c3850bfa01bc41143ef80521f3a1f6c5e318290e1600982a1083a01243b08a8286c716ec2e2422180a60f6401e81f709de2374851806105de22dc1f78606809301242e5804904420d8a168c07117b5000e0018009096108862fe804980260fb41b4804905a2088406384f7081e1f7a110c0130092027c16886ff05a23b1c1c280490072004c8278220870b012424784f70026123c168804900720e12110ce890441086e10d84b5085105fe5908bdb02fe2d5a214c8eb085234da024c2a100260b44024877706d301c4533404984c23a243bb8415083a10f439b87310dda1d344918a17150a0da402444478eb62a12214c40107c50fc60388b2085a30b441f689b7019613945248cad027a207451543ed80261ddc15042d185a22a1c00982d105420fc44fe43158aae0c52168c01305421ddc4db807114ce18f420e8a7f04c208ec23a8ee30e6e1cc43768729056e09ec21180c5142e1e5c3ca82d107da15146ad44239d8e3edc69843f1883a00a43c543ed94fe2a142a384b086f71bfc06387de81fb100477c401380262fca07ac7f501ea03f219ac0bb05cf104c3ef42d9839e21ca10dcef9080200e483d83d4823f1404632410d88ea0bca070c4eb09fe1a046a640d198d61502041cf8108663c1c27f833480df00f478388208027004c2fe801300de172c4f784ef21462fbc09e8b8b1f621ef4130881301061ffc0b68b28802729cc1bd8261002601bc15080e1021a103c08f80d10435047e6aa86ad0e9a1d7c7638caf0efa2fd42198f8109fe173481d851d0a2a016470a8f1b0a0209ec2fb850d1dca0bd2086c10d023d086e6aa81758d4a30dc356874d0dda07c208fcd550d4a30dc356874d0dda07c46cc86030efa155c6ad827b1b9a))))) (q (q (q (ReplayFast.packedGroup 6 0x26040238be0821f037427483bb00e2378c12f8ce1007204d40c4835f03fe06745648de90d5a1d3437686a5007210840708387022625841da406b81fa013c6f1808900a2338400085a7067a01c403586d7159501ae03886d705fa2b4a027c04f01fa2f3a027cde300e60144670808900021124027806b009e378c0288ce101fa00046f486a5186e341408785b517fa2cc406e81710b59043e6f1804f1bd21a9461b8c3b04f61aa43608c330d5a1d7c018804b011211241e3807300a200e40878bfb165633fc0b28b61019e1a541028cdd066e351c1fe85670a0216dc108410f8002169c6f18bf319c203f46f180890072043c2808d3707aa10142268cff09ba0c1c594410f9b36159c2a28cff09b9013e0288ce115aa01440278189026a378c01c8001011a16d408783bb09d207fc0dc81bf19fa3a7c30c8d10809f00040288435031204d401c808d1322121402785110a6e186407b8453079a342a027c03907aa114c69b84050002014421a84270096378c0448449011a013c11c85311e0609ec2d186610e7d013e0c48135007218fc30c804f1a22124c74f406b95b22b5c1348a9b0b4e03746b58adb154a0894352405181fa02240f881930366064c6f1808903e203f4028800100d601c41c2419381fa01443a4819303e303f4028800100d6378c04481f114ae29e45328a7514ee285453d83c708ea08820f8c0011bc6014403580fd00e607c45d28bb717662ee45da85470062099479c8e9c80d700e404680b5009a01aa0f8cde300a203f41268ad51bd21a9416986a5186e1ab43a686ed03e2300a126cbd5158e17146f4410f8be6267c4cd88f308d50146044824d14b2093402880010b4e03f46f18089021d09366ec80fd00a2106c0c9c7610ba901460448a730002169c6ec80fd1bc62ec4044844900a209a416d824d032501460468051179e064e0c98bf080a32644028438594d629a45098a6d088e29ba087c07114da098408742db97aa2f4424b8bd884d32a6c56c8ad7070a2b72126cde90d4a30dc71e824d1875064e5f78ad503262d7a035ccfb00d614dc69b83d508020d8c16d413380e229a207ecde31d1200e4000808d0b6a167c7e7813301fa180429483ab1a6e0f54200840303d63b3c47540fd80a6309c7f5826901f916ee2178e2a8b3f14c429b8c27080234da087c07114e2043c5364549866a13da26ec5bb16650d7e038835e89a7107c562421b883a086a235c3351bd11126130825f14f10b0601282c0888f108477184750e021cc220ac41f0f150f6e131833500f90d7e565807102262f9a19ac6ad0a921a92000cde3000106ee0388ac8800300045df800106be06ec20a833508922a0a1afc1bb0002038219ec07114da1b5c56741bb80022fca094c63b1892149c3008fea81770d7c46f40698cde13b43eb842f098a0f8a000c08900d22964000840f00d202ec69b850104ca3a2473c86ad0ebe38545e040bb817601a42ea400180d2296405d8069000204a420a826500623fc455f8633035300c41328e7919a638920c5c265006239e47f886a71ec62b02094c0bb00d206cc05d806904ca00c47f880010cde01c455c80b519c204a205dcbb100d301a405d818b035209842078d370a023a2422341a981760da4034418b817601a4000818b082a098453f81a90842285a0c5c261017601a4000810f807201c4534891b123a0bfc0878cbb14dd02ee03480010176103c19e8de90d5a1d7c7698760817700c4396807117b610547448de90d4a30dc356874d0dda00c439680ba823f108420e8a1a821f01c40d48421142501a6539818b000211ac01c840f07a231942f68501005e037c337898d1322064408f8415016a0134670806919762f3c087806b17e22fd40dd852d0ca223a41ed88d8823f26444c6845115aa3b542a686ad0d4a2fd43af8c371866342468d8ed3023d062e0c58bee88d7062c5f78cad1651062e0c5800104c229cc1c2c3071ad611343568ee10ebe14046cd418b870a2ca4000848f0cde18cc01c818b14e618cc23544978c6600c46f483c10d5a1aac1fe875f0e8a124426e8d9a88d72d7c018816908ee1d1a224c6d715c50fde14184be86bf07ec46a430782e218cc6b583070d560ff47f6411f89a6120408f8cc88317062463980d7056613b46f0864d11bd047e0ce8345013609ec0e940018112378c0004113850637a463186a5047230dc0368041189d000608f818b000211ac5e185d5085e044c767842f00a60f8c2348801184e25ac1d5411f83160004235811f1306038460b842f00a60f8c2348c270226200476783aa823f00040c5846b023e0da45438113085e3b3c02983e308d2309c40089250755047e000818b08d6338408f8ae708d600040c5811f046610bc613805310020f8c23481131d9e338449c83aa846701c46708ac8823f047c24b80711ff5047e01c811f00a610bc613851504660d7c27b86ad0e9a3a24417808a8757148c67e8c351f9d022e2178801135e022c606435f80a610bc40080391d121aec4a5808b167908ce2178c270a2a0eac36286ad0e9a3a24417842f00a60f8c2328469184e13a401c89af01ba0eec224823306bd0eae74486bb1671047e03883f7023e13dc35686a50dda1d3461b8071130a26045ed80470755047e591840f0b3e2c9408f854c8b3f10d440d43f784c601c459086c50d5a) (q (ReplayFast.packedGroup 6 0x2ada0dcc135037202542478269150506e609a8123091e02541348ae3083e06e461b8d5104f6389412641b98d4a39b45cb412782f23e2a091c2771b3a285c157841f0a8e04d41628043076e02540168a81085e33fc38a8a870b6613a451d81231d7a161435986b90c9e171c3a6868d0f4a3224308828d0a2a0f92091ccff0b6628ec23b8923124e10bc38a841f0a8e0b141338043076e075c1ec809504f60a14143900d0472090411e82d30d42019409180970d661b2c2e38da70f3228ac0df81b9007e32c2091c11d04f633fc51d8923124e13a402181d707b206740d281ff02ba062451580cf0246049c1d287a711921b3423484650ab60bc2169c285083e30dc7cf809707961e9c0d283a3074a1c5c18f87550f66146429987b0858b010c7718731186e025c04c8dc3033a09ec0878a3a855f010c20f863305fe3b7412e87330e6233c464d8c371fca025c04c8501033a09ec227810f089a124423b8a3a852f16cc2764277826a123c04a8269150602542478269083e2b8c14b8277005240ac7af4297808600a4771856f1ebe3fc4398815d04ba30dc6a8827b1dea2db213bc48f04d233fc60742698b5e10446c88f372136143c13a836300361d5c8428574826b09a41f58e1914ce05d403c81db06fe02e40388073091e0edc14782671eba33cc166854b0b6613b409a426982ea09a40388ac9083e09dc1bf843d0e6230dc03885470086415c08980971d7a067413d829700e2199c5ab4297946e1c2c535427780e2361c533426982ea08560388221159105d66d580e0816705d414b82af208a085405980951732000c73686ab0e8a1b7c014816f042209a44d28b3884d340ec2918ec71f02304460c84690b660ebc763846508d200fc81d851d0a463e04776863905e22dbc2628f970d0e113429583d4844b0a3c13440b3844a305454280b304ed0896112848f012a3b1c21980591f0230546088d91213616bc287846908ca38cc85588030a8618741628572844b12cc1128c14855f0b6414bc175195e05d414b8e1906d10a5e0ba821506fe0a5c001837f005205bc108807117ba16ac5f14297995e08ca134c41d0d4a1ca4211424d8052335c36285f907da097480842338676038210ac2950ece0b620e3c41d1ea905d60ba81c7042a2a141108dab182908966088d91213611347a28b38842b025419d821503e2038210ac215044300a437a41f183e2088210ac175042a02541b4822188621c54110421580e205d404a8a6703e316a421a8d990a3e1c5423484650aae166464186611846353429e41c783e205d40e38ae5012a285c10a8071159224ec110c5a9052e0c5210ac215005201c454e8ac912760a5c6398ae7154e05a41084215805201c40b8821104422b22108c633055d07c60ba8211038e07c410a8a8501fa305484d8b38842b1084836833b150508460ba8211042a2e6482b804308422a1401480fd07de05bc6fa819d16de2ce437c8c10842b084421081751faa0dfc8368368842305d40388095042a11dc1088225143e24f455a8aa115a200a40b48f231baa00fc355874715da1d143178633085e3e5c578844d0b660ee406c83d507a2353420184050cb21a1c31686110a560d0c1f24225812a05d410a847700e20894509837f005205a46ea8747159a18cc2d58ad2844b02540ba8215044a099479186a70e66164411042258862030c24789130b52366428f855709ca3fd43f1421195ca05d40dd80950421085610a8225143e2aac55a8aa102de287c132817d04ce15da112c0711faa35e4551422192760a5c573421595ca01c4564821181be030c2478ab1127604f409087bd052e13d20bacd8702ea025410890571732415c0b3837e84232b9410883eb1591084604a816683e32e6419d8b96838f2b940c9c33b15c505d6305807116ae3f545b741679852142475b84131b32178c2d88526826b1e4c829411388ea3eba087c1c308160e9a07ecfef0d8903764b2826f0aa618241a28259004a082410582a91eae0c2417c8393042a3f5c20186470bde15e2044c66f0b4e020a035c04d038a0ea43934051885e071c0f54001800202346f180fd008e103c63285110a1214d402885b500d6175400080fd008e378c046840f18ca1444284853500a216d45d8806b811a103c632850900720f4422880dd1bb20224035841b0ec20da206ec19108f6327c273843509b23122035c039081e0f442288c650a12144404680dd12fe01aa06ec039081e0f442288c650a121444044808d01ba2484035cc01189201aa06ec0dd1bc62fca06ec0311bc602242248dd90072103c1e8845118ca14242888501011a01f4356875f0ada18bc087893701b9043e6f1808908923194280803100fa1ab43af85670a8a15b431786a5186e012c61d8e3d04f6067408789991b860e9c4ab410f8072103c1e8845118ca1424288808d01bb3004035c5d119d60d1c65288a280a30eec322838109d61a242ff8c00808f014402380fd01120da2028c08914e6011e023805101fa1752028c04700a2338407e8de3007200045d28bb717662aec0188265078e05d404086ad0d561abc3af8745009e18cc5e185a701ba2ee45a484770199013e2b685690a020ff467b83d4808f013c0388de30112014407e800104be01ac2da80dd021e059c03f86ad0d4a1bb43a68c3700e2378c0708233130a) (ReplayFast.packedGroup 6 0x6740c587330e621a9c39480fd038e2c6c52e4069828a06bc24780d12076148c28e85151d8e10cc02c8f810126025401f818900d212cc7dd81bd1cce11a4232827b036a06e40d687330e6e080c678874d01fe101408c812f017612441ca844d215a07e407b82c101f104be5e18633146605a45a8411987e60ff423b858316a503fe1e980f59c563532034c189007e40ec291851d1d8e10cc02c8f810fea046407a82ed05d632a41238d3104920944127829f053604bc18580f70ba201a41e682110b6a03fa108c3bb0c720daa034c48f07a6188c206852b0a5218a404180690cf906e627483b103720c5c6b6875d215a188a101c7330e6e1a9c3a68d5f14c2322452f41b5807e14742da852909d206e41e98d6d0cb242b20a2c1af091e034481d85231d8e10cc02c8f81012a426c6c88bc1028a110422d8ed10be206d47dd846905620dbc0ae8ea501f906d62469060835f3b1c0d8817919fe1fd478441ad9f5210f20c5cee317790566065848f048213bc09e86050f7902ee0eb88df017621dc0fc8377105a040c18e81ad0e320e720a1c03f0fea0b7423640fd9abe296202dc00300b603f426b41259c5635b207ec0030bfa016e04a805b01fa0cec2188a59005204945618931155a05bc1088bc30a3e155c2d385990cb6020a092c42100520492093c42108ea048c2f040fd80b6296401480fd024b1b545be405b80b6296455e802908421dd47af405b80b6049452c8abd00520cec38e8021024e06d421f8cd917862efc0ae8210824f0cec37a8bca824b049423a841d086202542ac871d1b32147c020871508ba178439481230976067420c8ee9153104965088ee30e62010c23a841d086215646cc851f08ba048e61b8729013212e413d8fa080b7016c67f812314b2062c5e5412381fa2964014843d1ebe1ccc398815d0d4e30dc66b825d09663bd413d8dcd03162b0a07ec42109a5016e84d80dc8007016c0018008816730dc07e400980e227a2001c05b0012386402d8009195e016c00480950ece048c001827313f6123c363813502b211dc09289f880070254004876708663e0424780b3137e276c4e784770006049c5028f81051e403c13381cb0062084450482cf2019049e06c814304ea07cc7b2862f0ff9000e4f1848f012a09a45018003140902ce3b384331f02049c11e80b3026905665a081db13b1049e3b3848f04d204d424789cf1efa0494500812713b104d64de81db1369049e81f89e08247016c004868f001227ec3b3841f051e099c8248ef5024605740ed87af1369048e50089bd13c200c41128e6a8013048c0048127136e27043bc89f8824f0cec4fd40098012048e6c3866713ba27043e089d281fb068c0918112801302544db800901fa02cc243841f00621b5477487e881fb002467f80b3883e080a004c48f016609a407e8135035e3df44e78009024a280207ec12708ea056407e8171024a270a093c41f024d03f607e8159938a000c4e54135807e05f415982670c4a1cf4203848907a61c546a641279dd22722059c0b3091e09a40d781271efa002450089c902e20492093c267076e05e474b83451dea049c09a8365057a0b0c15a85432036235c0ac86d3003a3b441e840b3891e09a40d780b31efa002450089d702d204920d7cd9d138502ce0d780b30c490026039841f1dc61fc439880091eb63a6c4ec420380621fc209ac179076e099c1a2812706ca17ac1de829704050496039841f20a600247af412384623aaa059c4070e29016e059805b1c3202cc0928123026a016c3b3824d03b62c2452486c50d4a403c619858e849b025409a805b024604943b3813d091e0934363819b201e09a47638389098e1ffa126c13500b61a3c0914125824604d402d8767083e3bb4126854703b62d04524802902d217e43528125201d093609a805b024602543b384331f02107c11e8b9720da2a0a11ec41106420b7c2298836824704d402d8767083e0934091823d201e3b7405087330e621a9c394842304a508f60ed8ca7033a08f45ca412383b63b7439986a7201e048c5a08f231491093604a813500b61d9c1268273201e067454181ff966e07fc5cb4273891e09a2129ca811cda1b14586424d849a403c1338ec7007e045c0e8846d0bbe110485b424d8246403a120c43300b2329c1b3812382fa0704091420386ca0c9c101412399b6048c763423d9dc61cdc398874d0e52094c22e81c683a714446a688d71a2a0d340e941ff82421db20a1c41106420b7c2a78d6c824700fc0a1845308d9016e091805b1b0e199c558841f087a1ccc6788aa7205e3e5a02dc123026a02540ff8d870cce09cc270815d0076361c75b8c290a12144422687350a8e010c247814506c6116c2938443047a10bc1f083e30a5a14a4011805b1e9237ec0e683b309c60b2c327827b0b0908f65ca905716d507fe2098d8704e6199c01d84e102ba37c46148eb70a2214242268043083e123c5cb814506c6116c71785270886303c6f5842f081a0f841f185450a2a14b4294802300b63d240e6830f09c60ecc32782cb04f63af47148588837f082c12a40d988a603620dcc03f07aa0f4406c86132159048e09180c3037206fc50b841f091e01d40218a4920ae10f43988c37012e02640ce827b04ce402c27a87931d3611cc14e41bf883e00a436a822104ce099417f87d10b66))) (q (ReplayFast.packedGroup 6 0x4d60b381350006059c0c4868306d1062603881671592000c0b3850f083e10441b4802903120dfc36a82d083133d6413d87dc82cf06240b389f88317147c2ab85a70222020a0c4c14b0312064c00182ab0315064e0c981890676086c00181670ec226da0c9c42f1e6e006c1f184651006143c2088553057d06260b3898313f210cc7c090610312064a0cac553082209642bc801f1da242ca0c9c43320c2426c2878d911d8e1104768826f1ec9064600182ab019613bc3e6417f81521a220b3c17f032606444c1816700060aac60a819518ce13840c680c8832b0974233419382fe260c0c9812b807a04aa0c9c06f02fd06466f8817e831700f42ec418988fe11f428382e282ff000c0bf84cd01260aac19d85531e6e143c6c88411003e09bc17185791e6a0964323819082ff06244c1817f15c6260c0bf8a8302e6000c0ba876082ff000c155855304de062c79b850f1b22104400d801f19460b8c2bc80691e6a0964323817f03230e3429d8deb0551062e1378553085e143c2088dcf0e2a328c2dd857909061fe20c4ccaf032505fe2f4841108663b1c6e7862308823da4246417380060aac7e49086822310d408841599f0210cc114413580e20cec5f041118cb6169c2cc4101883e10745e6400981723d72001c00913ce04d4001405b87d2020a001c1010676002402d8caf022201c45d68e790d4e1ccc0018f9d0879000e080805b047e000a088ccaf03650406001805b001217547c08101012a20145df410180e22e9c04a81011f0213fc0a1827b178229640888e788287103c7428d31019606dc0f781e702b212a2095c433081e0f4c1e8851108a204aa02dc05b026b172c001412b8e2a13fc2e4405b8012000c02d85d5012a0376207871d1b32006c30183d11a36178a02dc009157a016c001800900e204ac09a80dd175610ec5d68c531cd212045898c7f168d03760958bc1195a02545df8f370a1e364400d85f708aa01a46eb857117862ef43a780dd169504d60048a5882571de452c405b8012016c001412583223d4202dc07102022e9a001c00900062eea004c05b00120494001805b0b7a27d2092c09503e20254001805b13ea04ac0928173138104964fc8125026a27044fd8cad083e076c4e28ec701fe050c3fa8f1102c904d64d9813502e626f209ac9bf0abe1d9c09a412b80b604ac3154143805e3d7a095c05b0ef226da092c7671381016e001805b024a16f416841259faa016c70c805b000604941688071159200f42098e2118de0dfc09583f100e241645ab412580b6000c2de8124825700f42098194824b04940958c0d15be3b743988c371e7a3022092c095085e1c5407e860b02863adc2268c290a1210bc38a841315be2da436181251669050e07f812b9b0e2e4a02dc05b0256050c001829502fe06240c5814505a1062e1bf807117ba37545ab4189847e0b420bfcfd500b504ae0a1807100b6000c095818906fe2b240388fef1abe32ac0b0817e8313016c09580711592016c001814302560b44038833b012a2f7c1328071130e10842078cd70d4a30dc8198d5704f606748508bdd1d8a2d5c0a3c48102f6055400e80db03a60f4a08bc40f022d050e0a1805a828b103c240814082870da4095c09503e1045e0c88d1b1ea102960c883b709ce051a02dc003012a016c08b82d106d202946d5837f00e20b640ed8bde814b02940958749005232b4038840f1ee2372c0d5801f07a60f442288f5f02ca250c81e40a580e22f84656840f2006168405c8071051e06ac5ef8b571642099423c8783057206742808dbb014904ae05c8e41073e04aa08bc05b000602540a18117028905d620f8c2082e73e042198c5304d6192a0acc4511d5d05160a28f81100a1d9c807819d195a07fa0a2cf81100a2a0a08bc143012a05140ac876708663e0427f85cd0a8a40ec2918ec7081e403c2ae81170cda11b422885f70a0214ac294826519ae1ab43af856b0c5e129c79084f282b31d9c54281db1491051604a8f8101f9050e3138c0d03b61d9c5c941118d5a1d342b08c8880b7016c0dd817504420da202dc00300b6025407f86270222040456f412f89b2088a08cc4e91c6904461108a7f0203025407fc42f0e2a03f6207842f044638ac1e88ec3003a112c6a6405b8006016c1b4821500e22b2407e80711b562fa207ec369043610f43988c37206609ec76280291fe2097403882d11dee36ac5ad405b8006016c07e821b20d103f650b80fd1502040407f8a85076e24a4543874f1476099c18841018086425c52440ff950a13ac1e185b31fb2183402180950a8e04040ae80ff07420054721410189fe103c25684a90c6e19fa07fc17b147503f653f80290dea2b7a034c60307cd016e0348dab1506016c605406984ce36ac03480fd19923c4477b83930222075207ecae9183612c45cd406984ce0edc60589ad0621016e6568b6d15c62cdc63f8c0e8007000c4f380030baa000c02d8caf00d1034621980591d0a34c428681b703d2050a05dca6106362972034c48f00de01a405d80cb02b2329c76381c5098e1e4c5a58bc10db22efa05dcec71be2426c6c880cb027a18142208ca702021ef2034cec708ba40ec28a8059091e03440d7814500d22f0405d8fbb04f629640788bbf1abe3a3464440bb9782123c05d827b03161cdc101874d02e6322458e40bb9a62) (q (ReplayFast.packedGroup 6 0x40ec28a80b72132014c76e87330e6e1a9c3a6858304f60d54170819d1cf229144498a3481bb000c05b9099011629845e48b8304ca000c05b909919022982045c0030556022c06e811f0222048e2ed8c288223037404582ab0006044408fc0c701d5044604580dd04360aac2af8c291d6e140422680f5010619bc278811115d630745ce81a30ac504463c48633087a097439984e119e2126207ac0031d6e30a4029859f0a5218fc4758fea81bb022c155855f0006014c219909901da020c06e841f083a40dc7bd8ba104c61caa06ec7610116157c15580ed0106000c84c80dd151a0fa454440ed800640ec76380530a6203b206ec26100060aac81d8ec70abe014c07a82ff0eb6020c280853101b903fe475863e81eb0aac0019099087a1cc439487370dda40ec763855f00a62944548842304f61eb415b8083047203b629480dd8eca18fa045c261000600e4155809f009203b406380ff083e014c06e80f5011503ce0e5829f1a610376001809f00920aac07680c701ba03fa076c003007210bc04f805307c611a461380691b52359c83d8331027204fc2988ee10fce037c11787eb01da03cc1b885d704161f4c6b683190c2a0d1c17486990fa903fe13087610006027c0248a7f000610bc21e87370e9a1ccc3658c9b184e1454259805301fe29442a382ff1f4a16042c186310706195413d878d06aa0b84384819d168213242e38477002a053a07fc003085e10f439b874d0e6633c40298c270a2a2a142a3875b0b06140413d8ee105c211347cb8a3a81eb107c1fa83f31732031600180391e3205bc096404980a610bc1f18465184e01a42098c291d6e13e42f68e2b0ba1000e062807113d2000c21080c5138232bc0628fa70007000c3b0804900e203144f4406f8bfa135a024c049018a26dc2fe81ae809332bc81d8f810866031409a80030556157c07a806f137e23d44dd903707d2020c29480491372103c27f85f71d86103422a8d14809340ec28a81351dc61cdc398874d0e520124644406f825601ba07ac0c5136e3b1c2198059007a104c3218c291d6e13f4715852681bb107c54240c582ce031407a80ff02220da46cc877d01b904460b380f500e2299c09a8003018a059c07a8111023e03fc21e873319361cc42af851f08621c746cc85e30e2a010422e877d1afe155c2808a81142e048c09383fd209e159a088c07102ce03d407f8caf14cd03fe09a800302ce03d407f81b301ea059c54240ff82ce03d40388a6701ea03fc207903b0a3a3b1c22e8f810866059c0629037000604d4155843d0e6e1cc4376874d0e520444853827b1d0a34c438980cb033a07bc0f384bb08e611e42e684a9122a114417a4111a07614547c08003055604d44958a9109fe322413d814281ff40ec28a80ff04f605cc00182ab026a157c0628ec7022219bc0418531086601640c480a91dca0ab40bf40ff81ea059c07f417f826a000c0b380f5018a40dc21e87370e9a1ccc64d903b0abe0aac33780830a5e14542198059150a3b9c7d28c890c9e18bc13d817e8313000c07a80c5047606420b9c0f5018a059c540411181ea03140b3813500060aac2af85b509da1dbc04188e11502194454240f58b9603d40b9811081eb172c07a4173807a3c4c75b80c50bc603d607a80c502e617f475b844d185214040018135055603246338d8504ba05743ad8735181905ce6148501000620cc09a40f581ea32bc21c84fb013e04447d1858a8223000c0388413007a031415581350abe06a43998bdb04c20d0404185a717c503d62e5806f09f606b2062c0f502e6059c0da80c5124a0372062c0f502e606d438e80411882366428f800305560624062842f0e2a059c09a8a1714fe249421082610476155c781811104f62a1c66e85a304aa18cc26283590fc906d607a818902ce000c09a8a850367129450b418982e603d40b380030556421c657903b04f6145407fc003026a2a146448261031103d607a841708f605cc2178ceb02e603d4095803d082e0f4c2808003026a0aac07f88f704ba1d6c4d7412b807a3c1c09540f58bfa03d40d7c0030556135a07ac17318b2027c7c0842f007a104c2a083d301b203d20b9c16700e2299c2e581730bfa06b60388bdb000601c43ec813517c23b7413087330eb633c428080911bce18d45ab4173a142059c1b484130b6205cc01e8301086a01c46758483130e35346144173835a01c40b98bdb000604d413080710fb201c47cc8413007a000c09a839b0682338a0d6cfb502e70da40b3c167000604d4131802900f205cc7f881ba82cf059c001813504c600a403e86a70e6601e40b981a980e239da0b3c07902ce10dc0b981350006355435686ed00e20aac0d6809f01960dfc5f0898718963d64786827b07320e6c0558be31c22196c0d4862f1a4106b609a800305b208fc0de802900e23d6413d8bdb0e5a2f8c2d386f282e704d40018173035e059c6aa86ad0ebe098c01481ad0bc635fc280856707ea1e2a0d7c00302e604d40b38263005206b40d98ff1035d06ce38e801b081e39ec1e9854506e506be28f842f0e2a24e456f85570e5a044457341ad80523fca0b9c16702e632bc09a80031aaa1a9c3998ee31821064e2ac8ef283131dac3778cc082cf000c0168415026b01c409a816713d104d60b380e1029637c40b3813500060da419d87490ec1) (ReplayFast.packedGroup 6 0x4c020800b00923a940018047076e0304208800b0aa60df41508035093d01260018047017e299a01ac1fd09da130c26590608027010400581bb06fe107c009837f00e21f04001803516ad010600582d900160384005804906fe000c02380c11b0601c40058ac9001601241bf8003008e3b743988c370e66326c20f80030182017c846824300823f6c04c827b1af6020c17f8fe504ba140416485f50759020e0388a711dd22c9a024c049001601c40418baf15a22fb421087c116ba02447a08a6e810701c40058bdf00e2012400580830116048c55c408b8826024476e841f21021ccc038800300721e844a7808b06821e3a045c2610f41020e20f80710092002c0418ab91e82284a041c04900163b7439986a71cf201c452a891904c20bfc3c740498092016e00582d88093012470e80028093002c20f801389aa0da2005c0031bc6004c04580b30092002c60f8c1b010603b402d40838116012405980130016307c5e38b9b183610a457440138006378c0418013011602cc024800b02ea1d845c040838006378c009808b0092002c0ba84d48027000c0418de3011602cc024800b00062e7c5278b811746426407a8edd00260fdc55940838006378c045800b0006020c54a909915de1f040488b7681070124059808b0016000c041909901da016c54740838092022c0058175016610f43998cf101d6000c06e80c704f63adc07a844d01063e5c25f809116e90376024808b001605d4059800301d610f406387331d6e03d4678844d01063e5c33784f1115e037420380ef02ba05b427080ff022a073c1ef887281ff2a7c1418b1c81df1cd442c818116e9037675b8c2900a6309c1f1852d01fd0126045800b0176302c05d808b00162e5c05d808b0016305407780490177378c00140498116000c04f804900162a0a059c0030116002c05980bb1bc62e6a05dc0031bc6047c05980bb0116002c60f80031836027c0298069048618fc01881011f9a2dcc46b80dd0469047e0598003017a022c0058de3151502ce0018de30166022c0058b968167000c05d80b3016e086c26a40b3800602f45428003017a022c00580b31bc6293a059c0bb000602f404580b70016027c0298069023e427c208844d1a6e142c0598a1b0e6a05b40b18a0b0aa22832059cedd0e6202cc540411f800602dc5478a1d0166178205dc0031bc6022c0058c150176000c045800b0cf503765a286250d3d02ee05d80030116002c12240bb81de022c005800300a610bc1f18465017a027c03480bb03e62a0a05dc003017a34dc2088a828117000c029908d008d002e05d80dd0436022c2af800b087a1ccc6788c9b01d6031c07a8083023e19bc5e48bc5157e2dfc2788651034621cc75888e0823f157c07a80831d6e113408f8617179903ae0758002823f157c61480f50a023f94041400b8016047c05d8aeb000602f43bc8a8c823f047c06e812a824f14045f2411f8a8e002c00180bd01ba02ec0298a89149628640d18ee3212e1cc40088c371f7a3aac51e827b023e090c31f411f95123b8c39c86e10006047408081df0a0205743ad825d1de9002e05d80dd0016047c0938b98823f000c05e811f14a1002e06e800b0257000c02982430c7e040428082650eb5049e13280c4817b02f4173411f8436027c001805300d201840758243017a18fc54885c1023a04040d1811f03be1b7c76b411f8a2214240ae816d02c628c4520820f1ed20c0a005c0dd0176047c001805301d6090c05e863f149a283c08084751dc6140439987310eb6326c61b800b04ba3f9475e901914a5047e05d80dd043610f439987311936151c001805301d6090c05e863f020214047f285650c5e047c2d98a2102262a4a08fc00301d602f42a384ef03ee1eac3d48653209a2a4a080c0531b15037606e8c0d01ba2e6408082650202031678c86a70e6610f41f983f50189040606e8003013e012454240dd9b3a0374001809f009229fa06ecd9d01b903be20f84d481bb037420f8547000610bc6138515013e012402980691dba1cdc398874d0b0609ec077825d0202047c69b8ee1080a095412b904b04160cdc1a38b411ada28946b2410181760374077825d083e151c001842f184e145404f80491dba1cdc3a685810c9e160c13d805307c611a408f8d370202100c202866f04ae13d426f838f2096073208fc053085e0f8c2328c2700d213e40888ef9080a095c1a38d4c82230f342dd8526820314542a3841f1dba1cdc3a6858304f61ccc67880031a6e3b84202844d1f2e090c825900d148503be20f8547000610bc6138515013e012476e87370e9a16042c1838304f61ccc64d80dd0966022c17f875b1f4a14047948d370f22101434e80ef14a60e8c1dc826720961e8c2e38b4081df107c2a38003085e309c28a809f00923b7439b874d0b02160c17f873319361d6c2808ee1089a193c67880dd1f2e000c69b84051f4a18bc13d8101148616cc077410184f6412a077c00314860ee41338687027e403206ec00300a610bc1f18469184e027c02480bb011601a401c80c71b52359c83d83311dba04e42988cb11a6e3b843988797080603bc7cf87e10f8e0ffc51a40bb8116157c00180b72132037408080ed087a020c83480ba81bb000c05b808b1f520372079c0f31c99037600180b72132022c06e81111b3a296a088c5470006)))) (q (q (ReplayFast.packedGroup 6 0x10473c86a5186e001402390750315001601d80411cf21a942ac806f20d601242d580c5000a06240258c4c80df00ec1328559024610ac03780710086201c2e786a504f630dc6fc8ec50e1e01040d3818880df048c03781f3008101be01d8e7903461a9461b8e3d1d12020a01dc1b9012600cc0378d87007506e60b381b9086a06040198413090a33aa0dcc1b90556024c01980010246098474480410856068c0418e3d0d6e1d2c1c8804909de11d41c584bd08ba193c048826d039e12da0dcc0471c3a00ca0c5c435018a196c062818102ce15642af818b0b4e1904041404b880a100c21a8c37030207c42d4808318760754025403b80e201040498667007606e2101c2670df9032613182030b9d001623b816f0c663f443a38741000a30cc80e403b882600ec06483be82c7058c05e4209867604e2101c3f51b1907fe13183068097012c2138c370e3e38f461d819d04f61c0a0fec07508ee067c6da41f9830a06220fbc5e519d507ce2cd800083cb16fc7f441d386c2103c739817d0aaa19e20e6c02f019e05346cb869082fb120420640d781ae05f46888e45068a073479985c304161d0c1c981d283c7058c24a86dd03c105560aa815b0bba187a0eac34b09e9074e6a08726839b035c0be83451c8a371c18683090459042e13383450c4a05f42058e4504b2007c13380d70c4a4054159817d068a102c244828d045a3ccc12c830d0215072e0b581b4820b171c3598e5c8207040c08241c3806241ba0ddc33b011106be104828a810f10dc043412f88f604ba0c7c6230c99055e2458156829f412c20581c280d3144c22c845e80b701a402d81af07b6053a06cc0d909d206ec85686591a9a063a0ddc03f07a20f4c2dd9092831f00fc6518d6d07a900b60c78033072200b4073c091031100b6038804300ea075c0cf85870d661ad435181bb0d961afc038802d000603bc10c80cf02be039c6d0820d07f21a4a0e3c02d008608ec35841bb98d2389c73741b981de41640c4418f809201040198053031e34f463784e104ba01c424d80468007000c19c41b780062d8a0dac003167d06ce0018fb0835f000c47f41ad8006255a0d4c003132906460018a788313000c5af4181800626320bfc003148d05d60018a3882e7000c53e4167800626420a7c00313e1050e0018b8e827f000c597413980062fca09ac00312d104ce0018a748263000c5fd412d8006264a095c00317fd04a60018bf8824f000c53b412380062fc208fc003165904560018b308203000c59540ff800628a207ac003166503ce0018b0681df000c59440ed80062fd2075c00313e503a60018bfc81c3000c5da40dd80062e42063c003171903160018bf68183000c4c540bf8006263a05ec00315f102ee0018b608167000c5b3409f80062d2204cc00314c9022e0018bd08107000c5e74071800627ba034c00313c9016e001890280a7000c56a404980062fba023c003176101060018b8a8067000c539401388d203ca005c00116f9000e005804100b6011c00180130002027c005837f00d201c402980330092174c5ed40698006002c1b4857b009301c40248ac880bf10e40e285951cad0126023804900b708cc00540498ef2011c024807106d2016c3e0809116ad016e001807100723c4c5ed405380e2004c5d340498006004c000837f008f002c020ce890005004e001800b1d1201041bf807100163fdc1048023006a35e4009800300be090c2d4901b0c7e3fe408e839907660c3c0988b0500621c6c0f240418016166c00140138006002c70e805f03e202dc25580130006002c2cd8e1d00be07c4099837f1af21f040388a36806b099c19f86fc8027002c0018e89081e000c038803480170124020807100f2000c000809f0026002c207837b17c1010600580030072011c1ec8f130081011e0018013001600e40388f1314dd010600180490002027c009800b081e29bc0208046809302ec001801300c20b540248013084241a460a40498016000c01c80130b4a2a12023c7df14dd004e03880031bc6002c00983910005004e00980470016000c2078d370a022f7c5f28a66808f000c005840f1df234dc25a8001013e00e437f8f13018d010637f80c68027004c5ef80130016000c2078041006b386c53340138006002c2078ef91a6e02f425a80c1006a000c2078d371df211440298069195a017c05b80390a12353417780471566293c58780fd00262e7c5a082d71919011e001840f1a6e14045f28a48806b002c01a8003081e3be4656803900a60bbc69b845100d2017c6a68509083e10f439986a7008200c403d801320690106001840f024e34da01ac0030016103c77c8d37096a030405e80351505004e0948267002500d600182431f9e04742078ef900a634dc228806900be353428080b70eb63b7412e87370e721d3437080fd0aba23ac7f585150a52322413d825705960d341cc821d03c5004e0c2834906d9002e038800b17b601c400980348067098c062401380e2107c0058003002602dc000837f09aa004c0018039006614fc0058a668067002c00980030cbe000c05b800106fe31ec0268a55123a29b476e82610eb61ccc39b87390a0233c435f86ed0dc234dc7708401080611347cb8a37032e0d14312863f144e04740b6803301d237cc0ef401380160b44009805a806b002c5f0401380e2) (q (ReplayFast.packedGroup 6 0x378c04740258082059c00180ef00d60aac04a80690272151c0378083195a0124662803103120094028812280df010400180ef00d6024c222810b031101a6020800301de10b40498069195a012478c86a5186e30cc66380d7031101ae03280470002000c07780bf018201046f181390a9a098c19a85011e323574024404380e2012c656809700de01940258139024610b42e7827b008600a4342806b202a011a04bc06f011f099409c406f80ca012c208803f0052010c21681230302059c65687f307a6012403584531c62089c41b8041069a05da035c02900921dfc0c4404b800603ba012ce6b0d4a1ca461b842d0095000e01280031bc601c2025c4750346044c2bf8e4e800701ac03080050096037c02080ed0006071c023406b9b56009609c800501da01ac025842d0a8e010406080bf195633142a486a50312011c61b8113024601bc2438167030210b41338345011e09ec04d819d02b6009406d82591a2a10142888d36811f0d140c0814f20961d0c0ce8409080a38f40418ef91a6e04440f5406f8096010465586a5186e05c40388da51aa2067413d814e80d704e4002804b01be01e40498041018202fc0768cab066a011c132806b018604f400182670f7501ae09c804b0082001407682650092103c2a3816b1a6e14043c2404b80ca10b4025804303ae00bc06080bf00d601240b886c51b4a1ab435286a90d5e06743af8c370d4636046a8804704f60a146d5813904ca3ff406283c304ce043c0c481a508ee01bc3d180cc80df0e9410f8d6880d701940258043005e01ac0238685029604e2035c16703020194216804b008601d46d5813900d6099435686a50d52173c3af8c3704f6355c0ce806f031231fc067812309ce023c07e8082811f09942a3840f005e0f1c74c84730d2a08140478beb079d023e22a84511a2a2752037c40f028d01ae403804a80cb03b4002c0050411016e1a28fb9074d012e038804b1e9e0002025c02f00b615f4025807102ce0aac04a80fa80b704e400280ec8097000402d80ea807705b40b1401786ae34bc0cd400980a603b40098009002e04e4025803b0081012e63780330a8e09940258083078e31bc01980a502460edc05c828f0356099c7ee8189059a14dc7e58d5d01dd012e6378033014a048c05c8181052642446538189033a356407782eb026e115c75a40178012004c076801720b60564041403b9c32076a004c0131c32004c02480ed006600ec09c81db008202e4132854700e60a3c3b380090106048c79c87591ffa4174062403b802603b400b905b010602dc0388049008239b43528c3302de3dc48078337033a35bc8248188802f004c2d7811a8027004c019801709f6197c020804702720984209803d00e208ec851826d027a000c40a88090a6e0f4a00bc0130066005c76080410652154c1388e131cde048c077813d00060d6c04881991bde0624050815f03421fda00bc01300660ca40098033007a023c020855304e237b46d6815d2106024407780030312005c21b90610a1e120c49940178246382c0d08e02802700ec023826301da151c0c08167002e37a4356875f1c2a140402580130092118c7614013886e011c0208de90d5a098c3af8e150a021aac3a286a90d821a9437680310a8e01cc0c0816702de01940268039090a3b84226801301de3e5c0c481c5032e0d140368e0102b5004e21b818102ce01ac0c484771d32020c0098ec680cb01040b78437008e37a4352807900e2032c11d8c6304f63a140558083033a07142128d630311012e02380411bd21a9461980790246012c2078d5d1a6e03bc09e8003019605ac70581f90f69012e091804100f201cc02484ef0ca604343c9844d1dc2032a00bc03b008e098c076807900e600040388d5504761ab43528c630ebe09ec70a8501002e10dc0de90871f76020c00d802300aa3a6423983d307aa1014645825b09c6046426d4017808e098c00080711aaa1ab43af8e150a0208ec631827b0a8e1a9409180171aba03bc0328d0f1ab22d0c04140178246011c131800100e23554356875f1c2a1414281823b0dda0aec631827f050209ec35486a30d4a30cc372854700620f0403c8073018202fc02484750c623ce43298083002e00441e484331d8e1c4c10b82190b7203440c480e50626034c382403b8272104401d84370642384c8308483090e012c6f18041009206240b48079019601bc0cd813d00061ed2025c43720c2121c0c48e130092120c0b381811c7e11cc023825f08220c8403780ef029a012c19b8023032a09247dd406f8302059c41b403b8272378c09c814b00f200ec065804704be04e4277869a807704e40a5803a80cb32e40c4403b827200ec03281d90311019607780470092012c00f8f36809737a43528c331ac20cdc2a982c68077426c09c4005807600c4037804b008e3b543528c37031600ec018804b008e3b5435486a3000a00040388043047601943528c370d5a1bb43af855900de41ac0248265018202fc03a86331b1a032415d8cdf07f60ff413d827d012e040c67f81cd0311012e037843518b6145401d855920d600140f980710086201c352871f030207c4041842707ba0f1c2d486a90d461ab437280490522075c2598265006201d47fb8267076e33fc10282cb031208e423b81cd042e118403240058ab201bc83580490076) (ReplayFast.packedGroup 6 0xee01d80508107165c028404f809e0142008c0110105010e0218050802f005c028408980220222087c0111909043600881ba821737440284109996a0142083c2a700a102a60548050820b0c940284103830e014207ecd2900a103ee083805081f331ac02840f780222f0a076cd3b00a103ae028801119cd039e747805081cb1bdc02840e1996e014206ecf7f00a10366772805081af143402840d598960142069c76300a103463a88050819b30fc02840cb8022032a064cc2b00a102b6056805080af015c02840c388720142023c011008d030600885b4817f0044070409f8022027a05ec2a300a102e600883c4816f0044123404d809a014205ac0b500a102c60588050815702ac02840a7814e0142057c1c500a102960d88050813b027402840a181420142051c0a300a1026e0578050801f1ab400786a8812f00445dd40959e020142047c01105f60c141e2408180a2023424e82f70b1a0c3418481d080db014483980ac80d3349c0284011801a014414a8041010201440368035016e01c4014816100f61aac3a28011024600342ac85ab20d6031424a80488023014403680b700e200a40408479011e00340208167053206840b0878700f603bc355801100d1023e047800c812732bc028408181020622047c29500a1021e0db812908f202ea042c13f01ea047c73e81008073128c01c40819af20032036c0331c32014202ac05100aa0704053405f805e066c02883451a5d0166028808500a2016401781c50f3d0166028808100da015402c802f090e003402f81c50532322c010801b0b520f441ea8405199a14b40aa4081890e103c03ec00d00eb0504028406d80a20b8414c800c80d7014421c819280cb06c41004013854632dc00980ab004601543128f84809f349c1ac8dd08097179c1eb40398c463152017c051001a3ed4670807111da06f402a80590072120c237804f005d00e602582a3037a156447680231a4e0e9c670807104ba1dcc0248025804a00e4019404f89d2396a025ccb311da015402c840f1916049201cc02900fa1aac3a280491f060622017cd5302ce082401980470302099411d8d5518c61ab4355827b0ebe1d147dd802100363d1c0c4802f022e0122017c209004a05a40274025818a18cc1044013854632dc055802300aa3ab40a881d08003004c0004015886e0142009c0b700a100262f4818e800b01c40288025002a004c017814500a200bc01c833b001211340028101027e098c0868ddb023d0016024833b0072075c0e580050d561d14004802f089a3ddc0288ddb024500be004844d02ce012c02480ef031211dc749400580a200bc36280048097014401c8c7b0012346c0778209024606241319054806f19e4207855502f9004e0098070802b00340388015006500960388051004a1e6c019402782ea078c0b9402580e201440268037197e0024013825d08a6116400682a31a4a0d1c7d18024804f003403880510012113422b804b1dda009c0d481ad08ee0bca013c04b00e2014402680270f020144151800900a2013401b8cbf1ada198422c84531a123e5421c85a30a42021a013c07100a2013401b8cbf00963e54105802701aa21e40328e11054a149467e823680cb01c4028804d0f01012e038800908ae01e4226804a805f020478c802f020100e602880b7008d00c670581a10305000e0018288802b15ec028400b82e206d2004c00300a20054032806b00720f441ea8401080a00cc6f1805118f600e405b804d0062002409a800b02de39ac35586df001a0a8c43c8dff033a0a9c67e8e0d00d900260018de904be1ab4355875f0dbe00242808051016e000402682a310f23e8c6ff819d072e33f4036811d010601d406e8d9b0285020e32d808880eb05bc0ef406580ca0122037c345017501ae0018051001201ac001806500120cec02880b70002011c020804904120424044803320ea0312035c1c910f101962078ef88027014405b801280a7014c0bf816501e5014e029817502be03fa029c16502c202f2028c00300a5012e00180090676012409c803302460994086403584120032008c5590e8a1b7c15580951b62077c226811d04ce27541018035035e007c76583530021010e21b81c50496414201dc0231ba100b6001833b00110056057804d196e0022006c0030011001612e813104c61af40994003801a012400280ed001a000c049802c801b000c01980431b0e010400a8091001a0194216803b0096039c23b80cf033e052436786b71aae01c2025ce1d00850056077800da10601040488065027200340c4401181ee03e406a8fe2801b0034008842d002a0032021d0a30085003623b8547085a0414066800d0da24072021c04b0082010c09c818d04f21382025c065008e03bc0488189019e067c80e8c311c75010e0238065085a151c02580ef0082010c073404b80ca12940008070802b00546d1404383fa004440f40259a2a06fc2e8400380ca0094021800301de01c40148051008e360435986a70096419c736818918e60102025c00301de012c734804880d332b402440519b56012e0258cad00ca0094021800302720124077854700a20104662901703110146032802500e200a400180ef02ce0604216804300ea31cc0c4816908ee419c6d286a5033a3a6404181c301b20312012c06500d6000c0778fdb004a))) (q (q (ReplayFast.packedGroup 6 0x1840168413007a063c004804a800f0044003800b0656003c05a81ed03f607d4016807100ae08ac05680c9080e0134028400f8cde002c0478007065601c401c400b805a19bc009804700160e6c0038017018214c429b8093001e006c2268095004e004405a8029005e01e433780188037004c003804700160e6c00b8537001e00bc33780c10a620f5400f80950b2601aa00bc01300f2011c005839b000e004400b83330a7214cc00780b500420f541e78071003a006c2008403080a08ac06b803301be03640284021800e0ccc337905e8033008437d80e5010e01ec3558745010a006474981308033009c03c80e500f61a94619808700e6011c0ff808b01763a646e280e9033a0332007c02700f2004403080c70286010c00780670b6e0c1a009c007002614e429b8017804a1922009c0070cde30a401f8013002e237a009c0270266004407a802f024e022405a802b032219bc0608531012602641e38045017a1564009806b02ea03941028077019e006473e400b800e08e400880350a6e30a4012800b007e233a005c027008e002c09880af0d8a1ab43768f0a804b19bc00b400b804a011c000826305761bac353807f19ae02d40054025804e011c04b8c290266098c01240358cde005c465402598be13da00bc02709ea00bc2764007804e00443378017000e00bc05a80b1008e003427680350ce6192437d8593055a009405280cc80430294017817900410096013800d009219bc0124021817e008201ac011000e07b401b800c80431bec332866902a600840834033804e057408480e4800f00e40008007006a005c01980b71022203c33b880a806f03f40118036806b00d401c8011007601842708351010100e601c8010806b004401a8039813601f201ac0270cde13d4337810f065a0c8c00b8035006600444148819104e084c33888131056017441240358cde043c19680331019005e008866f00aa005c0f68034802f009c0088055002e02d40f480b103de079c05280e50ffe018c41e4017804e004402a80a3008e19bc01c807d09e2026c20980170476077201cc01100aa028404e800d0072018420980750ab21344036852f01b500e6013819d000a026c06380430072003c77780ca80ab19bc02a806f0df60206066800c80fb0044030806880df0154017800d00de198c209807501ce040c28d860f06b901be05e80ea80d3004405a80f680ab0034029c0d30a5e0252026c02701620132028c66f0182216201dc01104da018201ac32f021d005e01a847080230044006806900460382008c0171b0a014c00b87c704ba004402980551dbe1aac36f86a5186609bc02880470cde030406180e1017a00ec01180ab066e06746b781e100720d3c1ac806b0df614bc267405584de00fc02980170cde015401d83590f91015606087c680a7009c028801701ca0154044816d02fe02941a2870d00a5015601380e500a209bc008825d02e2335c05786ad0c661d7c7d2809f068a00ea028c02d004e005c000866f1b0a04cc02880c101d21f1c07280f101a2031c09480bf0ca219943f74051804e19bc00b8d85026606a409680010186035403780e501e2034402a80c7056213b4028406f804e030c0088017012e011c337806f005e031c1cd81210f8a02e43da406f804e3614099825d0252009c04b803b010601ba00bc26f002e0d5c01dc03b01c1005e337815d0182005c3f1405381ba029420380a6802f145c0008053002e1f1a029c0270ff5005e013802f002d013608280e4807f009c0998633032100d626086fb0199009e013804d000202dc20780330b96018401a87b500a6120403e40358b96013401380610066000405b8047006a08ec3dc4035809a172c01380610066000405b87bf011a06142078537079e12840798081001900ce0718040804f011c01780ed006a003401f812302ce00cc013826301060622026c0f7016a0046026801081ef001402040f580c2032e002817e80c3018406540b780c204f2038c061016d019e0338070816b02d4038409b813601c2026c04d00e10216000808480db101c03640f3802a04ba013c361004d002e247800a81e3075c0e5400f801e011a077c0bd0275014e000805280b7029402d40e5800203c2071c0010365037e061859c81b7030c2d140958186025205fc0a502ad02be000813e813f000408a409780020402044c00101fd019600080f480870004079403f800203ba01cc02f015e2d0201bc069069e042a013c40f018603940bd848103a600dc0be801d01b60f5c25785550071004e05283a680230384006400f84be05fa000c047214600340008041000a018406580c30026003c656802d032204cc0008041000a018406580e1017a1564011825501d604ec021819d004d003e02380010082001411d825f005a003401a806500220312000ccad0001000e086800c800303e40198035001a157c01f802f0afa02240008501009200bc73c86ab0e8a0314091865707a9000601f800100e2000c003c23b008d000e73c86ab0e8a1ab43728265000201c4014802f01be003c003811d05ca407c001809f012e03dc05f81691cf9000e13286e3040e39e435686e5000e00040388029001e1bb43af856d1e1a0adc07183750005004600885a701a502e607d832d0171000e373800280cb1c946aa405180ca0142009c01300a1) (ReplayFast.packedGroup 2 0x16407287b4801f009c00581d70002001405b80e309de1ef2005c007008200bc006810d01890026077800c800f00340348009004e004400580b10186001c337804f017a008c054805b015a036406b80e50c42014c1bc400b804e001c337833b03ca030c03e8091082607da004c027005e005400380110cde)) (q (ReplayFast.packedGroup 1 0xa000c027000e0024005800503ae000403080910256019405980311825002600380090189000628b80270016001400081d7001a038c05b800f00be) (ReplayFast.packedGroup 0 0x10012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23415 : (runProg 6 (evenMask 217) (s23415,get4 s23415 0) p23415).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1081 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4269 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 61] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [24, 58] 1 0 (by decide))
  have Z5922 := (m.poolC false [39] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [58] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [58] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6259 := (m.poolC false [12, 34] [58] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 43] [24] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [24] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [58] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6601 := (m.poolC false [39, 43] [24] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [58] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6629 := (m.poolC false [43, 45] [24] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6631 := (m.poolC false [43, 45] [58] 0 0 (by decide))
  have Z6632 := (m.poolC false [43, 45] [58] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h8 h18 h36 h38 h44 h48 h56 h82 h85 h94 h98 h104 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u34 := (R u98 Z1712 98)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s23415 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4918,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z827,Z6875,Z827,Z827⟩,⟨(R u101 Z1889 101),(R Z7810 u104 104),(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R Z272 u38 38),Z5349,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1157,(R (R Z7017 u44 44) u108 108),Z1157,Z1157⟩,(R u101 Z2311 101),Z3307⟩,⟨⟨Z512,(R Z5998 u104 104),Z512,Z512⟩,⟨(R u91 Z1384 91),Z7187,(R u91 Z1384 91),(R u91 Z1384 91)⟩,Z2541,Z3577⟩,⟨⟨(R u94 Z705 94),(R (R Z6573 u44 44) u108 108),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u27 Z1570 27),Z7431,(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R Z2827 u56 56),Z3866⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z5029 u48 48),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u27 Z945 27),Z6900,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 Z1962 37),Z7846,(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u121 Z3132 121)⟩,⟨⟨Z334,(R (R Z5490 u48 48) u56 56),Z334,Z334⟩,⟨(R u85 Z1189 85),Z7051,(R u85 Z1189 85),(R u85 Z1189 85)⟩,Z2368,Z3351⟩,⟨⟨Z576,(R Z6072 u104 104),Z576,Z576⟩,⟨(R u27 Z1404 27),(R (R Z7258 u44 44) u108 108),(R u27 Z1404 27),(R u27 Z1404 27)⟩,(R u116 Z2627 116),Z3652⟩,⟨⟨Z728,(R Z6626 u104 104),Z728,Z728⟩,⟨(R Z1629 u30 30),Z7481,(R Z1629 u30 30),(R Z1629 u30 30)⟩,Z2857,Z4303⟩⟩,⟨⟨⟨Z88,Z5103,Z88,Z88⟩,⟨(R u116 Z1033 116),Z6930,(R u116 Z1033 116),(R u116 Z1033 116)⟩,(R u121 Z2093 121),Z3198⟩,⟨⟨Z396,(R (R Z5689 u48 48) u56 56),Z396,Z396⟩,⟨Z1236,Z7113,Z1236,Z1236⟩,Z2411,Z3415⟩,⟨⟨(R Z615 u108 108),Z6198,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u94 Z1476 94),(R (R Z7300 u44 44) u108 108),(R u94 Z1476 94),(R u94 Z1476 94)⟩,(R u116 (R Z2698 u100 100) 116),Z3742⟩,⟨⟨Z761,(R (R Z6741 u44 44) u108 108),Z761,Z761⟩,⟨Z1651,(R (R Z7671 u44 44) u108 108),Z1651,Z1651⟩,(R u121 Z2934 121),(R Z4751 u8 8)⟩⟩,⟨⟨⟨Z141,(R Z5201 u48 48),Z141,Z141⟩,⟨(R u18 Z1108 18),Z6980,(R u18 Z1108 18),(R u18 Z1108 18)⟩,(R Z2193 u44 44),Z3251⟩,⟨⟨Z463,(R (R Z5849 u48 48) u56 56),Z463,Z463⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z7153 u44 44) u108 108),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,Z2433,Z3475⟩,⟨⟨Z673,Z6285,Z673,Z673⟩,⟨(R u94 Z1543 94),(R Z7371 u104 104),(R u94 Z1543 94),(R u94 Z1543 94)⟩,Z2758,Z3817⟩,⟨⟨(R (R Z801 u8 8) u48 48),Z6790,(R (R Z801 u8 8) u48 48),(R (R Z801 u8 8) u48 48)⟩,⟨(R (R Z1812 u97 97) u100 100),(R (R Z7780 u44 44) u108 108),(R (R Z1812 u97 97) u100 100),(R (R Z1812 u97 97) u100 100)⟩,(R u121 Z2974 121),(R (R Z4884 u8 8) u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4937,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u85 (R u65 Z868 65) 85),Z6883,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u101 Z1896 101),(R (R Z7818 u44 44) u108 108),(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R (R Z3076 u44 44) u52 52)⟩,⟨⟨(R Z294 u69 69),Z5362,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R Z1174 u21 21),Z7022,(R Z1174 u21 21),(R Z1174 u21 21)⟩,(R u101 Z2320 101),Z3313⟩,⟨⟨(R u91 Z541 91),Z6006,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1389 91),(R (R Z7195 u44 44) u108 108),(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R u116 (R u98 Z2570 98) 116),Z3591⟩,⟨⟨(R u94 Z709 94),Z6582,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R u91 Z1585 91),Z7459,(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2832,Z3880⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5040 u48 48),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u91 Z964 91),(R Z6909 u104 104),(R u91 Z964 91),(R u91 Z964 91)⟩,(R u37 Z1972 37),(R u121 Z3143 121)⟩,⟨⟨(R Z349 u69 69),Z5526,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨Z1199,Z7065,Z1199,Z1199⟩,Z2377,Z3375⟩,⟨⟨(R Z588 u44 44),(R (R Z6076 u44 44) u108 108),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u91 Z1424 91),(R (R (R Z7265 u44 44) u104 104) u108 108),(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R u116 Z2674 116),Z3665⟩,⟨⟨Z745,(R (R Z6632 u44 44) u108 108),Z745,Z745⟩,⟨(R u94 Z1634 94),Z7654,(R u94 Z1634 94),(R u94 Z1634 94)⟩,(R u116 Z2892 116),(R (R Z4657 u48 48) u56 56)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5129,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u85 Z1069 85),(R (R Z6939 u44 44) u108 108),(R u85 Z1069 85),(R u85 Z1069 85)⟩,(R u121 Z2106 121),(R u94 Z3203 94)⟩,⟨⟨(R Z404 u104 104),(R Z5728 u56 56),(R Z404 u104 104),(R Z404 u104 104)⟩,⟨Z1248,(R (R Z7138 u44 44) u108 108),Z1248,Z1248⟩,Z2416,Z3441⟩,⟨⟨Z640,Z6210,Z640,Z640⟩,⟨(R u94 Z1483 94),(R Z7335 u104 104),(R u94 Z1483 94),(R u94 Z1483 94)⟩,(R u37 Z2706 37),Z3750⟩,⟨⟨Z768,Z6759,Z768,Z768⟩,⟨(R u37 (R u1 Z1677 1) 37),Z7676,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,(R u121 Z2940 121),(R Z4766 u8 8)⟩⟩,⟨⟨⟨(R Z189 u100 100),Z5235,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u85 Z1124 85),Z7003,(R u85 Z1124 85),(R u85 Z1124 85)⟩,Z2214,Z3260⟩,⟨⟨Z481,(R Z5865 u56 56),Z481,Z481⟩,⟨(R Z1330 u30 30),Z7160,(R Z1330 u30 30),(R Z1330 u30 30)⟩,Z2471,Z3545⟩,⟨⟨Z680,(R Z6464 u104 104),Z680,Z680⟩,⟨(R u94 Z1549 94),(R (R Z7377 u44 44) u108 108),(R u94 Z1549 94),(R u94 Z1549 94)⟩,(R (R Z2777 u38 38) u56 56),Z3824⟩,⟨⟨Z808,(R (R Z6849 u44 44) u108 108),Z808,Z808⟩,⟨(R Z1817 u97 97),Z7788,(R Z1817 u97 97),(R Z1817 u97 97)⟩,(R u121 Z2978 121),(R (R Z4894 u8 8) u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4950,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u18 Z892 18),Z6889,(R u18 Z892 18),(R u18 Z892 18)⟩,⟨(R u101 (R u98 Z1937 98) 101),(R (R Z7825 u44 44) u108 108),(R u101 (R u98 Z1937 98) 101),(R u101 (R u98 Z1937 98) 101)⟩,(R u116 Z3096 116)⟩,⟨⟨(R Z298 u69 69),Z5372,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u85 Z1178 85),Z7029,(R u85 Z1178 85),(R u85 Z1178 85)⟩,(R (R Z2350 u38 38) u48 48),Z3317⟩,⟨⟨(R u91 Z550 91),Z6030,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1394,Z7200,Z1394,Z1394⟩,(R u116 (R u98 Z2581 98) 116),Z3613⟩,⟨⟨(R u94 Z713 94),(R (R (R Z6604 u44 44) u104 104) u108 108),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R u91 Z1592 91),(R Z7467 u104 104),(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2840,Z3886⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z5061,(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨(R u91 Z973 91),Z6915,(R u91 Z973 91),(R u91 Z973 91)⟩,(R u101 Z1996 101),Z3166⟩,⟨⟨Z381,(R Z5591 u48 48),Z381,Z381⟩,⟨Z1206,(R (R Z7075 u44 44) u108 108),Z1206,Z1206⟩,Z2381,Z3382⟩,⟨⟨Z593,Z6124,Z593,Z593⟩,⟨(R u91 Z1428 91),(R Z7270 u104 104),(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R u116 Z2680 116),Z3689⟩,⟨⟨Z752,Z6672,Z752,Z752⟩,⟨Z1642,(R (R (R Z7660 u44 44) u104 104) u108 108),Z1642,Z1642⟩,Z2900,(R Z4695 u56 56)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5141 u48 48),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u85 Z1081 85),Z6944,(R u85 Z1081 85),(R u85 Z1081 85)⟩,(R u98 Z2148 98),Z3219⟩,⟨⟨(R u1 Z415 1),(R Z5737 u48 48),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1253,Z7143,Z1253,Z1253⟩,Z2424,Z3449⟩,⟨⟨Z660,Z6258,Z660,Z660⟩,⟨(R u94 Z1529 94),Z7340,(R u94 Z1529 94),(R u94 Z1529 94)⟩,(R u101 Z2734 101),Z3763⟩,⟨⟨Z773,Z6770,Z773,Z773⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u100 100),(R Z7770 u104 104),(R (R u98 (R Z1760 u97 97) 98) u100 100),(R (R u98 (R Z1760 u97 97) 98) u100 100)⟩,(R u121 Z2945 121),(R (R Z4809 u8 8) u56 56)⟩⟩,⟨⟨⟨(R Z193 u100 100),(R Z5285 u48 48),(R Z193 u100 100),(R Z193 u100 100)⟩,⟨(R u85 Z1131 85),Z7008,(R u85 Z1131 85),(R u85 Z1131 85)⟩,(R Z2221 u108 108),Z3265⟩,⟨⟨Z500,Z5907,Z500,Z500⟩,⟨(R u27 Z1363 27),Z7172,(R u27 Z1363 27),(R u27 Z1363 27)⟩,(R Z2485 u104 104),Z3563⟩,⟨⟨Z689,Z6472,Z689,Z689⟩,⟨Z1553,Z7383,Z1553,Z1553⟩,Z2800,Z3841⟩,⟨⟨Z814,(R Z6860 u104 104),Z814,Z814⟩,⟨(R (R (R u36 (R Z1844 u34 34) 36) u44 44) u52 52),(R (R (R Z7798 u44 44) u104 104) u108 108),(R (R (R u36 (R Z1844 u34 34) 36) u44 44) u52 52),(R (R (R u36 (R Z1844 u34 34) 36) u44 44) u52 52)⟩,(R u121 Z2982 121),(R Z4901 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4984 u48 48),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u18 Z905 18),Z6895,(R u18 Z905 18),(R u18 Z905 18)⟩,⟨(R u101 Z1941 101),(R (R Z7832 u44 44) u108 108),(R u101 Z1941 101),(R u101 Z1941 101)⟩,(R u57 Z3112 57)⟩,⟨⟨(R Z323 u8 8),(R Z5402 u48 48),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1184,Z7041,Z1184,Z1184⟩,(R (R Z2355 u38 38) u48 48),Z3333⟩,⟨⟨(R u91 Z558 91),Z6065,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1398 27),Z7232,(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R Z2618 u52 52),Z3618⟩,⟨⟨(R u94 Z717 94),(R Z6612 u104 104),(R u94 Z717 94),(R u94 Z717 94)⟩,⟨Z1606,(R (R Z7472 u44 44) u108 108),Z1606,Z1606⟩,Z2853,(R Z4239 u56 56)⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z5076,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z989,(R Z6924 u104 104),Z989,Z989⟩,(R u101 Z2000 101),(R u94 Z3188 94)⟩,⟨⟨Z387,(R Z5635 u48 48),Z387,Z387⟩,⟨(R (R Z1225 u8 8) u56 56),Z7109,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,(R Z2403 u48 48),Z3388⟩,⟨⟨Z605,(R (R Z6142 u44 44) u108 108),Z605,Z605⟩,⟨(R (R Z1469 u21 21) u30 30),(R (R Z7276 u44 44) u108 108),(R (R Z1469 u21 21) u30 30),(R (R Z1469 u21 21) u30 30)⟩,(R u116 Z2688 116),Z3696⟩,⟨⟨Z757,Z6725,Z757,Z757⟩,⟨(R u94 Z1647 94),(R Z7665 u104 104),(R u94 Z1647 94),(R u94 Z1647 94)⟩,(R u57 Z2929 57),(R Z4735 u8 8)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5174 u48 48) u56 56),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u85 (R Z1093 u69 69) 85),(R (R Z6975 u44 44) u108 108),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,(R u98 Z2163 98),Z3240⟩,⟨⟨(R u65 Z441 65),(R Z5834 u56 56),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z7149 u104 104),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,Z2429,Z3465⟩,⟨⟨(R Z669 u69 69),(R (R Z6266 u44 44) u108 108),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u94 Z1535 94),Z7365,(R u94 Z1535 94),(R u94 Z1535 94)⟩,(R u101 (R u85 Z2742 85) 101),Z3810⟩,⟨⟨Z778,Z6776,Z778,Z778⟩,⟨Z1765,(R Z7775 u104 104),Z1765,Z1765⟩,(R u57 Z2950 57),(R Z4857 u8 8)⟩⟩,⟨⟨⟨Z247,(R Z5333 u48 48),Z247,Z247⟩,⟨(R u94 Z1141 94),(R Z7013 u104 104),(R u94 Z1141 94),(R u94 Z1141 94)⟩,(R u37 Z2291 37),Z3292⟩,⟨⟨Z508,Z5966,Z508,Z508⟩,⟨(R u91 Z1379 91),(R Z7180 u104 104),(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R u121 Z2516 121),Z3569⟩,⟨⟨(R u94 Z700 94),(R Z6569 u104 104),(R u94 Z700 94),(R u94 Z700 94)⟩,⟨(R u27 Z1560 27),Z7425,(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z2804,Z3860⟩,⟨⟨Z821,(R (R Z6866 u44 44) u108 108),Z821,Z821⟩,⟨(R u37 Z1882 37),(R Z7803 u104 104),(R u37 Z1882 37),(R u37 Z1882 37)⟩,(R u57 (R u27 Z3014 27) 57),Z4905⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4919,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z829,Z6876,Z829,Z829⟩,⟨(R u101 Z1891 101),(R Z7815 u104 104),(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z287,Z5352,Z287,Z287⟩,⟨Z1158,(R (R Z7019 u44 44) u108 108),Z1158,Z1158⟩,(R u101 Z2313 101),Z3308⟩,⟨⟨(R u27 Z518 27),(R Z5999 u104 104),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1385 91),Z7190,(R u91 Z1385 91),(R u91 Z1385 91)⟩,(R u18 Z2548 18),Z3578⟩,⟨⟨Z706,(R (R Z6574 u44 44) u108 108),Z706,Z706⟩,⟨(R u27 Z1571 27),Z7432,(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R Z2829 u56 56),Z3868⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z5036 u48 48),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u27 Z947 27),Z6901,(R u27 Z947 27),(R u27 Z947 27)⟩,(R u37 Z1969 37),(R u121 Z3136 121)⟩,⟨⟨Z335,(R Z5493 u48 48),Z335,Z335⟩,⟨(R u85 Z1190 85),Z7059,(R u85 Z1190 85),(R u85 Z1190 85)⟩,Z2369,Z3353⟩,⟨⟨Z579,(R (R Z6073 u44 44) u108 108),Z579,Z579⟩,⟨(R u91 Z1421 91),Z7259,(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R u116 Z2630 116),Z3658⟩,⟨⟨Z733,(R (R Z6629 u44 44) u108 108),Z733,Z733⟩,⟨(R Z1630 u30 30),Z7486,(R Z1630 u30 30),(R Z1630 u30 30)⟩,Z2858,Z4327⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5108 u48 48),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u116 Z1034 116),Z6931,(R u116 Z1034 116),(R u116 Z1034 116)⟩,(R u121 Z2096 121),(R u94 Z3199 94)⟩,⟨⟨(R Z401 u104 104),(R Z5690 u48 48),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1237,Z7115,Z1237,Z1237⟩,Z2412,Z3432⟩,⟨⟨(R Z616 u108 108),Z6200,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u94 Z1477 94),Z7301,(R u94 Z1477 94),(R u94 Z1477 94)⟩,(R u116 (R Z2699 u100 100) 116),Z3743⟩,⟨⟨Z764,Z6745,Z764,Z764⟩,⟨Z1652,(R (R Z7672 u44 44) u108 108),Z1652,Z1652⟩,(R u121 Z2936 121),(R Z4753 u8 8)⟩⟩,⟨⟨⟨(R u36 Z161 36),(R Z5215 u48 48),(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z1111,Z6981,Z1111,Z1111⟩,(R Z2195 u44 44),Z3257⟩,⟨⟨Z471,(R Z5850 u48 48),Z471,Z471⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z7155 u44 44) u108 108),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,Z2434,Z3491⟩,⟨⟨Z675,(R Z6318 u104 104),Z675,Z675⟩,⟨(R u94 Z1544 94),(R Z7372 u104 104),(R u94 Z1544 94),(R u94 Z1544 94)⟩,Z2762,Z3818⟩,⟨⟨(R (R Z802 u8 8) u48 48),Z6791,(R (R Z802 u8 8) u48 48),(R (R Z802 u8 8) u48 48)⟩,⟨(R (R Z1813 u97 97) u100 100),(R (R Z7781 u44 44) u108 108),(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,(R u121 Z2975 121),(R (R (R Z4885 u8 8) u48 48) u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z4941,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u85 (R u65 Z875 65) 85),Z6884,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u101 Z1901 101),(R (R Z7820 u44 44) u108 108),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R (R Z3077 u44 44) u52 52)⟩,⟨⟨(R Z295 u69 69),(R Z5366 u48 48),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u85 Z1175 85),Z7024,(R u85 Z1175 85),(R u85 Z1175 85)⟩,(R u101 Z2322 101),Z3314⟩,⟨⟨(R u91 Z544 91),Z6010,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1390 91),Z7196,(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R u98 Z2573 98),Z3593⟩,⟨⟨Z710,(R (R (R Z6601 u44 44) u104 104) u108 108),Z710,Z710⟩,⟨(R u91 Z1586 91),(R (R (R Z7461 u44 44) u104 104) u108 108),(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2834,Z3881⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5041 u48 48),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u91 Z967 91),(R (R Z6910 u44 44) u108 108),(R u91 Z967 91),(R u91 Z967 91)⟩,(R u37 Z1973 37),(R u121 Z3144 121)⟩,⟨⟨(R Z350 u69 69),Z5529,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1201,Z7066,Z1201,Z1201⟩,Z2378,Z3376⟩,⟨⟨(R Z590 u44 44),Z6082,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u91 Z1425 91),(R Z7266 u104 104),(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R u116 Z2675 116),Z3666⟩,⟨⟨Z747,(R (R Z6642 u44 44) u108 108),Z747,Z747⟩,⟨(R u94 Z1635 94),Z7655,(R u94 Z1635 94),(R u94 Z1635 94)⟩,Z2894,(R (R Z4659 u48 48) u56 56)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z5131 u48 48),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u85 Z1070 85),Z6940,(R u85 Z1070 85),(R u85 Z1070 85)⟩,(R Z2112 u97 97),(R u94 Z3204 94)⟩,⟨⟨(R Z405 u104 104),(R (R Z5734 u48 48) u56 56),(R Z405 u104 104),(R Z405 u104 104)⟩,⟨Z1249,Z7139,Z1249,Z1249⟩,Z2417,Z3443⟩,⟨⟨Z642,Z6226,Z642,Z642⟩,⟨(R u85 Z1487 85),(R (R Z7336 u44 44) u108 108),(R u85 Z1487 85),(R u85 Z1487 85)⟩,(R u37 Z2708 37),Z3754⟩,⟨⟨Z770,Z6761,Z770,Z770⟩,⟨(R u37 (R u1 Z1678 1) 37),Z7679,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,(R u121 Z2941 121),(R (R Z4777 u8 8) u48 48)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z5240 u48 48),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u85 Z1125 85),Z7004,(R u85 Z1125 85),(R u85 Z1125 85)⟩,(R Z2217 u108 108),Z3262⟩,⟨⟨Z484,(R Z5869 u56 56),Z484,Z484⟩,⟨(R u94 Z1345 94),Z7161,(R u94 Z1345 94),(R u94 Z1345 94)⟩,Z2477,Z3546⟩,⟨⟨Z682,(R (R Z6466 u44 44) u108 108),Z682,Z682⟩,⟨(R u94 Z1550 94),(R (R Z7378 u44 44) u108 108),(R u94 Z1550 94),(R u94 Z1550 94)⟩,(R Z2778 u38 38),Z3825⟩,⟨⟨Z810,Z6850,Z810,Z810⟩,⟨(R u36 Z1825 36),Z7789,(R u36 Z1825 36),(R u36 Z1825 36)⟩,(R u121 Z2979 121),(R (R Z4898 u8 8) u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4959 u48 48),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u18 Z894 18),Z6892,(R u18 Z894 18),(R u18 Z894 18)⟩,⟨(R u101 (R u98 Z1938 98) 101),(R (R Z7826 u44 44) u108 108),(R u101 (R u98 Z1938 98) 101),(R u101 (R u98 Z1938 98) 101)⟩,(R Z3101 u108 108)⟩,⟨⟨Z300,(R (R Z5399 u48 48) u56 56),Z300,Z300⟩,⟨Z1180,Z7030,Z1180,Z1180⟩,(R (R Z2351 u38 38) u48 48),Z3319⟩,⟨⟨(R u91 Z554 91),Z6032,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1395 27),Z7229,(R u27 Z1395 27),(R u27 Z1395 27)⟩,(R u98 Z2584 98),Z3614⟩,⟨⟨(R u94 Z714 94),(R Z6606 u104 104),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R u91 Z1596 91),(R (R Z7468 u44 44) u108 108),(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2841,(R (R Z4023 u8 8) u48 48)⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z5065,(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨(R u91 Z977 91),Z6917,(R u91 Z977 91),(R u91 Z977 91)⟩,(R u101 Z1997 101),Z3172⟩,⟨⟨Z382,Z5595,Z382,Z382⟩,⟨Z1212,Z7079,Z1212,Z1212⟩,Z2382,Z3384⟩,⟨⟨Z596,Z6134,Z596,Z596⟩,⟨(R u91 Z1429 91),(R Z7271 u104 104),(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R u116 Z2682 116),Z3690⟩,⟨⟨Z753,Z6713,Z753,Z753⟩,⟨(R u94 Z1643 94),(R Z7661 u104 104),(R u94 Z1643 94),(R u94 Z1643 94)⟩,(R u116 Z2903 116),(R Z4711 u56 56)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5158 u48 48),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z6945,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,(R u98 Z2152 98),Z3233⟩,⟨⟨(R u1 Z417 1),(R Z5747 u56 56),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1254,Z7144,Z1254,Z1254⟩,Z2425,Z3454⟩,⟨⟨(R Z665 u69 69),Z6259,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u94 Z1532 94),Z7341,(R u94 Z1532 94),(R u94 Z1532 94)⟩,(R u101 (R u85 Z2736 85) 101),Z3784⟩,⟨⟨Z774,(R (R Z6772 u44 44) u108 108),Z774,Z774⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u100 100),(R Z7771 u104 104),(R (R u98 (R Z1761 u97 97) 98) u100 100),(R (R u98 (R Z1761 u97 97) 98) u100 100)⟩,Z2946,(R (R Z4834 u8 8) u56 56)⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R (R Z5294 u48 48) u56 56),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u94 Z1135 94),(R (R (R Z7009 u44 44) u104 104) u108 108),(R u94 Z1135 94),(R u94 Z1135 94)⟩,Z2276,Z3268⟩,⟨⟨Z501,(R Z5922 u104 104),Z501,Z501⟩,⟨(R u27 Z1365 27),Z7173,(R u27 Z1365 27),(R u27 Z1365 27)⟩,(R (R Z2486 u104 104) u108 108),Z3564⟩,⟨⟨(R Z694 u30 30),Z6474,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u27 Z1554 27),Z7385,(R u27 Z1554 27),(R u27 Z1554 27)⟩,Z2801,Z3854⟩,⟨⟨Z816,(R Z6861 u104 104),Z816,Z816⟩,⟨(R u37 Z1879 37),(R (R (R Z7800 u44 44) u104 104) u108 108),(R u37 Z1879 37),(R u37 Z1879 37)⟩,Z2999,(R Z4902 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4995 u48 48),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u18 Z906 18),Z6896,(R u18 Z906 18),(R u18 Z906 18)⟩,⟨(R u37 Z1959 37),Z7834,(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u57 Z3117 57)⟩,⟨⟨(R Z324 u8 8),Z5416,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u85 Z1186 85),(R Z7045 u104 104),(R u85 Z1186 85),(R u85 Z1186 85)⟩,Z2356,Z3337⟩,⟨⟨Z560,Z6066,Z560,Z560⟩,⟨(R u27 Z1399 27),Z7233,(R u27 Z1399 27),(R u27 Z1399 27)⟩,(R u116 Z2621 116),Z3619⟩,⟨⟨Z719,(R Z6620 u104 104),Z719,Z719⟩,⟨Z1626,Z7476,Z1626,Z1626⟩,Z2854,Z4269⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5077,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u18 Z1001 18),(R (R Z6925 u44 44) u108 108),(R u18 Z1001 18),(R u18 Z1001 18)⟩,(R Z2009 u104 104),(R u94 Z3194 94)⟩,⟨⟨Z390,(R Z5636 u48 48),Z390,Z390⟩,⟨(R (R Z1227 u8 8) u56 56),(R Z7110 u104 104),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,(R Z2404 u48 48),Z3390⟩,⟨⟨Z608,(R (R Z6144 u44 44) u108 108),Z608,Z608⟩,⟨(R Z1470 u30 30),Z7280,(R Z1470 u30 30),(R Z1470 u30 30)⟩,(R u116 Z2691 116),Z3706⟩,⟨⟨Z758,Z6726,Z758,Z758⟩,⟨(R u94 Z1648 94),(R (R Z7667 u44 44) u108 108),(R u94 Z1648 94),(R u94 Z1648 94)⟩,(R u121 Z2930 121),(R Z4736 u8 8)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5175 u48 48),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z6976,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,(R Z2166 u108 108),Z3245⟩,⟨⟨(R u65 Z450 65),(R Z5841 u48 48),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z7150 u104 104),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,Z2430,Z3469⟩,⟨⟨(R Z670 u69 69),(R (R Z6268 u44 44) u108 108),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u94 Z1537 94),Z7367,(R u94 Z1537 94),(R u94 Z1537 94)⟩,(R u101 (R u85 Z2745 85) 101),Z3811⟩,⟨⟨Z780,Z6777,Z780,Z780⟩,⟨(R u36 Z1773 36),(R (R Z7776 u44 44) u108 108),(R u36 Z1773 36),(R u36 Z1773 36)⟩,(R u57 Z2951 57),(R Z4858 u8 8)⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),Z5340,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1148,(R Z7014 u104 104),Z1148,Z1148⟩,(R u101 Z2304 101),Z3299⟩,⟨⟨Z509,Z5982,Z509,Z509⟩,⟨(R u91 Z1380 91),(R (R Z7181 u44 44) u108 108),(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R u121 Z2519 121),Z3572⟩,⟨⟨Z701,(R Z6570 u104 104),Z701,Z701⟩,⟨(R u27 Z1564 27),(R Z7426 u104 104),(R u27 Z1564 27),(R u27 Z1564 27)⟩,Z2805,Z3861⟩,⟨⟨Z823,(R (R Z6867 u44 44) u108 108),Z823,Z823⟩,⟨(R u37 Z1883 37),(R Z7805 u104 104),(R u37 Z1883 37),(R u37 Z1883 37)⟩,(R u57 (R u27 Z3015 27) 57),Z4908⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4930 u48 48),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z830,Z6881,Z830,Z830⟩,⟨(R u101 Z1892 101),(R Z7816 u104 104),(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R (R Z3073 u44 44) u52 52)⟩,⟨⟨Z288,(R Z5356 u48 48),Z288,Z288⟩,⟨Z1167,(R (R Z7020 u44 44) u108 108),Z1167,Z1167⟩,(R u101 Z2316 101),Z3310⟩,⟨⟨(R u27 Z522 27),(R (R Z6002 u44 44) u108 108),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1387 91),Z7193,(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R u18 Z2559 18),Z3579⟩,⟨⟨(R u94 Z707 94),(R (R Z6575 u44 44) u108 108),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u27 Z1572 27),(R Z7453 u104 104),(R u27 Z1572 27),(R u27 Z1572 27)⟩,(R Z2830 u56 56),Z3874⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5038 u48 48) u56 56),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u27 Z953 27),Z6902,(R u27 Z953 27),(R u27 Z953 27)⟩,(R u37 Z1970 37),(R u121 Z3137 121)⟩,⟨⟨(R Z347 u69 69),(R Z5514 u48 48),(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1193,(R Z7060 u104 104),Z1193,Z1193⟩,Z2374,Z3372⟩,⟨⟨Z586,(R (R Z6074 u44 44) u108 108),Z586,Z586⟩,⟨(R u91 Z1422 91),Z7263,(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2633,Z3661⟩,⟨⟨Z735,(R (R Z6630 u44 44) u108 108),Z735,Z735⟩,⟨Z1631,(R Z7652 u104 104),Z1631,Z1631⟩,(R u116 Z2886 116),(R Z4407 u56 56)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5115,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u116 Z1035 116),Z6934,(R u116 Z1035 116),(R u116 Z1035 116)⟩,(R u121 Z2100 121),(R u94 Z3200 94)⟩,⟨⟨(R Z402 u104 104),Z5699,(R Z402 u104 104),(R Z402 u104 104)⟩,⟨Z1239,Z7116,Z1239,Z1239⟩,Z2414,Z3433⟩,⟨⟨(R Z617 u108 108),(R Z6202 u104 104),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u94 (R u85 Z1481 85) 94),Z7304,(R u94 (R u85 Z1481 85) 94),(R u94 (R u85 Z1481 85) 94)⟩,Z2700,Z3746⟩,⟨⟨Z765,Z6749,Z765,Z765⟩,⟨Z1657,Z7673,Z1657,Z1657⟩,(R u121 Z2937 121),(R Z4757 u8 8)⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z5218 u56 56),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u18 Z1114 18),(R Z7001 u104 104),(R u18 Z1114 18),(R u18 Z1114 18)⟩,Z2207,Z3258⟩,⟨⟨Z475,(R Z5851 u48 48),Z475,Z475⟩,⟨Z1307,(R (R Z7156 u44 44) u108 108),Z1307,Z1307⟩,Z2464,Z3495⟩,⟨⟨Z676,(R (R Z6322 u44 44) u108 108),Z676,Z676⟩,⟨(R u94 Z1547 94),(R Z7375 u104 104),(R u94 Z1547 94),(R u94 Z1547 94)⟩,(R (R Z2774 u38 38) u56 56),Z3820⟩,⟨⟨(R (R Z803 u8 8) u48 48),(R Z6821 u104 104),(R (R Z803 u8 8) u48 48),(R (R Z803 u8 8) u48 48)⟩,⟨(R (R Z1814 u97 97) u100 100),Z7782,(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,(R u121 Z2976 121),(R (R Z4887 u8 8) u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4945 u48 48),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u18 Z885 18),Z6885,(R u18 Z885 18),(R u18 Z885 18)⟩,⟨(R u101 (R (R Z1904 u69 69) u97 97) 101),(R (R Z7821 u44 44) u108 108),(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u101 (R (R Z1904 u69 69) u97 97) 101)⟩,(R u116 Z3089 116)⟩,⟨⟨(R Z296 u69 69),Z5370,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u85 Z1176 85),Z7025,(R u85 Z1176 85),(R u85 Z1176 85)⟩,Z2325,Z3315⟩,⟨⟨(R u91 Z546 91),Z6020,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1392 91),Z7197,(R u91 Z1392 91),(R u91 Z1392 91)⟩,(R u116 Z2578 116),Z3595⟩,⟨⟨(R u94 Z711 94),(R (R (R Z6602 u44 44) u104 104) u108 108),(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R u91 Z1590 91),(R Z7462 u104 104),(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2836,Z3882⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),(R Z5052 u56 56),(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨(R u91 Z970 91),Z6911,(R u91 Z970 91),(R u91 Z970 91)⟩,(R u37 Z1974 37),Z3155⟩,⟨⟨(R Z352 u69 69),(R Z5535 u48 48),(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1202,Z7070,Z1202,Z1202⟩,Z2379,Z3378⟩,⟨⟨(R Z591 u44 44),Z6094,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u91 Z1426 91),(R Z7267 u104 104),(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R u116 Z2677 116),Z3668⟩,⟨⟨Z749,(R (R Z6644 u44 44) u108 108),Z749,Z749⟩,⟨Z1640,Z7657,Z1640,Z1640⟩,(R u116 Z2896 116),(R Z4665 u48 48)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5133,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u85 Z1073 85),Z6941,(R u85 Z1073 85),(R u85 Z1073 85)⟩,Z2117,Z3205⟩,⟨⟨Z406,(R Z5735 u48 48),Z406,Z406⟩,⟨Z1251,Z7140,Z1251,Z1251⟩,Z2418,Z3445⟩,⟨⟨Z643,Z6246,Z643,Z643⟩,⟨(R u85 Z1493 85),Z7337,(R u85 Z1493 85),(R u85 Z1493 85)⟩,(R u101 Z2729 101),Z3756⟩,⟨⟨Z771,Z6763,Z771,Z771⟩,⟨(R u98 Z1755 98),Z7680,(R u98 Z1755 98),(R u98 Z1755 98)⟩,(R u121 Z2942 121),(R (R Z4792 u8 8) u48 48)⟩⟩,⟨⟨⟨(R Z191 u100 100),(R Z5251 u48 48),(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R u94 (R u85 Z1129 85) 94),Z7006,(R u94 (R u85 Z1129 85) 94),(R u94 (R u85 Z1129 85) 94)⟩,(R Z2219 u108 108),Z3263⟩,⟨⟨Z489,(R Z5870 u56 56),Z489,Z489⟩,⟨(R u94 Z1352 94),Z7165,(R u94 Z1352 94),(R u94 Z1352 94)⟩,(R (R Z2482 u104 104) u108 108),Z3550⟩,⟨⟨Z684,(R (R Z6468 u44 44) u108 108),Z684,Z684⟩,⟨(R u94 Z1551 94),(R (R Z7380 u44 44) u108 108),(R u94 Z1551 94),(R u94 Z1551 94)⟩,(R (R Z2779 u38 38) u56 56),Z3830⟩,⟨⟨Z811,Z6851,Z811,Z811⟩,⟨(R (R u36 (R Z1841 u34 34) 36) u52 52),Z7794,(R (R u36 (R Z1841 u34 34) 36) u52 52),(R (R u36 (R Z1841 u34 34) 36) u52 52)⟩,(R u121 Z2980 121),(R (R Z4899 u8 8) u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4962 u56 56),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u18 Z898 18),(R Z6893 u104 104),(R u18 Z898 18),(R u18 Z898 18)⟩,⟨(R u101 Z1939 101),(R (R Z7830 u44 44) u108 108),(R u101 Z1939 101),(R u101 Z1939 101)⟩,Z3105⟩,⟨⟨(R Z321 u8 8),(R Z5400 u48 48),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1182,Z7034,Z1182,Z1182⟩,(R (R Z2353 u38 38) u48 48),Z3321⟩,⟨⟨(R u91 Z555 91),Z6038,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u27 Z1396 27),(R Z7230 u104 104),(R u27 Z1396 27),(R u27 Z1396 27)⟩,Z2594,Z3615⟩,⟨⟨Z715,(R Z6608 u104 104),Z715,Z715⟩,⟨(R u91 Z1597 91),(R (R Z7469 u44 44) u108 108),(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2850,(R (R Z4033 u8 8) u56 56)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5066 u48 48),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u91 Z982 91),Z6920,(R u91 Z982 91),(R u91 Z982 91)⟩,(R u101 Z1998 101),(R Z3181 u30 30)⟩,⟨⟨Z384,(R Z5633 u48 48),Z384,Z384⟩,⟨(R Z1223 u56 56),Z7080,(R Z1223 u56 56),(R Z1223 u56 56)⟩,Z2398,Z3385⟩,⟨⟨Z602,(R Z6138 u104 104),Z602,Z602⟩,⟨(R u91 Z1430 91),(R (R Z7272 u44 44) u108 108),(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R u116 Z2684 116),Z3692⟩,⟨⟨Z754,Z6716,Z754,Z754⟩,⟨(R u94 Z1644 94),(R Z7662 u104 104),(R u94 Z1644 94),(R u94 Z1644 94)⟩,(R Z2909 u104 104),(R Z4733 u8 8)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5167,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u85 (R Z1091 u69 69) 85),Z6973,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,(R u98 Z2160 98),Z3234⟩,⟨⟨(R u65 Z434 65),(R Z5748 u56 56),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R (R Z7145 u44 44) u104 104) u108 108),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,Z2427,Z3456⟩,⟨⟨(R Z666 u69 69),(R Z6262 u104 104),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u94 Z1533 94),(R Z7362 u104 104),(R u94 Z1533 94),(R u94 Z1533 94)⟩,(R u101 Z2738 101),Z3787⟩,⟨⟨Z775,Z6773,Z775,Z775⟩,⟨(R (R u98 (R Z1762 u97 97) 98) u100 100),(R Z7773 u104 104),(R (R u98 (R Z1762 u97 97) 98) u100 100),(R (R u98 (R Z1762 u97 97) 98) u100 100)⟩,(R u57 Z2947 57),(R (R Z4845 u8 8) u56 56)⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R Z5296 u48 48),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u94 Z1136 94),(R Z7010 u104 104),(R u94 Z1136 94),(R u94 Z1136 94)⟩,(R u37 Z2278 37),Z3271⟩,⟨⟨Z506,Z5954,Z506,Z506⟩,⟨(R u27 Z1377 27),Z7176,(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R (R Z2487 u104 104) u108 108),Z3566⟩,⟨⟨(R Z695 u30 30),Z6482,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u27 Z1558 27),Z7389,(R u27 Z1558 27),(R u27 Z1558 27)⟩,Z2802,Z3858⟩,⟨⟨Z817,(R (R Z6863 u44 44) u108 108),Z817,Z817⟩,⟨(R u37 Z1880 37),(R (R (R Z7801 u44 44) u104 104) u108 108),(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u57 (R u27 Z3003 27) 57),(R Z4903 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4999,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u18 Z909 18),Z6898,(R u18 Z909 18),(R u18 Z909 18)⟩,⟨(R u37 Z1960 37),Z7835,(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u57 Z3118 57)⟩,⟨⟨Z331,Z5417,Z331,Z331⟩,⟨(R u85 Z1187 85),(R (R Z7046 u44 44) u108 108),(R u85 Z1187 85),(R u85 Z1187 85)⟩,Z2362,Z3339⟩,⟨⟨Z565,Z6068,Z565,Z565⟩,⟨(R u27 Z1400 27),Z7235,(R u27 Z1400 27),(R u27 Z1400 27)⟩,(R u116 Z2623 116),Z3620⟩,⟨⟨Z724,(R Z6622 u104 104),Z724,Z724⟩,⟨(R Z1627 u30 30),Z7477,(R Z1627 u30 30),(R Z1627 u30 30)⟩,Z2855,Z4271⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R Z5081 u48 48),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u116 Z1022 116),Z6926,(R u116 Z1022 116),(R u116 Z1022 116)⟩,(R (R (R (R Z2035 u8 8) u38 38) u48 48) u56 56),Z3196⟩,⟨⟨Z391,Z5674,Z391,Z391⟩,⟨Z1233,(R (R Z7111 u44 44) u108 108),Z1233,Z1233⟩,(R Z2406 u48 48),Z3412⟩,⟨⟨(R Z613 u108 108),Z6164,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R (R Z1472 u21 21) u30 30),Z7281,(R (R Z1472 u21 21) u30 30),(R (R Z1472 u21 21) u30 30)⟩,(R u116 (R Z2696 u100 100) 116),Z3716⟩,⟨⟨Z759,Z6728,Z759,Z759⟩,⟨Z1649,(R (R Z7668 u44 44) u108 108),Z1649,Z1649⟩,(R u121 Z2931 121),(R (R Z4744 u8 8) u48 48)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5176 u48 48),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1095,Z6977,Z1095,Z1095⟩,Z2170,Z3246⟩,⟨⟨Z455,(R (R Z5847 u48 48) u56 56),Z455,Z455⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z7151 u104 104),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,Z2431,Z3470⟩,⟨⟨Z671,Z6272,Z671,Z671⟩,⟨(R u94 Z1540 94),Z7368,(R u94 Z1540 94),(R u94 Z1540 94)⟩,(R u101 (R u85 Z2746 85) 101),Z3814⟩,⟨⟨Z783,(R (R Z6786 u44 44) u108 108),Z783,Z783⟩,⟨Z1791,(R (R Z7777 u44 44) u108 108),Z1791,Z1791⟩,(R u57 Z2953 57),(R (R Z4876 u8 8) u48 48)⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),Z5341,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1154,(R Z7015 u104 104),Z1154,Z1154⟩,(R u101 Z2307 101),Z3301⟩,⟨⟨Z510,Z5994,Z510,Z510⟩,⟨(R u91 Z1381 91),Z7182,(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R u121 Z2523 121),Z3574⟩,⟨⟨(R u94 Z703 94),(R Z6571 u104 104),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u27 Z1565 27),(R (R Z7427 u44 44) u108 108),(R u27 Z1565 27),(R u27 Z1565 27)⟩,Z2806,Z3863⟩,⟨⟨Z824,(R (R Z6868 u44 44) u108 108),Z824,Z824⟩,⟨(R u37 Z1885 37),(R Z7806 u104 104),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u121 (R u91 Z3029 91) 121),Z4913⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4933 u56 56),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u18 (R u1 Z833 1) 18),Z6882,(R u18 (R u1 Z833 1) 18),(R u18 (R u1 Z833 1) 18)⟩,⟨(R u101 Z1895 101),(R Z7817 u104 104),(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R Z3074 u52 52)⟩,⟨⟨Z289,Z5360,Z289,Z289⟩,⟨Z1168,(R (R Z7021 u44 44) u108 108),Z1168,Z1168⟩,(R u101 Z2317 101),Z3312⟩,⟨⟨(R u27 Z531 27),(R (R Z6004 u44 44) u108 108),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1388 91),(R Z7194 u104 104),(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R u116 Z2568 116),Z3589⟩,⟨⟨Z708,(R (R Z6576 u44 44) u108 108),Z708,Z708⟩,⟨(R u91 Z1584 91),(R (R Z7454 u44 44) u108 108),(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R Z2831 u56 56),Z3875⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R Z5039 u48 48),(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨(R u27 Z954 27),Z6908,(R u27 Z954 27),(R u27 Z954 27)⟩,(R u37 Z1971 37),(R u121 Z3142 121)⟩,⟨⟨(R Z348 u69 69),(R Z5525 u48 48),(R Z348 u69 69),(R Z348 u69 69)⟩,⟨Z1194,(R (R Z7061 u44 44) u108 108),Z1194,Z1194⟩,Z2376,Z3373⟩,⟨⟨(R Z587 u44 44),(R (R Z6075 u44 44) u108 108),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u91 Z1423 91),Z7264,(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2646,Z3663⟩,⟨⟨Z739,(R (R Z6631 u44 44) u108 108),Z739,Z739⟩,⟨(R Z1632 u30 30),(R (R Z7653 u44 44) u108 108),(R Z1632 u30 30),(R Z1632 u30 30)⟩,(R u116 Z2890 116),(R Z4539 u56 56)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z5120 u48 48),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1036 u82 82),(R Z6938 u104 104),(R Z1036 u82 82),(R Z1036 u82 82)⟩,(R u121 Z2102 121),(R u94 Z3202 94)⟩,⟨⟨(R Z403 u104 104),Z5705,(R Z403 u104 104),(R Z403 u104 104)⟩,⟨Z1247,(R Z7137 u104 104),Z1247,Z1247⟩,Z2415,Z3437⟩,⟨⟨Z621,(R (R Z6206 u44 44) u108 108),Z621,Z621⟩,⟨(R u94 (R u85 Z1482 85) 94),Z7334,(R u94 (R u85 Z1482 85) 94),(R u94 (R u85 Z1482 85) 94)⟩,(R u37 Z2703 37),Z3749⟩,⟨⟨Z766,(R (R Z6757 u44 44) u108 108),Z766,Z766⟩,⟨(R u37 (R u1 Z1672 1) 37),Z7675,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R u121 Z2939 121),(R (R Z4764 u8 8) u56 56)⟩⟩,⟨⟨⟨Z179,(R Z5228 u48 48),Z179,Z179⟩,⟨(R u94 (R u85 Z1123 85) 94),(R (R Z7002 u44 44) u108 108),(R u94 (R u85 Z1123 85) 94),(R u94 (R u85 Z1123 85) 94)⟩,Z2211,Z3259⟩,⟨⟨Z480,(R Z5852 u48 48),Z480,Z480⟩,⟨(R u18 Z1327 18),(R (R Z7157 u44 44) u108 108),(R u18 Z1327 18),(R u18 Z1327 18)⟩,Z2465,Z3540⟩,⟨⟨Z678,(R Z6462 u104 104),Z678,Z678⟩,⟨(R u94 Z1548 94),(R Z7376 u104 104),(R u94 Z1548 94),(R u94 Z1548 94)⟩,(R (R Z2776 u38 38) u56 56),Z3823⟩,⟨⟨Z805,(R (R Z6822 u44 44) u108 108),Z805,Z805⟩,⟨(R (R Z1815 u97 97) u100 100),Z7785,(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,(R u121 Z2977 121),(R (R Z4890 u8 8) u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4949,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u18 Z888 18),Z6886,(R u18 Z888 18),(R u18 Z888 18)⟩,⟨(R u101 (R u98 Z1936 98) 101),(R (R Z7824 u44 44) u108 108),(R u101 (R u98 Z1936 98) 101),(R u101 (R u98 Z1936 98) 101)⟩,(R u116 Z3093 116)⟩,⟨⟨(R Z297 u69 69),Z5371,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u85 Z1177 85),Z7028,(R u85 Z1177 85),(R u85 Z1177 85)⟩,Z2329,Z3316⟩,⟨⟨(R u91 Z548 91),Z6022,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1393 91),Z7199,(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R u116 (R u98 Z2579 98) 116),Z3596⟩,⟨⟨Z712,(R (R (R Z6603 u44 44) u104 104) u108 108),Z712,Z712⟩,⟨(R u91 Z1591 91),(R Z7465 u104 104),(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2837,Z3883⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5060,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u91 Z971 91),Z6914,(R u91 Z971 91),(R u91 Z971 91)⟩,(R u101 Z1995 101),Z3158⟩,⟨⟨Z380,(R (R Z5568 u48 48) u56 56),Z380,Z380⟩,⟨Z1203,Z7073,Z1203,Z1203⟩,Z2380,Z3380⟩,⟨⟨Z592,Z6122,Z592,Z592⟩,⟨(R u91 Z1427 91),(R Z7269 u104 104),(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R u116 Z2678 116),Z3670⟩,⟨⟨Z751,(R (R Z6646 u44 44) u108 108),Z751,Z751⟩,⟨Z1641,Z7658,Z1641,Z1641⟩,(R u116 Z2898 116),(R Z4667 u48 48)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5135,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u85 Z1079 85),Z6943,(R u85 Z1079 85),(R u85 Z1079 85)⟩,Z2124,Z3211⟩,⟨⟨(R u1 Z411 1),(R Z5736 u48 48),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1252,Z7142,Z1252,Z1252⟩,Z2420,Z3446⟩,⟨⟨Z644,Z6257,Z644,Z644⟩,⟨(R u94 Z1528 94),Z7338,(R u94 Z1528 94),(R u94 Z1528 94)⟩,(R u101 Z2732 101),Z3757⟩,⟨⟨Z772,Z6764,Z772,Z772⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u100 100),(R (R (R Z7769 u44 44) u104 104) u108 108),(R (R u98 (R Z1759 u97 97) 98) u100 100),(R (R u98 (R Z1759 u97 97) 98) u100 100)⟩,(R u121 Z2944 121),(R (R Z4806 u8 8) u48 48)⟩⟩,⟨⟨⟨(R Z192 u100 100),Z5255,(R Z192 u100 100),(R Z192 u100 100)⟩,⟨(R u94 (R u85 Z1130 85) 94),Z7007,(R u94 (R u85 Z1130 85) 94),(R u94 (R u85 Z1130 85) 94)⟩,(R Z2220 u108 108),Z3264⟩,⟨⟨Z498,(R Z5871 u56 56),Z498,Z498⟩,⟨(R Z1357 u82 82),Z7170,(R Z1357 u82 82),(R Z1357 u82 82)⟩,(R (R Z2483 u104 104) u108 108),Z3551⟩,⟨⟨Z686,Z6470,Z686,Z686⟩,⟨(R u94 Z1552 94),(R (R Z7381 u44 44) u108 108),(R u94 Z1552 94),(R u94 Z1552 94)⟩,Z2795,Z3835⟩,⟨⟨Z812,(R (R (R Z6856 u44 44) u104 104) u108 108),Z812,Z812⟩,⟨(R (R (R u36 (R Z1842 u34 34) 36) u44 44) u52 52),(R (R (R Z7797 u44 44) u104 104) u108 108),(R (R (R u36 (R Z1842 u34 34) 36) u44 44) u52 52),(R (R (R u36 (R Z1842 u34 34) 36) u44 44) u52 52)⟩,(R u121 Z2981 121),(R (R Z4900 u8 8) u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4979,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u18 Z904 18),(R (R Z6894 u44 44) u108 108),(R u18 Z904 18),(R u18 Z904 18)⟩,⟨(R u101 Z1940 101),(R (R Z7831 u44 44) u108 108),(R u101 Z1940 101),(R u101 Z1940 101)⟩,(R u57 Z3106 57)⟩,⟨⟨(R Z322 u8 8),(R Z5401 u48 48),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1183,Z7037,Z1183,Z1183⟩,(R Z2354 u38 38),Z3323⟩,⟨⟨(R u91 Z557 91),Z6054,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1397 27),(R (R Z7231 u44 44) u108 108),(R u27 Z1397 27),(R u27 Z1397 27)⟩,(R Z2616 u52 52),Z3616⟩,⟨⟨(R u94 Z716 94),(R Z6610 u104 104),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R u91 Z1598 91),(R (R Z7471 u44 44) u108 108),(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2852,(R (R Z4035 u8 8) u56 56)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5075,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z985,Z6923,Z985,Z985⟩,(R u101 Z1999 101),Z3187⟩,⟨⟨Z385,(R (R Z5634 u48 48) u56 56),Z385,Z385⟩,⟨(R (R Z1224 u8 8) u56 56),Z7081,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,Z2401,Z3386⟩,⟨⟨Z603,(R Z6140 u104 104),Z603,Z603⟩,⟨Z1447,(R (R Z7275 u44 44) u108 108),Z1447,Z1447⟩,(R u116 Z2686 116),Z3694⟩,⟨⟨Z755,(R (R Z6724 u44 44) u108 108),Z755,Z755⟩,⟨(R u94 Z1646 94),(R Z7664 u104 104),(R u94 Z1646 94),(R u94 Z1646 94)⟩,(R u57 Z2917 57),(R Z4734 u8 8)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5173 u48 48),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u85 (R Z1092 u69 69) 85),(R Z6974 u104 104),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,(R u98 Z2161 98),Z3239⟩,⟨⟨(R u65 Z437 65),(R Z5749 u56 56),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z7146 u104 104),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,Z2428,Z3463⟩,⟨⟨(R Z668 u69 69),(R Z6264 u104 104),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u94 Z1534 94),(R (R Z7363 u44 44) u108 108),(R u94 Z1534 94),(R u94 Z1534 94)⟩,(R u101 Z2740 101),Z3789⟩,⟨⟨Z777,Z6774,Z777,Z777⟩,⟨(R u98 (R Z1763 u97 97) 98),(R Z7774 u104 104),(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,(R u57 Z2948 57),(R Z4856 u8 8)⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R Z5308 u56 56),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1137,(R Z7011 u104 104),Z1137,Z1137⟩,(R u37 Z2285 37),Z3277⟩,⟨⟨Z507,Z5962,Z507,Z507⟩,⟨(R u91 Z1378 91),Z7179,(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R u57 Z2490 57),Z3568⟩,⟨⟨Z698,Z6486,Z698,Z698⟩,⟨(R u27 Z1559 27),Z7395,(R u27 Z1559 27),(R u27 Z1559 27)⟩,Z2803,Z3859⟩,⟨⟨Z820,(R (R Z6864 u44 44) u108 108),Z820,Z820⟩,⟨(R u37 Z1881 37),(R (R (R Z7802 u44 44) u104 104) u108 108),(R u37 Z1881 37),(R u37 Z1881 37)⟩,(R u57 (R u27 Z3012 27) 57),Z4904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5008 u56 56),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u27 Z941 27),Z6899,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z1961 37),Z7840,(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u57 Z3123 57)⟩,⟨⟨Z332,(R Z5481 u48 48),Z332,Z332⟩,⟨(R u85 Z1188 85),Z7050,(R u85 Z1188 85),(R u85 Z1188 85)⟩,Z2366,Z3341⟩,⟨⟨Z567,(R Z6070 u104 104),Z567,Z567⟩,⟨(R u27 Z1401 27),(R Z7257 u104 104),(R u27 Z1401 27),(R u27 Z1401 27)⟩,(R u116 Z2626 116),Z3642⟩,⟨⟨Z726,(R Z6624 u104 104),Z726,Z726⟩,⟨(R Z1628 u30 30),Z7480,(R Z1628 u30 30),(R Z1628 u30 30)⟩,Z2856,Z4301⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z5085,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R u116 Z1025 116),Z6929,(R u116 Z1025 116),(R u116 Z1025 116)⟩,Z2086,(R u94 Z3197 94)⟩,⟨⟨Z393,(R Z5688 u48 48),Z393,Z393⟩,⟨Z1235,Z7112,Z1235,Z1235⟩,(R Z2407 u48 48),Z3413⟩,⟨⟨(R Z614 u108 108),Z6186,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u94 (R u85 Z1475 85) 94),Z7298,(R u94 (R u85 Z1475 85) 94),(R u94 (R u85 Z1475 85) 94)⟩,(R u116 (R Z2697 u100 100) 116),Z3722⟩,⟨⟨Z760,Z6729,Z760,Z760⟩,⟨Z1650,(R (R Z7670 u44 44) u108 108),Z1650,Z1650⟩,(R u121 Z2933 121),(R (R Z4747 u8 8) u56 56)⟩⟩,⟨⟨⟨Z139,(R Z5177 u48 48),Z139,Z139⟩,⟨(R u18 Z1107 18),Z6979,(R u18 Z1107 18),(R u18 Z1107 18)⟩,Z2181,Z3247⟩,⟨⟨Z459,(R (R Z5848 u48 48) u56 56),Z459,Z459⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z7152 u44 44) u108 108),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,Z2432,Z3472⟩,⟨⟨Z672,Z6282,Z672,Z672⟩,⟨(R u94 Z1541 94),(R (R (R Z7370 u44 44) u104 104) u108 108),(R u94 Z1541 94),(R u94 Z1541 94)⟩,Z2753,Z3816⟩,⟨⟨(R (R Z799 u8 8) u48 48),Z6787,(R (R Z799 u8 8) u48 48),(R (R Z799 u8 8) u48 48)⟩,⟨Z1811,(R (R Z7779 u44 44) u108 108),Z1811,Z1811⟩,(R u57 Z2955 57),(R (R Z4879 u8 8) u56 56)⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),(R Z5345 u48 48),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1155,(R (R Z7016 u44 44) u108 108),Z1155,Z1155⟩,(R u101 Z2310 101),Z3305⟩,⟨⟨Z511,(R Z5997 u104 104),Z511,Z511⟩,⟨(R u91 Z1383 91),Z7185,(R u91 Z1383 91),(R u91 Z1383 91)⟩,(R Z2537 u97 97),Z3575⟩,⟨⟨Z704,(R Z6572 u104 104),Z704,Z704⟩,⟨(R u27 Z1566 27),Z7428,(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2821,Z3864⟩,⟨⟨Z826,Z6871,Z826,Z826⟩,⟨(R (R u37 Z1888 37) u38 38),(R Z7807 u104 104),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,(R u121 (R u91 Z3038 91) 121),(R Z4914 u48 48)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23415 ok23415)
