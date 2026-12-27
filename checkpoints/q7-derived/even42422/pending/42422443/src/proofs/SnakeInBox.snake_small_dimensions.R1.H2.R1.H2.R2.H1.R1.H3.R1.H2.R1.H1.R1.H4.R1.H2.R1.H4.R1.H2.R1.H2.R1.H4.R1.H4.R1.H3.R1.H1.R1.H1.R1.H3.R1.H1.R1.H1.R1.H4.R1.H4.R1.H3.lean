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
private def s40494 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 70927023808577) (lf 107762877497376) (lf 57349)) (node (lf 52228882882575) (lf 878304193193394216) (lf 52228882882575) (lf 52228882882575)) (node (lf 12953542837) (lf 6862999535715749363752) (lf 12953542837) (lf 12953542837)) (node (lf 1144036915261587614) (lf 1062971569863491678) (lf 1144036915261587614) (lf 1144036915261587614))) (node (node (lf 92918464454789) (lf 3195173) (lf 120959433146436) (lf 92918464454789)) (node (lf 6778429485) (lf 1026938375871692886) (lf 6778429485) (lf 6778429485)) (node (lf 12953460897) (lf 720650710592782344) (lf 12953460897) (lf 12953460897)) (node (lf 136355549855912) (lf 8707863076682223829000) (lf 136355549855912) (lf 136355549855912))) (node (node (lf 14161240211) (lf 3490145) (lf 14161240211) (lf 14161240211)) (node (lf 26941189316623) (lf 131955757809750) (lf 26941189316623) (lf 26941189316623)) (node (lf 1925339) (lf 12013699092) (lf 1925339) (lf 1925339)) (node (lf 17248952557) (lf 7231790287708884205582) (lf 17248952557) (lf 17248952557))) (node (node (lf 720660063086346376) (lf 107213927612460) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 3825639445) (lf 9150296715071022415900) (lf 3825639445) (lf 3825639445)) (node (lf 12618104422856248573974) (lf 999906875724562483) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2056315) (lf 8117360107336654782484) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1204359) (lf 1157564759124410608) (lf 1153009474127659040) (lf 1204359)) (node (lf 122608365592731) (lf 878307491996762156) (lf 122608365592731) (lf 122608365592731)) (node (lf 12148121757) (lf 9372080988917983051816) (lf 12148121757) (lf 12148121757)) (node (lf 6913040483) (lf 639585919246123016) (lf 6913040483) (lf 6913040483))) (node (node (lf 9887652997285959254020) (lf 3424567) (lf 1153030364848586822) (lf 9887652997285959254020)) (node (lf 11342766215) (lf 136355548954691) (lf 11342766215) (lf 11342766215)) (node (lf 1859779) (lf 16577003528) (lf 1859779) (lf 1859779)) (node (lf 2056427) (lf 8117234002149041668108) (lf 2056427) (lf 2056427))) (node (node (lf 99516071190675) (lf 3309933) (lf 99516071190675) (lf 99516071190675)) (node (lf 11745419407) (lf 6641530511643681980440) (lf 11745419407) (lf 11745419407)) (node (lf 7449862223) (lf 990876586591281178) (lf 7449862223) (lf 7449862223)) (node (lf 2023651) (lf 792711605111881742) (lf 2023651) (lf 2023651))) (node (node (lf 102815008776339) (lf 702645109250031640) (lf 102815008776339) (lf 102815008776339)) (node (lf 1515687) (lf 9297933718055750565916) (lf 1515687) (lf 1515687)) (node (lf 8255135771) (lf 999907980940656710) (lf 8255135771) (lf 8255135771)) (node (lf 2072701) (lf 120956211920916) (lf 2072701) (lf 2072701)))) (node (node (node (lf 4630683653) (lf 3227913) (lf 8781532981377116962864) (lf 4630683653)) (node (lf 35736342732825) (lf 878304193998700596) (lf 35736342732825) (lf 35736342732825)) (node (lf 4228341791) (lf 7896044232040197341236) (lf 4228341791) (lf 4228341791)) (node (lf 15369789637) (lf 7231844327605877866504) (lf 15369789637) (lf 15369789637))) (node (node (lf 113810124972175) (lf 3195205) (lf 17180917840) (lf 113810124972175)) (node (lf 11342766217) (lf 1026906486611935260) (lf 11342766217) (lf 11342766217)) (node (lf 98531217821735768159698950) (lf 12013633548) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8855504637150434525356) (lf 8191147079233580695564) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1237015) (lf 3424633) (lf 1237015) (lf 1237015)) (node (lf 1369129474381430828) (lf 9150296712871999160344) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 14430150867) (lf 990879885126164512) (lf 14430150867) (lf 14430150867)) (node (lf 8389566517) (lf 990869989521752078) (lf 8389566517) (lf 8389566517))) (node (node (lf 51129505521677) (lf 878294296783290396) (lf 51129505521677) (lf 51129505521677)) (node (lf 8120639541) (lf 9150395794262824747036) (lf 8120639541) (lf 8120639541)) (node (lf 6241820701) (lf 135804584968272) (lf 6241820701) (lf 6241820701)) (node (lf 141304224719069) (lf 7305793443383040573466) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 9597689991) (lf 3277077) (lf 140749300564016) (lf 9597689991)) (node (lf 864779649745649808) (lf 954870336271843392) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 70922862583857) (lf 9150621006130030886998) (lf 70922862583857) (lf 70922862583857)) (node (lf 131407143526599) (lf 8707754990291166740488) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 6493974569610265067656) (lf 3260747) (lf 130856782774366) (lf 6493974569610265067656)) (node (lf 1417261) (lf 1116987275252531244) (lf 1417261) (lf 1417261)) (node (lf 745551) (lf 9529876494) (lf 745551) (lf 745551)) (node (lf 140203907735759) (lf 990868890010124300) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 18143619751945) (lf 3441023) (lf 18143619751945) (lf 18143619751945)) (node (lf 7084346957107568115856) (lf 8412553050711841521688) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 121510330785941) (lf 1071955129416925232) (lf 121510330785941) (lf 121510330785941)) (node (lf 1040503) (lf 7305604288900155785236) (lf 1040503) (lf 1040503))) (node (node (lf 10805813389) (lf 1135014318951071772) (lf 10805813389) (lf 10805813389)) (node (lf 16711622809) (lf 9298185919634883772444) (lf 16711622809) (lf 16711622809)) (node (lf 8523604055) (lf 15838666860) (lf 8523604055) (lf 8523604055)) (node (lf 141304358985919) (lf 120956614574106) (lf 141304358985919) (lf 141304358985919))))) (node (node (node (node (lf 90119) (lf 8658067521) (lf 8781532972581023940640) (lf 90119)) (node (lf 88521357615255) (lf 954855485616971816) (lf 88521357615255) (lf 88521357615255)) (node (lf 12550840493) (lf 9371756729744811786280) (lf 12550840493) (lf 12550840493)) (node (lf 6376103969) (lf 1153057309192093790) (lf 6376103969) (lf 6376103969))) (node (node (lf 684626317392527492) (lf 3522857) (lf 140750642741316) (lf 684626317392527492)) (node (lf 10773348927599102148612) (lf 1135024766928781398) (lf 10773348927599102148612) (lf 10773348927599102148612)) (node (lf 141300197695665) (lf 1112496869227397128) (lf 141300197695665) (lf 141300197695665)) (node (lf 7315742819) (lf 9445804897225986129928) (lf 7315742819) (lf 7315742819))) (node (node (lf 46730922074131) (lf 3342691) (lf 46730922074131) (lf 46730922074131)) (node (lf 61026184060943) (lf 1135032460087623780) (lf 61026184060943) (lf 61026184060943)) (node (lf 13758931085) (lf 792718200235491354) (lf 13758931085) (lf 13758931085)) (node (lf 1153054011731837104) (lf 7305604285601620901902) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 828750302635262088) (lf 105562780491840) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 12416622741) (lf 6641584557038233780252) (lf 12416622741) (lf 12416622741)) (node (lf 122609976533143) (lf 1153029265336860723) (lf 122609976533143) (lf 122609976533143)) (node (lf 8389615675) (lf 891794095449096212) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 1597587) (lf 1157564758855909568) (lf 130852622024736) (lf 1597587)) (node (lf 8191075032088930599054) (lf 1035935128222482476) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 864793395117523100) (lf 1080980470344876076) (lf 864793395117523100) (lf 864793395117523100)) (node (lf 15772459235) (lf 8781289765007005958152) (lf 15772459235) (lf 15772459235))) (node (node (lf 918820095555379332) (lf 3359035) (lf 130855172161606) (lf 918820095555379332)) (node (lf 11745419399) (lf 1135043458626453624) (lf 11745419399) (lf 11745419399)) (node (lf 125908377247941) (lf 1071955126732570632) (lf 125908377247941) (lf 125908377247941)) (node (lf 1639370194860933164) (lf 693631313797922828) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 117108525703317) (lf 3285391) (lf 117108525703317) (lf 117108525703317)) (node (lf 16040452239) (lf 7895909108658213191704) (lf 16040452239) (lf 16040452239)) (node (lf 16040714439) (lf 1112511164086730778) (lf 16040714439) (lf 16040714439)) (node (lf 2056371) (lf 7305793436785970806798) (lf 2056371) (lf 2056371))) (node (node (lf 981886983952629915) (lf 878296495538143256) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1466535) (lf 7822203199355556839452) (lf 1466535) (lf 1466535)) (node (lf 16846135515) (lf 1112519963132674118) (lf 16846135515) (lf 16846135515)) (node (lf 14020102025499227619436) (lf 140747421515796) (lf 14020102025499227619436) (lf 14020102025499227619436)))) (node (node (node (lf 13221568645) (lf 3260685) (lf 8191246178216592326704) (lf 13221568645)) (node (lf 10625612834976808796184) (lf 131954483036212) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 8523341855) (lf 8412580087702768582708) (lf 8523341855) (lf 8523341855)) (node (lf 16443547845) (lf 8117288043145546956808) (lf 16443547845) (lf 16443547845))) (node (node (lf 927837191354318991) (lf 3342661) (lf 1153042459476590672) (lf 927837191354318991)) (node (lf 12416524425) (lf 774706006990356510) (lf 12416524425) (lf 12416524425)) (node (lf 1035941177349128326) (lf 1112510063635562508) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1957999) (lf 8117450174931155845132) (lf 1957999) (lf 1957999))) (node (node (lf 10268893331) (lf 3539321) (lf 10268893331) (lf 10268893331)) (node (lf 132503030849705) (lf 9150341748868272947224) (lf 132503030849705) (lf 132503030849705)) (node (lf 14430134419) (lf 891809487940640816) (lf 14430134419) (lf 14430134419)) (node (lf 16712114405) (lf 1152999578523009038) (lf 16712114405) (lf 16712114405))) (node (node (lf 88521223397525) (lf 783712101566103580) (lf 88521223397525) (lf 88521223397525)) (node (lf 3825541145) (lf 8486340029205837201436) (lf 3825541145) (lf 3825541145)) (node (lf 139103053766869) (lf 140749501890640) (lf 139103053766869) (lf 139103053766869)) (node (lf 17249050845) (lf 8191237158922709663770) (lf 17249050845) (lf 17249050845)))) (node (node (node (lf 10134610055) (lf 3490073) (lf 9445795912016963928112) (lf 10134610055)) (node (lf 319523) (lf 131954280783936) (lf 319523) (lf 319523)) (node (lf 11806492703664705503264) (lf 98418102820912) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 16711999717) (lf 990866690986868744) (lf 16711999717) (lf 16711999717))) (node (node (lf 792721505079378056) (lf 3391829) (lf 140753461313646) (lf 792721505079378056)) (node (lf 7315234829) (lf 131953476108340) (lf 7315234829) (lf 7315234829)) (node (lf 876611) (lf 990890333842407438) (lf 876611) (lf 876611)) (node (lf 9372026984762366017742) (lf 1152998479011381260) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10330428900450345598996) (lf 107213926793227) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 8855301943827497287824) (lf 1080969473886257176) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 134705007206549) (lf 891820486345408580) (lf 134705007206549) (lf 134705007206549)) (node (lf 2089207) (lf 8707556838504631844884) (lf 2089207) (lf 2089207))) (node (node (lf 121506572181645) (lf 878307491057238046) (lf 121506572181645) (lf 121506572181645)) (node (lf 1414197357364863026) (lf 1144046257217454108) (lf 1414197357364863026) (lf 1414197357364863026)) (node (lf 69825364418591) (lf 15972884590) (lf 69825364418591) (lf 69825364418591)) (node (lf 140204578824415) (lf 140747824168986) (lf 140204578824415) (lf 140204578824415))))) (node (node (node (node (lf 286739) (lf 141304359002305) (lf 8117459193125526880288) (lf 286739)) (node (lf 88521357582479) (lf 131954482937896) (lf 88521357582479) (lf 88521357582479)) (node (lf 16980074669) (lf 9371783751342576058408) (lf 16980074669) (lf 16980074669)) (node (lf 8657805393) (lf 630578719991365640) (lf 8657805393) (lf 8657805393))) (node (node (lf 756688309946753156) (lf 3326257) (lf 9445732872617296904260) (lf 756688309946753156)) (node (lf 6912548903) (lf 1117018065000661092) (lf 6912548903) (lf 6912548903)) (node (lf 1597507) (lf 1112497968739041288) (lf 1597507) (lf 1597507)) (node (lf 16040960235) (lf 8117206980551277395980) (lf 16040960235) (lf 16040960235))) (node (node (lf 29138736029701) (lf 3408231) (lf 29138736029701) (lf 29138736029701)) (node (lf 12819243183) (lf 139654084034686) (lf 12819243183) (lf 12819243183)) (node (lf 1062970472097415308) (lf 891811142845382682) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1007699) (lf 7231844330904412749838) (lf 1007699) (lf 1007699))) (node (node (lf 32437673615379) (lf 126456924602470) (lf 32437673615379) (lf 32437673615379)) (node (lf 516153) (lf 1080956280014962716) (lf 516153) (lf 516153)) (node (lf 1108007568553853078) (lf 108859637760070) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 17114833147) (lf 8781541973183208931348) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 872488965) (lf 3227907) (lf 8781641058972081029152) (lf 872488965)) (node (lf 8191210140077751713934) (lf 1135014320024813612) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1135009372759752860) (lf 1135039059036438572) (lf 1135009372759752860) (lf 1135009372759752860)) (node (lf 59930162520133) (lf 8781316786604770230280) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 1171471) (lf 3522875) (lf 9445723866517553774662) (lf 1171471)) (node (lf 1384489) (lf 711652313672171544) (lf 1384489) (lf 1384489)) (node (lf 1026937276495052932) (lf 720652909616037900) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 139104396091627) (lf 6493974566855176880140) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 117110136348821) (lf 3359091) (lf 117110136348821) (lf 117110136348821)) (node (lf 1450033) (lf 9297861658262689251352) (lf 1450033) (lf 1450033)) (node (lf 16040714383) (lf 1112497970349654048) (lf 16040714383) (lf 16040714383)) (node (lf 9224480056518695862450) (lf 8191237152325639897102) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 18143888236565) (lf 954870333587488792) (lf 18143888236565) (lf 18143888236565)) (node (lf 2023615) (lf 9150368772665060474908) (lf 2023615) (lf 2023615)) (node (lf 14967070875) (lf 1466448) (lf 14967070875) (lf 14967070875)) (node (lf 14020102025498824900700) (lf 7231844337501482516506) (lf 14020102025498824900700) (lf 14020102025498824900700)))) (node (node (node (lf 882786900221427845) (lf 3211535) (lf 990888681219424304) (lf 882786900221427845)) (node (lf 106113677910169) (lf 878307492936286266) (lf 106113677910169) (lf 106113677910169)) (node (lf 17114341567) (lf 9150548933142830039098) (lf 17114341567) (lf 17114341567)) (node (lf 13208400242012121219142) (lf 107761266884616) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 97316511015053) (lf 3375433) (lf 1071986461069115472) (lf 97316511015053)) (node (lf 15772016813) (lf 1116979578671136798) (lf 15772016813) (lf 15772016813)) (node (lf 4765294601) (lf 693632411363393550) (lf 4765294601) (lf 4765294601)) (node (lf 13503584176538450182222) (lf 891789697402585100) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 10671546515) (lf 3391869) (lf 10671546515) (lf 10671546515)) (node (lf 97318390276241) (lf 9297933715856727310360) (lf 97318390276241) (lf 97318390276241)) (node (lf 51132995624981) (lf 12013928496) (lf 51132995624981) (lf 51132995624981)) (node (lf 16980549845) (lf 130851414065166) (lf 16980549845) (lf 16980549845))) (node (node (lf 10537361557) (lf 878307490923020316) (lf 10537361557) (lf 10537361557)) (node (lf 12416622761) (lf 9150449837458353291292) (lf 12416622761) (lf 12416622761)) (node (lf 995415378645057692) (lf 14764925020) (lf 995415378645057692) (lf 995415378645057692)) (node (lf 16980484317) (lf 8117459189826991996954) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 13356032135) (lf 3244315) (lf 8191246189211708604484) (lf 13356032135)) (node (lf 3557105699) (lf 1144021520621748288) (lf 3557105699) (lf 3557105699)) (node (lf 12953575585) (lf 1466487) (lf 12953575585) (lf 12953575585)) (node (lf 16711999657) (lf 120955406614536) (lf 16711999657) (lf 16711999657))) (node (node (lf 1812111379) (lf 3490135) (lf 8781713149551467921500) (lf 1812111379)) (node (lf 1417357) (lf 1135009370343440442) (lf 1417357) (lf 1417357)) (node (lf 1679555) (lf 806229005626982420) (lf 1679555) (lf 1679555)) (node (lf 9372026984762097385646) (lf 130851279847436) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 88520954929301) (lf 125357412614155) (lf 88520954929301) (lf 88520954929301)) (node (lf 483379) (lf 9298275989428408090648) (lf 483379) (lf 483379)) (node (lf 1098999269653364884) (lf 107760126132292) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1693423836756623476) (lf 87970862596116) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 1302559) (lf 131951999082526) (lf 1302559) (lf 1302559)) (node (lf 12819325083) (lf 1080959578684112926) (lf 12819325083) (lf 12819325083)) (node (lf 140202699612319) (lf 17180917879) (lf 140202699612319) (lf 140202699612319)) (node (lf 9445881521099733975230) (lf 7305703374689027883040) (lf 9445881521099733975230) (lf 9445881521099733975230))))) (node (node (node (node (lf 1106053) (lf 141304224751857) (lf 990879885126402080) (lf 1106053)) (node (lf 122608365609119) (lf 1135014319756378152) (lf 122608365609119) (lf 122608365609119)) (node (lf 16980123829) (lf 1080980470076440616) (lf 16980123829) (lf 16980123829)) (node (lf 1585337443887579216) (lf 5460875831733246869512) (lf 1585337443887579216) (lf 1585337443887579216))) (node (node (lf 1155085) (lf 3506485) (lf 990900775847329862) (lf 1155085)) (node (lf 6912598055) (lf 131956831969382) (lf 6912598055) (lf 6912598055)) (node (lf 811075) (lf 135798813491208) (lf 811075) (lf 811075)) (node (lf 16040943843) (lf 7231790286609372577804) (lf 16040943843) (lf 16040943843))) (node (node (lf 83418980732527781374738436) (lf 3539303) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 131403519221927) (lf 5829873772398985314328) (lf 131403519221927) (lf 131403519221927)) (node (lf 5436465167) (lf 135800021450778) (lf 5436465167) (lf 5436465167)) (node (lf 2056437) (lf 8117288046444081840142) (lf 2056437) (lf 2056437))) (node (node (lf 85232590957988797898440714) (lf 136349106503747) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 319511) (lf 7822194192156302082076) (lf 319511) (lf 319511)) (node (lf 6241869851) (lf 13288529990) (lf 6241869851) (lf 6241869851)) (node (lf 17114816747) (lf 999880487445594132) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 1409392645) (lf 3547567) (lf 882802289357127728) (lf 1409392645)) (node (lf 2214846493) (lf 1026927929101942830) (lf 2214846493) (lf 2214846493)) (node (lf 4362592303) (lf 7822257252446690033710) (lf 4362592303) (lf 4362592303)) (node (lf 7852630117) (lf 693629114774667272) (lf 7852630117) (lf 7852630117))) (node (node (lf 9961593105864873598986) (lf 3440961) (lf 14764703824) (lf 9961593105864873598986)) (node (lf 3825541129) (lf 131951597060120) (lf 3825541129) (lf 3825541129)) (node (lf 6912925767) (lf 1112497969007476748) (lf 6912925767) (lf 6912925767)) (node (lf 132507057627309) (lf 8117288045344570212364) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 7822230220957885309074) (lf 3539315) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 35737416605737) (lf 6641539518842936737816) (lf 35737416605737) (lf 35737416605737)) (node (lf 5839167571) (lf 10737836064) (lf 5839167571) (lf 5839167571)) (node (lf 8121131093) (lf 108861181181966) (lf 8121131093) (lf 8121131093))) (node (node (lf 51129237069845) (lf 1116999920173121560) (lf 51129237069845) (lf 51129237069845)) (node (lf 1515577) (lf 7896017197248293535772) (lf 1515577) (lf 1515577)) (node (lf 1810525) (lf 120958292295760) (lf 1810525) (lf 1810525)) (node (lf 139105067180253) (lf 7231916395095520575514) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 1543626759) (lf 3326223) (lf 120958090969136) (lf 1543626759)) (node (lf 106113677893777) (lf 1035935129162006586) (lf 106113677893777) (lf 106113677893777)) (node (lf 12819226783) (lf 1080989267780206656) (lf 12819226783) (lf 12819226783)) (node (lf 15504007367) (lf 891787498379329544) (lf 15504007367) (lf 15504007367))) (node (node (lf 88520417976457) (lf 3539273) (lf 129757136912476) (lf 88520417976457)) (node (lf 128654538801314) (lf 837764098355052588) (lf 128654538801314) (lf 128654538801314)) (node (lf 1477224662940811272) (lf 891811142040076302) (lf 1477224662940811272) (lf 1477224662940811272)) (node (lf 110621361574202983892762670) (lf 8707754992490189996044) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 14429642887) (lf 3539325) (lf 14429642887) (lf 14429642887)) (node (lf 106114751733905) (lf 1080962876816392216) (lf 106114751733905) (lf 106114751733905)) (node (lf 64327135043605) (lf 990890336124108848) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443416757) (lf 8781650056275731136526) (lf 16443416757) (lf 16443416757))) (node (node (lf 14832345243) (lf 1035935127148740636) (lf 14832345243) (lf 14832345243)) (node (lf 12953526425) (lf 9150539909450900865052) (lf 12953526425) (lf 12953526425)) (node (lf 1135028616360984732) (lf 14899142750) (lf 1135028616360984732) (lf 1135028616360984732)) (node (lf 115457138711704186634747966) (lf 990876586591518746) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 9740061028098481635332) (lf 3359007) (lf 990899676335702084) (lf 9740061028098481635332)) (node (lf 3557138473) (lf 131955624009812) (lf 3557138473) (lf 3557138473)) (node (lf 141300197744801) (lf 666607515064238088) (lf 141300197744801) (lf 141300197744801)) (node (lf 16712081577) (lf 140746616209416) (lf 16712081577) (lf 16712081577))) (node (node (lf 10134659219) (lf 3277151) (lf 9445795937305731367006) (lf 10134659219)) (node (lf 15906250925) (lf 1144019868133081152) (lf 15906250925) (lf 15906250925)) (node (lf 1794255) (lf 891811142442729492) (lf 1794255) (lf 1794255)) (node (lf 132507192107185) (lf 8781641047976964751372) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 101715631349909) (lf 107212988088350) (lf 101715631349909) (lf 101715631349909)) (node (lf 1532083) (lf 6641539521041959993372) (lf 1532083) (lf 1532083)) (node (lf 1761367) (lf 13154312260) (lf 1761367) (lf 1761367)) (node (lf 17249018101) (lf 7231916391796985692180) (lf 17249018101) (lf 17249018101))) (node (node (lf 52229017165839) (lf 1144021518340046878) (lf 52229017165839) (lf 52229017165839)) (node (lf 16845856923) (lf 9150422816960100646942) (lf 16845856923) (lf 16845856923)) (node (lf 1144036915530088654) (lf 999920071542030428) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 70927023841401) (lf 8191147090228696973344) (lf 70927023841401) (lf 70927023841401)))))) (node (node (node (node (node (lf 155653) (lf 8658083905) (lf 8117450185926272122912) (lf 155653)) (node (lf 52231030431759) (lf 864783491727163403) (lf 52231030431759) (lf 52231030431759)) (node (lf 12953542829) (lf 7084360464600666636328) (lf 12953542829) (lf 12953542829)) (node (lf 9371950412022486253726) (lf 1112518865231642718) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 92919001325701) (lf 3227941) (lf 122058944790596) (lf 92919001325701)) (node (lf 10773132750418941853700) (lf 131955757334595) (lf 10773132750418941853700) (lf 10773132750418941853700)) (node (lf 17248559281) (lf 792708304630841352) (lf 17248559281) (lf 17248559281)) (node (lf 136355549839528) (lf 8781650052977196253192) (lf 136355549839528) (lf 136355549839528))) (node (node (lf 7748434236364146507923) (lf 3514795) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 61026184060967) (lf 1144031962760986710) (lf 61026184060967) (lf 61026184060967)) (node (lf 1053962173398220994) (lf 990890334245060628) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 16175177905) (lf 666610815545278478) (lf 16175177905) (lf 16175177905))) (node (node (lf 828750302635278484) (lf 107214061830190) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 7852204085) (lf 9371657643955939688476) (lf 7852204085) (lf 7852204085)) (node (lf 122609976631495) (lf 999906881429028932) (lf 122609976631495) (lf 122609976631495)) (node (lf 8523849851) (lf 882786896194338836) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 1335431) (lf 9482770506747171700928) (lf 120957017227296) (lf 1335431)) (node (lf 122606218043535) (lf 954870334929666092) (lf 122606218043535) (lf 122606218043535)) (node (lf 16980025517) (lf 1080959579623637036) (lf 16980025517) (lf 16980025517)) (node (lf 7181492323) (lf 78074452492296) (lf 7181492323) (lf 7181492323))) (node (node (lf 95118293082253) (lf 3473719) (lf 120959567364166) (lf 95118293082253)) (node (lf 15503532199) (lf 136355549569144) (lf 15503532199) (lf 15503532199)) (node (lf 1613893) (lf 990866690986631176) (lf 1613893) (lf 1613893)) (node (lf 1941613) (lf 5903651734897633214476) (lf 1941613) (lf 1941613))) (node (node (lf 117108257235091) (lf 3342701) (lf 117108257235091) (lf 117108257235091)) (node (lf 16040452263) (lf 6862891440528599253016) (lf 16040452263) (lf 16040452263)) (node (lf 6375989263) (lf 990890334647713818) (lf 6375989263) (lf 6375989263)) (node (lf 2023635) (lf 96766553096206) (lf 2023635) (lf 2023635))) (node (node (lf 120409073901723) (lf 878287699444989976) (lf 120409073901723) (lf 120409073901723)) (node (lf 1515671) (lf 9371720694350722990108) (lf 1515671) (lf 1515671)) (node (lf 104576584825608357357961242) (lf 1112511167039520838) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68727732019293) (lf 122055723565076) (lf 68727732019293) (lf 68727732019293)))) (node (node (node (lf 565253) (lf 3178765) (lf 891809488611885104) (lf 565253)) (node (lf 2214830105) (lf 878307492533633076) (lf 2214830105) (lf 2214830105)) (node (lf 8523341883) (lf 8486340042399976734772) (lf 8523341883) (lf 8523341883)) (node (lf 130307497681093) (lf 7305631303900850290696) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 783713206245908614) (lf 3227973) (lf 999920069864292432) (lf 783713206245908614)) (node (lf 101716705222793) (lf 131951865495580) (lf 101716705222793) (lf 101716705222793)) (node (lf 127008023044231) (lf 9396215820) (lf 127008023044231) (lf 127008023044231)) (node (lf 9298240007368015970476) (lf 7305793435686459179020) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 2080579607) (lf 3449251) (lf 2080579607) (lf 2080579607)) (node (lf 1369129474381414440) (lf 6346436649659320827928) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 14698586323) (lf 1112510064977739808) (lf 14698586323) (lf 14698586323)) (node (lf 7852564533) (lf 999877188910710798) (lf 7852564533) (lf 7852564533))) (node (node (lf 51129237020685) (lf 774704902311346204) (lf 51129237020685) (lf 51129237020685)) (node (lf 4362543145) (lf 9297969746852769595420) (lf 4362543145) (lf 4362543145)) (node (lf 8389369885) (lf 135805524607056) (lf 8389369885) (lf 8389369885)) (node (lf 17249050869) (lf 882790194729222170) (lf 17249050869) (lf 17249050869)))) (node (node (node (lf 10134560903) (lf 3375385) (lf 8191345257408394657840) (lf 10134560903)) (node (lf 864779649745617040) (lf 963877535526600768) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 70922862469153) (lf 1144046261109768278) (lf 70922862469153) (lf 70922862469153)) (node (lf 131407143297191) (lf 8781541966586139164680) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 720655664502898824) (lf 3293515) (lf 140752387571806) (lf 720655664502898824)) (node (lf 3288702989) (lf 1135001673762045996) (lf 3288702989) (lf 3288702989)) (node (lf 876623) (lf 12013649934) (lf 876623) (lf 876623)) (node (lf 140203907735727) (lf 999876089399083020) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 31337759285257) (lf 3539327) (lf 31337759285257) (lf 31337759285257)) (node (lf 8855301943827497320616) (lf 8486340027006813945880) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 117112149942421) (lf 1153018270220443696) (lf 117112149942421) (lf 117112149942421)) (node (lf 974951) (lf 693635711844433940) (lf 974951) (lf 974951))) (node (node (lf 121506840682637) (lf 1144021518205829148) (lf 121506840682637) (lf 121506840682637)) (node (lf 9150449853405299277976) (lf 9150620974244193681436) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 6376054815) (lf 16577822828) (lf 6376054815) (lf 6376054815)) (node (lf 141304358887647) (lf 122056126218266) (lf 141304358887647) (lf 141304358887647))))) (node (node (node (node (lf 155655) (lf 8658034753) (lf 9445615759235775758368) (lf 155655)) (node (lf 88521357615247) (lf 954870334661230632) (lf 88521357615247) (lf 88521357615247)) (node (lf 12550840477) (lf 7084387486198430908456) (lf 12550840477) (lf 12550840477)) (node (lf 8657821777) (lf 5239505895649074839560) (lf 8657821777) (lf 8657821777))) (node (node (lf 756683911430455428) (lf 3178801) (lf 8191345268403510935620) (lf 756683911430455428)) (node (lf 10773348927599370584068) (lf 1144031966183538774) (lf 10773348927599370584068) (lf 10773348927599370584068)) (node (lf 141300197695649) (lf 891787497708085256) (lf 141300197695649) (lf 141300197695649)) (node (lf 8255283307) (lf 5903597691702104670220) (lf 8255283307) (lf 8255283307))) (node (node (lf 46732801122323) (lf 3391845) (lf 46732801122323) (lf 46732801122323)) (node (lf 61026049777679) (lf 131956831551590) (lf 61026049777679) (lf 61026049777679)) (node (lf 15906611405) (lf 806241100657721370) (lf 15906611405) (lf 15906611405)) (node (lf 1007733) (lf 693632413309550606) (lf 1007733) (lf 1007733))) (node (node (lf 1269787) (lf 107215269789760) (lf 1269787) (lf 1269787)) (node (lf 16443187381) (lf 6862945485923151052828) (lf 16443187381) (lf 16443187381)) (node (lf 1108007568553951430) (lf 1153057307447263300) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8523833435) (lf 108861583835156) (lf 8523833435) (lf 8523833435)))) (node (node (node (lf 1597603) (lf 1157563659344281792) (lf 140748226822176) (lf 1597603)) (node (lf 8191210140627843104918) (lf 131952938606636) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1135012671697354924) (lf 9150539918246993887276) (lf 1135012671697354924) (lf 1135012671697354924)) (node (lf 15369789603) (lf 7231790284410349322248) (lf 15369789603) (lf 15369789603))) (node (node (lf 918828891648401540) (lf 3391803) (lf 140750776959046) (lf 918828891648401540)) (node (lf 15503581351) (lf 1144050657881211000) (lf 15503581351) (lf 15503581351)) (node (lf 1026937276964839618) (lf 1112519958971924488) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1639378441399517228) (lf 84671790792716) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 99516071190661) (lf 3309935) (lf 99516071190661) (lf 99516071190661)) (node (lf 131403384938639) (lf 8486204919017992585240) (lf 131403384938639) (lf 131403384938639)) (node (lf 13893165199) (lf 1062947928685772826) (lf 13893165199) (lf 13893165199)) (node (lf 1859795) (lf 882783597659455502) (lf 1859795) (lf 1859795))) (node (node (lf 981886983818403986) (lf 878300893584719896) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1466519) (lf 7895990175650529263644) (lf 1466519) (lf 1466519)) (node (lf 14832853147) (lf 1153030368271532102) (lf 14832853147) (lf 14832853147)) (node (lf 14020102025499227619420) (lf 8707854076080038838292) (lf 14020102025499227619420) (lf 14020102025499227619420)))) (node (node (node (lf 10000375941) (lf 3293453) (lf 8707755012281399296048) (lf 10000375941)) (node (lf 88521357631641) (lf 1116999922052169780) (lf 88521357631641) (lf 88521357631641)) (node (lf 12953575611) (lf 9298276004821570879540) (lf 12953575611) (lf 12953575611)) (node (lf 134706081079493) (lf 792708306576998408) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 927837191354310790) (lf 3162439) (lf 1062971565098647632) (lf 927837191354310790)) (node (lf 828759099802173576) (lf 963857191340261406) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1035945575395639430) (lf 999876089398845452) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 69826438324271) (lf 8191237151226128269324) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 10671562903) (lf 3187075) (lf 10671562903) (lf 10671562903)) (node (lf 106114751783057) (lf 9297915701458217795608) (lf 106114751783057) (lf 106114751783057)) (node (lf 8043744303020015894674) (lf 96762392371248) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16712114389) (lf 120955809267726) (lf 16712114389) (lf 16712114389))) (node (node (lf 88521223397517) (lf 878297595318222876) (lf 88521223397517) (lf 88521223397517)) (node (lf 8120639529) (lf 9150422815860589019164) (lf 8120639529) (lf 8120639529)) (node (lf 121510733455517) (lf 140754065293392) (lf 121510733455517) (lf 121510733455517)) (node (lf 139104664527069) (lf 9445615755937240875034) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 11208351879) (lf 3522841) (lf 891820483728162884) (lf 11208351879)) (node (lf 811043) (lf 131954483134528) (lf 811043) (lf 811043)) (node (lf 96718788228421268019740704) (lf 16576544819) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 15504023721) (lf 999873890375827464) (lf 15504023721) (lf 15504023721))) (node (node (lf 792721505079361672) (lf 3490133) (lf 8707863122861712195676) (lf 792721505079361672)) (node (lf 1450157) (lf 1026922979286351930) (lf 1450157) (lf 1450157)) (node (lf 876635) (lf 999897533097164814) (lf 876635) (lf 876635)) (node (lf 9372026984762366017710) (lf 120955675049996) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 10330428896601853558792) (lf 107214463729675) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 8855301943827363070096) (lf 9298194924635115274264) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 134704470204565) (lf 1112497972765573188) (lf 134704470204565) (lf 134704470204565)) (node (lf 2023655) (lf 6493974571253223391252) (lf 2023655) (lf 2023655))) (node (node (lf 14832345237) (lf 954870333990141982) (lf 14832345237) (lf 14832345237)) (node (lf 11585104751532957909018) (lf 9372062967922403770396) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 105785658223678075989245982) (lf 16577839214) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 140203773386943) (lf 8191345245313766752282) (lf 140203773386943) (lf 140203773386943))))) (node (node (node (node (lf 548883) (lf 141304358969585) (lf 8781541979780278698016) (lf 548883)) (node (lf 122606352326807) (lf 1116985074618007563) (lf 122606352326807) (lf 122606352326807)) (node (lf 16980074653) (lf 9150449844055423057960) (lf 16980074653) (lf 16980074653)) (node (lf 6241787937) (lf 76974940848136) (lf 6241787937) (lf 6241787937))) (node (node (lf 106507) (lf 3375413) (lf 8781713136357328388164) (lf 106507)) (node (lf 3154436131) (lf 1135032463510175844) (lf 3154436131) (lf 3154436131)) (node (lf 565315) (lf 74772159815688) (lf 565315) (lf 565315)) (node (lf 15906726115) (lf 8190993956846249820172) (lf 15906726115) (lf 15906726115))) (node (node (lf 46732801155093) (lf 3424615) (lf 46732801155093) (lf 46732801155093)) (node (lf 11879702671) (lf 1135043455203901560) (lf 11879702671) (lf 11879702671)) (node (lf 5436465223) (lf 891797396601225242) (lf 5436465223) (lf 5436465223)) (node (lf 1007667) (lf 7305631307199385174030) (lf 1007667) (lf 1007667))) (node (node (lf 85231410240267290920763402) (lf 16107307019) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 466983) (lf 9150341751067296202780) (lf 466983) (lf 466983)) (node (lf 9076798001593970114710) (lf 135802974240838) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980599019) (lf 9445624759837960749076) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 1409359877) (lf 3326211) (lf 8781650066171335786528) (lf 1409359877)) (node (lf 1318945) (lf 1144021519279570988) (lf 1318945) (lf 1318945)) (node (lf 1135012671294636188) (lf 1144046258291195948) (lf 1135012671294636188) (lf 1135012671294636188)) (node (lf 7315693667) (lf 5903651732698609958920) (lf 7315693667) (lf 7315693667))) (node (node (lf 9961448981879698046982) (lf 3350935) (lf 8781650087062056714310) (lf 9961448981879698046982)) (node (lf 3288670247) (lf 756688309945958424) (lf 3288670247) (lf 3288670247)) (node (lf 8412670172895966150788) (lf 806241099718197260) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 139104396091621) (lf 7231844329804901122060) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 117110136283269) (lf 3391859) (lf 117110136283269) (lf 117110136283269)) (node (lf 26941189365801) (lf 6198817661073102192664) (lf 26941189365801) (lf 26941189365801)) (node (lf 1071978770998018190) (lf 87966299349024) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 2007157) (lf 8707745986390446866446) (lf 2007157) (lf 2007157))) (node (node (lf 18143888236557) (lf 1026927927625547800) (lf 18143888236557) (lf 18143888236557)) (node (lf 1368215) (lf 9297942725255005323292) (lf 1368215) (lf 1368215)) (node (lf 14698569883) (lf 974928) (lf 14698569883) (lf 14698569883)) (node (lf 141304224768237) (lf 87971265249306) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 1105927) (lf 3244303) (lf 999895880608383024) (lf 1105927)) (node (lf 106113677910161) (lf 954870335869190202) (lf 106113677910161) (lf 106113677910161)) (node (lf 12819325103) (lf 9150620990736868098106) (lf 12819325103) (lf 12819325103)) (node (lf 13208400242012121219110) (lf 8117450172732132589576) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 88520417992841) (lf 3408201) (lf 1153051255569743952) (lf 88520417992841)) (node (lf 12550774947) (lf 1134993977180651550) (lf 12550774947) (lf 12550774947)) (node (lf 5436399625) (lf 1112477078420455438) (lf 5436399625) (lf 5436399625)) (node (lf 13503516619794991923246) (lf 108861046964236) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 14429642899) (lf 3416479) (lf 14429642899) (lf 14429642899)) (node (lf 106114751766673) (lf 6862972505321892069400) (lf 106114751766673) (lf 106114751766673)) (node (lf 46734814781461) (lf 11812134960) (lf 46734814781461) (lf 46734814781461)) (node (lf 16980549813) (lf 140747018862606) (lf 16980549813) (lf 16980549813))) (node (node (lf 121506572230805) (lf 954870333855924252) (lf 121506572230805) (lf 121506572230805)) (node (lf 12416622745) (lf 9298023790048298139676) (lf 12416622745) (lf 12416622745)) (node (lf 1135028616763703452) (lf 16577691740) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 9445872513900345131228) (lf 8707755000186771390490) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 7305658333200028598407) (lf 3277083) (lf 8781541999571487998020) (lf 7305658333200028598407)) (node (lf 6778331171) (lf 963886881576763476) (lf 6778331171) (lf 6778331171)) (node (lf 17248559295) (lf 135804450734131) (lf 17248559295) (lf 17248559295)) (node (lf 16712081637) (lf 122054918258696) (lf 16712081637) (lf 16712081637))) (node (node (lf 5570207763) (lf 3490139) (lf 9445795936206219739228) (lf 5570207763)) (node (lf 1941677) (lf 131954281414720) (lf 1941677) (lf 1941677)) (node (lf 1794253) (lf 792714901700608020) (lf 1794253) (lf 1794253)) (node (lf 9372022478413690945710) (lf 140746884644876) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 84122774184073) (lf 16107724811) (lf 84122774184073) (lf 84122774184073)) (node (lf 417827) (lf 9372062965723380514840) (lf 417827) (lf 417827)) (node (lf 1098995421161226388) (lf 135802840023108) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 13872528070710259515448) (lf 8117288049742616723476) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 18144022454287) (lf 131954482855966) (lf 18144022454287) (lf 18144022454287)) (node (lf 16845889723) (lf 6862999530218191224862) (lf 16845889723) (lf 16845889723)) (node (lf 140202699579599) (lf 17181892736) (lf 140202699579599) (lf 140202699579599)) (node (lf 9445881518900173848766) (lf 792721500716531744) (lf 9445881518900173848766) (lf 9445881518900173848766))))) (node (node (node (node (lf 1204357) (lf 141304224751809) (lf 999887084515360800) (lf 1204357)) (node (lf 87421577519247) (lf 1144021519011135528) (lf 87421577519247) (lf 87421577519247)) (node (lf 12953428125) (lf 9298113868637915480104) (lf 12953428125) (lf 12953428125)) (node (lf 1585318752055590944) (lf 5682236760618164142088) (lf 1585318752055590944) (lf 1585318752055590944))) (node (node (lf 1206980094170578948) (lf 3522869) (lf 999907975236288582) (lf 1206980094170578948)) (node (lf 6912532487) (lf 1117019164512288870) (lf 6912532487) (lf 6912532487)) (node (lf 1614019) (lf 9127223304) (lf 1614019) (lf 1614019)) (node (lf 16846282987) (lf 7305577262904345001996) (lf 16846282987) (lf 16846282987))) (node (node (lf 83418980840616371454885892) (lf 3178861) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 105015240155279) (lf 6198808653873847435288) (lf 105015240155279) (lf 105015240155279)) (node (lf 6375989319) (lf 10335182874) (lf 6375989319) (lf 6375989319)) (node (lf 2007267) (lf 8707583856803861233678) (lf 2007267) (lf 2007267))) (node (node (lf 85232590957989897410068490) (lf 136352529252472) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 93696104730989123072213014) (lf 7895981168451274506268) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 6376087635) (lf 16577511494) (lf 6376087635) (lf 6376087635)) (node (lf 17114816731) (lf 1062930883168305172) (lf 17114816731) (lf 17114816731)))) (node (node (node (lf 106501) (lf 3383707) (lf 107763951239216) (lf 106501)) (node (lf 35736342749209) (lf 131953072824366) (lf 35736342749209) (lf 35736342749209)) (node (lf 4362592287) (lf 8412553062806469427246) (lf 4362592287) (lf 4362592287)) (node (lf 7315693637) (lf 84671522357256) (lf 7315693637) (lf 7315693637))) (node (node (lf 87420906365063) (lf 3522881) (lf 14898937936) (lf 87420906365063)) (node (lf 10920724719606218145800) (lf 711654512695427100) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 5839052807) (lf 98415686582284) (lf 5839052807) (lf 5839052807)) (node (lf 139104127590573) (lf 7231916387398939181068) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 7822230218758660702340) (lf 3252619) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11215908654132681343016) (lf 6862900447727854010392) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 6107603027) (lf 12013797408) (lf 6107603027) (lf 6107603027)) (node (lf 8121131061) (lf 8117459183229922230286) (lf 8121131061) (lf 8121131061))) (node (node (lf 51129237069837) (lf 1135014318682636312) (lf 51129237069837) (lf 51129237069837)) (node (lf 4362543157) (lf 8412526031313100505116) (lf 4362543157) (lf 4362543157)) (node (lf 8389369947) (lf 135804450734160) (lf 8389369947) (lf 8389369947)) (node (lf 16980599021) (lf 7305703371390492999706) (lf 16980599021) (lf 16980599021)))) (node (node (node (lf 2617368583) (lf 3178773) (lf 122057602613296) (lf 2617368583)) (node (lf 106113677861009) (lf 131954483085370) (lf 106113677861009) (lf 106113677861009)) (node (lf 17114325167) (lf 1117024661869101120) (lf 17114325167) (lf 17114325167)) (node (lf 16040911047) (lf 108860778528776) (lf 16040911047) (lf 16040911047))) (node (node (lf 97316510998665) (lf 3162443) (lf 130856648556636) (lf 97316510998665)) (node (lf 128655344124076) (lf 864785696119324716) (lf 128655344124076) (lf 128655344124076)) (node (lf 180324605132808) (lf 98415820800014) (lf 180324605132808) (lf 180324605132808)) (node (lf 140203907735787) (lf 8781541968785162420236) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 7895918115861830975622) (lf 3359103) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 132504104607913) (lf 9150395792063801491480) (lf 132504104607913) (lf 132504104607913)) (node (lf 12544308438262509879364) (lf 999895880608145456) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 9298276040562678857908) (lf 9445732842930482954254) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 88521223348365) (lf 131951864864796) (lf 88521223348365) (lf 88521223348365)) (node (lf 16711688377) (lf 8486466129995403804700) (lf 16711688377) (lf 16711688377)) (node (lf 1826911) (lf 16577708126) (lf 1826911) (lf 1826911)) (node (lf 115457138711704186634616894) (lf 999883785980477466) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 84122371432583) (lf 3440927) (lf 999906875724660804) (lf 84122371432583)) (node (lf 6778363945) (lf 1117009268907638868) (lf 6778363945) (lf 6778363945)) (node (lf 12953526449) (lf 806225706286743560) (lf 12953526449) (lf 12953526449)) (node (lf 136355549855972) (lf 8191345235418162102280) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 10403094675) (lf 3318163) (lf 9445804944504986124382) (lf 10403094675)) (node (lf 130304007577741) (lf 1026937272937513044) (lf 130304007577741) (lf 130304007577741)) (node (lf 1925327) (lf 81369229582356) (lf 1925327) (lf 1925327)) (node (lf 17248952559) (lf 9445723834631716569100) (lf 17248952559) (lf 17248952559))) (node (node (lf 101715094446217) (lf 92368640958504) (lf 101715094446217) (lf 101715094446217)) (node (lf 1466531) (lf 6862900449926877265948) (lf 1466531) (lf 1466531)) (node (lf 52232641470535) (lf 16577495108) (lf 52232641470535) (lf 52232641470535)) (node (lf 16712114361) (lf 7305703368091958116372) (lf 16712114361) (lf 16712114361))) (node (node (lf 17044242358287) (lf 774711499381112872) (lf 17044242358287) (lf 17044242358287)) (node (lf 12819325083) (lf 9297996769550045495326) (lf 12819325083) (lf 12819325083)) (node (lf 1004422578034032798) (lf 1112518865097424988) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 8658083965) (lf 8707655924293503942688) (lf 8658083965) (lf 8658083965)))))) (node (node (node (node (node (lf 286725) (lf 8658067577) (lf 8191237162221244547104) (lf 286725)) (node (lf 86441664369572614550798358) (lf 864783491928686632) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12953542813) (lf 9150395800859894513704) (lf 12953542813) (lf 12953542813)) (node (lf 6376104017) (lf 1153043558988234803) (lf 6376104017) (lf 6376104017))) (node (node (lf 92919001391241) (lf 3309861) (lf 129755526299716) (lf 92919001391241)) (node (lf 10773348927599370633250) (lf 131955758227542) (lf 10773348927599370633250) (lf 10773348927599370633250)) (node (lf 17248559265) (lf 806241099449761800) (lf 17248559265) (lf 17248559265)) (node (lf 1925227) (lf 9445732839631948070920) (lf 1925227) (lf 1925227))) (node (node (lf 1220629) (lf 3162467) (lf 1220629) (lf 1220629)) (node (lf 34637904994319) (lf 131956697333860) (lf 34637904994319) (lf 34637904994319)) (node (lf 14832738501) (lf 1071955127537877012) (lf 14832738501) (lf 14832738501)) (node (lf 141303419347121) (lf 81373390077966) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 828746454143238280) (lf 107214464483380) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 7852171285) (lf 6346436651858344083484) (lf 7852171285) (lf 7852171285)) (node (lf 122609976631447) (lf 1062957276212330564) (lf 122609976631447) (lf 122609976631447)) (node (lf 8389615723) (lf 107762072190996) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 1597575) (lf 1157564759124410560) (lf 122056528871456) (lf 1597575)) (node (lf 122608365592719) (lf 963877534184423468) (lf 122608365592719) (lf 122608365592719)) (node (lf 16980025501) (lf 7822284272944942678060) (lf 16980025501) (lf 16980025501)) (node (lf 106993846205060452603936802) (lf 8117206978352254140424) (lf 106993846205060452603936802) (lf 106993846205060452603936802))) (node (node (lf 112711552868493) (lf 3506487) (lf 122059079008326) (lf 112711552868493)) (node (lf 11745419427) (lf 138554572824700) (lf 11745419427) (lf 11745419427)) (node (lf 6778691653) (lf 990890333439754248) (lf 6778691653) (lf 6778691653)) (node (lf 68726792478821) (lf 7231817308207136849932) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 86321931657349) (lf 3162479) (lf 86321931657349) (lf 86321931657349)) (node (lf 12819226767) (lf 7084252369413516525592) (lf 12819226767) (lf 12819226767)) (node (lf 7449731087) (lf 1112510064575086618) (lf 7449731087) (lf 7449731087)) (node (lf 2056419) (lf 8191147080333092323342) (lf 2056419) (lf 2056419))) (node (node (lf 837756402579759250) (lf 878288798956634136) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 2023609) (lf 6641611578635998052380) (lf 2023609) (lf 2023609)) (node (lf 14967087323) (lf 1062958375723958342) (lf 14967087323) (lf 14967087323)) (node (lf 70926889492573) (lf 129752305074196) (lf 70926889492573) (lf 70926889492573)))) (node (node (node (lf 9463472261) (lf 3195149) (lf 108863462883376) (lf 9463472261)) (node (lf 4362346525) (lf 954870335466537012) (lf 4362346525) (lf 4362346525)) (node (lf 4228243487) (lf 9150422829054728552500) (lf 4228243487) (lf 4228243487)) (node (lf 16443613413) (lf 720650712538939400) (lf 16443613413) (lf 16443613413))) (node (node (lf 927828394321764486) (lf 3260741) (lf 1062970465587003472) (lf 927828394321764486)) (node (lf 12416589993) (lf 1116978479159509020) (lf 12416589993) (lf 12416589993)) (node (lf 1035945575865442498) (lf 16577036300) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 9298226494919463764140) (lf 882782498147827724) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 5838675991) (lf 3473785) (lf 5838675991) (lf 5838675991)) (node (lf 97318524526737) (lf 6862945483724127797272) (lf 97318524526737) (lf 97318524526737)) (node (lf 14295916691) (lf 999887084515123232) (lf 14295916691) (lf 14295916691)) (node (lf 7852433461) (lf 1062927584633421838) (lf 7852433461) (lf 7852433461))) (node (node (lf 10478164982626875818004) (lf 878296495806578716) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 4362543129) (lf 7822257242551085383708) (lf 4362543129) (lf 4362543129)) (node (lf 68725718556701) (lf 130853897093200) (lf 68725718556701) (lf 68725718556701)) (node (lf 141304224653533) (lf 107762474844186) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 11208302727) (lf 3408153) (lf 8707863098672456384560) (lf 11208302727)) (node (lf 864779649611399312) (lf 1026927930309902400) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 11806492703664705568816) (lf 1144046262183510118) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 9076870067985174806694) (lf 9445624753240890982408) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 792713258540826760) (lf 3342667) (lf 130857722298476) (lf 792713258540826760)) (node (lf 7315267629) (lf 1144008873016803372) (lf 7315267629) (lf 7315267629)) (node (lf 647179) (lf 16577052686) (lf 647179) (lf 647179)) (node (lf 132507191861423) (lf 1062926485121794060) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 84626873552489231146975240) (lf 107212852920331) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 8855234388183685070992) (lf 9150422813661565763608) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 134705007206597) (lf 891820483057057843) (lf 134705007206597) (lf 134705007206597)) (node (lf 974935) (lf 84672327663636) (lf 974935) (lf 974935))) (node (node (lf 14832378013) (lf 878296495940796446) (lf 14832378013) (lf 14832378013)) (node (lf 1531963) (lf 9298194926834138529820) (lf 1531963) (lf 1531963)) (node (lf 8523603999) (lf 15972810803) (lf 8523603999) (lf 8523603999)) (node (lf 141304358887615) (lf 129752707727386) (lf 141304358887615) (lf 141304358887615))))) (node (node (node (node (lf 286727) (lf 141304359002361) (lf 891800692518862880) (lf 286727)) (node (lf 105014166282395) (lf 1026927928699289640) (lf 105014166282395) (lf 105014166282395)) (node (lf 16980074677) (lf 9150422822457658785832) (lf 16980074677) (lf 16980074677)) (node (lf 6376005665) (lf 7231754255613330292744) (lf 6376005665) (lf 6376005665))) (node (node (lf 756688309476966532) (lf 3211569) (lf 8707854102468317904964) (lf 756688309476966532)) (node (lf 10773348927599370633220) (lf 1035953271707844708) (lf 10773348927599370633220) (lf 10773348927599370633220)) (node (lf 141300197630113) (lf 891811141637423112) (lf 141300197630113) (lf 141300197630113)) (node (lf 7449960547) (lf 639588118269378572) (lf 7449960547) (lf 7449960547))) (node (node (lf 29139004497941) (lf 3457381) (lf 29139004497941) (lf 29139004497941)) (node (lf 61027123585039) (lf 136355549151352) (lf 61027123585039) (lf 61027123585039)) (node (lf 14832738445) (lf 882803943590625306) (lf 14832738445) (lf 14832738445)) (node (lf 958547) (lf 84671925010446) (lf 958547) (lf 958547))) (node (node (lf 32437673631771) (lf 117660831580246) (lf 32437673631771) (lf 32437673631771)) (node (lf 16443154581) (lf 7084306414808068325404) (lf 16443154581) (lf 16443154581)) (node (lf 1108007568553951382) (lf 108857020432435) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8523833403) (lf 8117459186528457113620) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 873787397950718084) (lf 3162371) (lf 8191345248612301635616) (lf 873787397950718084)) (node (lf 8191210140627843104910) (lf 131954482970668) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1135012671697354908) (lf 9298113870836938735660) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 8634112179769926238370) (lf 666607517010395144) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 918828892453732493) (lf 3440955) (lf 8191345269503022563398) (lf 918828892453732493)) (node (lf 15503515783) (lf 1144052856904466556) (lf 15503515783) (lf 15503515783)) (node (lf 954875284410613892) (lf 1152996279987888136) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 13429788191944845590572) (lf 8117261023746805940236) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 117108257235077) (lf 3342703) (lf 117108257235077) (lf 117108257235077)) (node (lf 131404458745999) (lf 1080949682676662296) (lf 131404458745999) (lf 131404458745999)) (node (lf 16040845519) (lf 1071941381091909658) (lf 16040845519) (lf 16040845519)) (node (lf 1859763) (lf 107761669537806) (lf 1859763) (lf 1859763))) (node (node (lf 981886983952621714) (lf 878304192119652376) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1564839) (lf 8486285986010308657180) (lf 1564839) (lf 1564839)) (node (lf 14967070931) (lf 1153057307581481030) (lf 14967070931) (lf 14967070931)) (node (lf 14020102025499227553884) (lf 8781641052375011262484) (lf 14020102025499227553884) (lf 14020102025499227553884)))) (node (node (node (lf 13221601413) (lf 3326221) (lf 8781541988576371720240) (lf 13221601413)) (node (lf 88521357631633) (lf 1135014320561684532) (lf 88521357631633) (lf 88521357631633)) (node (lf 12953575599) (lf 8412670162993851039802) (lf 12953575599) (lf 12953575599)) (node (lf 1099008066820260036) (lf 96766150443016) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 79724190736521) (lf 3211591) (lf 1071978764487606352) (lf 79724190736521)) (node (lf 11745468579) (lf 1026907586123563038) (lf 11745468579) (lf 11745468579)) (node (lf 8486466157489704943750) (lf 1071955127001006092) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 69826438291503) (lf 8781532961585907662860) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10268893319) (lf 3219847) (lf 10268893319) (lf 10268893319)) (node (lf 132504104607919) (lf 1080958478769815576) (lf 132504104607919) (lf 132504104607919)) (node (lf 1744981) (lf 98418102501424) (lf 1744981) (lf 1744981)) (node (lf 16712114357) (lf 122055320911886) (lf 16712114357) (lf 16712114357))) (node (node (lf 10805813403) (lf 878300893853155356) (lf 10805813403) (lf 10805813403)) (node (lf 8120639513) (lf 9297996768450533867548) (lf 8120639513) (lf 8120639513)) (node (lf 139103053717661) (lf 14764703795) (lf 139103053717661) (lf 139103053717661)) (node (lf 16980549869) (lf 891797393983979546) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 13355835527) (lf 3162395) (lf 108864805060676) (lf 13355835527)) (node (lf 1368227) (lf 1116999922857476160) (lf 1368227) (lf 1368227)) (node (lf 11806492703664302850080) (lf 12013461584) (lf 11806492703664302850080) (lf 11806492703664302850080)) (node (lf 16712081639) (lf 1062924286098538504) (lf 16712081639) (lf 16712081639))) (node (node (lf 1204243) (lf 3359063) (lf 8781650099156684619868) (lf 1204243)) (node (lf 11879686285) (lf 131953878761530) (lf 11879686285) (lf 11879686285)) (node (lf 12175328519692063621130) (lf 1153019920428040206) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 8855513644349823500462) (lf 122055186694156) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10330428900450345598984) (lf 107214866432011) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1466419) (lf 1117024659184746520) (lf 1466419) (lf 1466419)) (node (lf 1098999269653364932) (lf 107757508788275) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2023639) (lf 7231844334202947633172) (lf 2023639) (lf 2023639))) (node (node (lf 14832345229) (lf 963877533244899358) (lf 14832345229) (lf 14832345229)) (node (lf 1414197357163462682) (lf 1080956280149180446) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 140202699612375) (lf 17180917811) (lf 140202699612375) (lf 140202699612375)) (node (lf 9445881521099734106334) (lf 8707854079378573721626) (lf 9445881521099734106334) (lf 9445881521099734106334))))) (node (node (node (node (lf 548899) (lf 141304358969537) (lf 9445624766435030515744) (lf 548899)) (node (lf 105014166282383) (lf 1116985074618228776) (lf 105014166282383) (lf 105014166282383)) (node (lf 12953493677) (lf 9298023796645367906344) (lf 12953493677) (lf 12953493677)) (node (lf 8657805345) (lf 8117197971152999383048) (lf 8657805345) (lf 8657805345))) (node (node (lf 122891) (lf 3391797) (lf 9445804930211334963268) (lf 122891)) (node (lf 6912532515) (lf 1144039662764933220) (lf 6912532515) (lf 6912532515)) (node (lf 581699) (lf 98415418146824) (lf 581699) (lf 581699)) (node (lf 16846266603) (lf 5682263784414951669772) (lf 16846266603) (lf 16846266603))) (node (node (lf 46732801187861) (lf 3457383) (lf 46732801187861) (lf 46732801187861)) (node (lf 16040468655) (lf 1144050654458658936) (lf 16040468655) (lf 16040468655)) (node (lf 6376005711) (lf 84667764465690) (lf 6376005711) (lf 6376005711)) (node (lf 111830139851395718072385586) (lf 720654011073822734) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 85232590831888008332066826) (lf 16107307075) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 466967) (lf 9297915703657241051164) (lf 466967) (lf 466967)) (node (lf 1794139) (lf 13288128563) (lf 1794139) (lf 1794139)) (node (lf 16980599003) (lf 9932767252) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 73733) (lf 3449251) (lf 9445732852826087604256) (lf 73733)) (node (lf 18144022470681) (lf 878300895061114926) (lf 18144022470681) (lf 18144022470681)) (node (lf 1564735) (lf 9372062976718496792620) (lf 1564735) (lf 1564735)) (node (lf 6778806341) (lf 7231817306008113594376) (lf 6778806341) (lf 6778806341))) (node (node (lf 9961593097067773902854) (lf 3375425) (lf 9445732873716808532038) (lf 9961593097067773902854)) (node (lf 3825606697) (lf 774702708455473176) (lf 3825606697) (lf 3825606697)) (node (lf 1630279) (lf 882803942651101196) (lf 1630279) (lf 1630279)) (node (lf 132507057823917) (lf 720652911562194956) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 6641530511650192507012) (lf 3424627) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 35737416622125) (lf 6346391613663047041048) (lf 35737416622125) (lf 35737416622125)) (node (lf 663631) (lf 98417028759584) (lf 663631) (lf 663631)) (node (lf 8389599349) (lf 9445615749340171108366) (lf 8389599349) (lf 8389599349))) (node (node (lf 51129505521691) (lf 131951596429336) (lf 51129505521691) (lf 51129505521691)) (node (lf 2023575) (lf 6862999529118679597084) (lf 2023575) (lf 2023575)) (node (lf 16846119067) (lf 2023504) (lf 16846119067) (lf 16846119067)) (node (lf 141304224768221) (lf 8117288053041151606810) (lf 141304224768221) (lf 141304224768221)))) (node (node (node (lf 1006706695) (lf 3260687) (lf 1062946276331094064) (lf 1006706695)) (node (lf 88521223381137) (lf 963877535123947578) (lf 88521223381137) (lf 88521223381137)) (node (lf 12819325087) (lf 9298276008120105762874) (lf 12819325087) (lf 12819325087)) (node (lf 13208400238163494748198) (lf 8191237149027105013768) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 97316511015049) (lf 3424585) (lf 1153052355081388112) (lf 97316511015049)) (node (lf 12550791331) (lf 1144001176435408926) (lf 12550791331) (lf 12550791331)) (node (lf 5436383241) (lf 806241099852414990) (lf 5436383241) (lf 5436383241)) (node (lf 13503584176538449985582) (lf 8117459182130410602508) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 10671546503) (lf 3441021) (lf 10671546503) (lf 10671546503)) (node (lf 132504104607917) (lf 9297942723055982067736) (lf 132504104607917) (lf 132504104607917)) (node (lf 64327672045637) (lf 16577331248) (lf 64327672045637) (lf 64327672045637)) (node (lf 16443547861) (lf 8191345238716696985614) (lf 16443547861) (lf 16443547861))) (node (node (lf 10537361549) (lf 963877533110681628) (lf 10537361549) (lf 10537361549)) (node (lf 16711622837) (lf 9371810766343270563868) (lf 16711622837) (lf 16711622837)) (node (lf 1135028616763637916) (lf 14898937907) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 2089087) (lf 8781541976481743814682) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1122313) (lf 3326235) (lf 9445624786226239815748) (lf 1122313)) (node (lf 3557138467) (lf 1026937276360065108) (lf 3557138467) (lf 3557138467)) (node (lf 106115691323553) (lf 806221308240166920) (lf 106115691323553) (lf 106115691323553)) (node (lf 16175112361) (lf 129751499767816) (lf 16175112361) (lf 16175112361))) (node (node (lf 1812127763) (lf 3277149) (lf 9445804943405474496604) (lf 1812127763)) (node (lf 15906218125) (lf 1116998270368809024) (lf 15906218125) (lf 15906218125)) (node (lf 1925325) (lf 806241100255068180) (lf 1925325) (lf 1925325)) (node (lf 16175194349) (lf 8191345237617185357836) (lf 16175194349) (lf 16175194349))) (node (node (lf 88520954929289) (lf 85771571191836) (lf 88520954929289) (lf 88520954929289)) (node (lf 417811) (lf 9372080980121890029592) (lf 417811) (lf 417811)) (node (lf 9003002017000365523092) (lf 13153894451) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1693419988264583224) (lf 8707583860102396117012) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 52229017165851) (lf 1116999920575774750) (lf 52229017165851) (lf 52229017165851)) (node (lf 1532059) (lf 9150395795362336374814) (lf 1532059) (lf 1532059)) (node (lf 140202699579551) (lf 999920069864292403) (lf 140202699579551) (lf 140202699579551)) (node (lf 9408965512754617893054) (lf 96767761055776) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 1335429) (lf 141304224686273) (lf 1062937480238071840) (lf 1335429)) (node (lf 105014032031887) (lf 878300894926897196) (lf 105014032031887) (lf 105014032031887)) (node (lf 16980123821) (lf 9298275998224501112872) (lf 16980123821) (lf 16980123821)) (node (lf 1585337443887579168) (lf 7231763262812585050120) (lf 1585337443887579168) (lf 1585337443887579168))) (node (node (lf 1206988890263601156) (lf 3359031) (lf 1062958370958999622) (lf 1206988890263601156)) (node (lf 11342766243) (lf 1135033563021803622) (lf 11342766243) (lf 11342766243)) (node (lf 1630403) (lf 12013600776) (lf 1630403) (lf 1630403)) (node (lf 1958123) (lf 666609716033650700) (lf 1958123) (lf 1958123))) (node (node (lf 83418980840616371656237060) (lf 3195245) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 131404458762415) (lf 6346382606463792283672) (lf 131404458762415) (lf 131404458762415)) (node (lf 7449731143) (lf 12013748250) (lf 7449731143) (lf 7449731143)) (node (lf 2007251) (lf 8781370833098833657870) (lf 2007251) (lf 2007251))) (node (node (lf 102815008792731) (lf 138551552508028) (lf 102815008792731) (lf 102815008792731)) (node (lf 1515699) (lf 8412490002516081475612) (lf 1515699) (lf 1515699)) (node (lf 6376087579) (lf 990900775847247923) (lf 6376087579) (lf 6376087579)) (node (lf 17114816699) (lf 1071938082557263892) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 4630618117) (lf 3178761) (lf 8117450194722365145136) (lf 4630618117)) (node (lf 2214846489) (lf 1116999921649516590) (lf 2214846489) (lf 2214846489)) (node (lf 8523358271) (lf 9150422825756193669166) (lf 8523358271) (lf 8523358271)) (node (lf 13134604257418382426180) (lf 8117261021547782684680) (lf 13134604257418382426180) (lf 13134604257418382426180))) (node (node (lf 96216999387271) (lf 3547567) (lf 15838576720) (lf 96216999387271)) (node (lf 97318121824393) (lf 864776900026302492) (lf 97318121824393) (lf 97318121824393)) (node (lf 6912794631) (lf 135799081926668) (lf 6912794631) (lf 6912794631)) (node (lf 9298240007368016167116) (lf 792710505600253964) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 7822230220957683957892) (lf 3375481) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11215908654132681343016) (lf 8486213926217247342616) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 6107586579) (lf 10738393120) (lf 6107586579) (lf 6107586579)) (node (lf 8389566565) (lf 8707754993589701623822) (lf 8389566565) (lf 8389566565))) (node (node (lf 18143888187405) (lf 878288799225069596) (lf 18143888187405) (lf 18143888187405)) (node (lf 3825639465) (lf 8486313007608072929308) (lf 3825639465) (lf 3825639465)) (node (lf 68725718605909) (lf 122052099571763) (lf 68725718605909) (lf 68725718605909)) (node (lf 16980599005) (lf 792718202181648410) (lf 16980599005) (lf 16980599005)))) (node (node (node (lf 4764852231) (lf 3195157) (lf 129754184122416) (lf 4764852231)) (node (lf 725166411895472272) (lf 1116999922454822970) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 17114325151) (lf 1135039060378615872) (lf 17114325151) (lf 17114325151)) (node (lf 16040911015) (lf 8117459179931387346952) (lf 16040911015) (lf 16040911015))) (node (node (lf 97317584773261) (lf 3195211) (lf 140752253354076) (lf 97317584773261)) (node (lf 128655344107682) (lf 1026915282704957484) (lf 128655344107682) (lf 128655344107682)) (node (lf 180325276237832) (lf 78073312182286) (lf 180325276237832) (lf 180325276237832)) (node (lf 132507192090799) (lf 9445624755439914237964) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1253401) (lf 3383707) (lf 1253401) (lf 1253401)) (node (lf 132503030800529) (lf 9297969744653746339864) (lf 132503030800529) (lf 132503030800529)) (node (lf 12544308438262509879316) (lf 999897535378866224) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2023543) (lf 5903651739295679725588) (lf 2023543) (lf 2023543))) (node (node (lf 10805813397) (lf 131954482839580) (lf 10805813397) (lf 10805813397)) (node (lf 12416524441) (lf 9371909845535072895004) (lf 12416524441) (lf 12416524441)) (node (lf 8523604059) (lf 15838576691) (lf 8523604059) (lf 8523604059)) (node (lf 141304358985967) (lf 1071941381092147226) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 92919001325703) (lf 3490079) (lf 1062957271447371844) (lf 92919001325703)) (node (lf 6778429481) (lf 1135023667417153620) (lf 6778429481) (lf 6778429481)) (node (lf 12953526433) (lf 693629112828510216) (lf 12953526433) (lf 12953526433)) (node (lf 131956832239784) (lf 8707854069482969071624) (lf 131956832239784) (lf 131956832239784))) (node (node (lf 14161191059) (lf 3375457) (lf 14161191059) (lf 14161191059)) (node (lf 15906218125) (lf 131955623592020) (lf 15906218125) (lf 15906218125)) (node (lf 1794243) (lf 98416223453204) (lf 1794243) (lf 1794243)) (node (lf 16175194289) (lf 8781650055176219508748) (lf 16175194289) (lf 16175194289))) (node (node (lf 101715631349897) (lf 107213659177000) (lf 101715631349897) (lf 101715631349897)) (node (lf 1466515) (lf 7895918118056491204636) (lf 1466515) (lf 1466515)) (node (lf 12618104422856248672278) (lf 990899682174271556) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 17249018041) (lf 792714903646765076) (lf 17249018041) (lf 17249018041))) (node (node (lf 34636696870927) (lf 878296496611885096) (lf 34636696870927) (lf 34636696870927)) (node (lf 16845889723) (lf 1080969474288910366) (lf 16845889723) (lf 16845889723)) (node (lf 1144036915530088606) (lf 1153042459476811868) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 70927023841345) (lf 8781442900588476366880) (lf 70927023841345) (lf 70927023841345)))))) (node (node (node (node (node (lf 548869) (lf 70926889590849) (lf 8707745996286051516448) (lf 548869)) (node (lf 86441664369572614550765582) (lf 878307491728326696) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 16980123835) (lf 9297969753449839362088) (lf 16980123835) (lf 16980123835)) (node (lf 8657821789) (lf 1153043558988439646) (lf 8657821789) (lf 8657821789))) (node (node (lf 6198790635083801870468) (lf 3326245) (lf 130855037943876) (lf 6198790635083801870468)) (node (lf 10773348923201055637508) (lf 1117010368419266646) (lf 10773348923201055637508) (lf 10773348923201055637508)) (node (lf 106115288670369) (lf 882803942382665736) (lf 106115288670369) (lf 106115288670369)) (node (lf 7449976939) (lf 8781713103371979554824) (lf 7449976939) (lf 7449976939))) (node (node (lf 29138736029715) (lf 3309923) (lf 29138736029715) (lf 29138736029715)) (node (lf 61027123601455) (lf 1117018061578109028) (lf 61027123601455) (lf 61027123601455)) (node (lf 15906480325) (lf 720660606197432346) (lf 15906480325) (lf 15906480325)) (node (lf 17248952497) (lf 7231817309306648477710) (lf 17248952497) (lf 17248952497))) (node (node (lf 828750302635278472) (lf 107214867136570) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 11363716797751741530132) (lf 6420223628153316507676) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 118211661586583) (lf 1071964475467087940) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389615707) (lf 8117450179329202356244) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 1335443) (lf 1157564759124345024) (lf 129753110380576) (lf 1335443)) (node (lf 7010483411371519295630) (lf 1026927928967725100) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 16979959965) (lf 1080969475228434476) (lf 16979959965) (lf 16979959965)) (node (lf 15504023779) (lf 8707502788712033533960) (lf 15504023779) (lf 15504023779))) (node (node (lf 774704907479523460) (lf 3522871) (lf 129755660517446) (lf 774704907479523460)) (node (lf 15503515811) (lf 139654084452478) (lf 15503515811) (lf 15503515811)) (node (lf 11953940565910645915652) (lf 999897532694511624) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 68726792429613) (lf 7305604284502109274124) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 99516339658901) (lf 3211631) (lf 99516339658901) (lf 99516339658901)) (node (lf 16040583343) (lf 7822122132363240767512) (lf 16040583343) (lf 16040583343)) (node (lf 14966972615) (lf 999883785980239898) (lf 14966972615) (lf 14966972615)) (node (lf 2056403) (lf 8781442890692871716878) (lf 2056403) (lf 2056403))) (node (node (lf 981871590655615122) (lf 774702703288090648) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1564851) (lf 6862972507520915324956) (lf 1564851) (lf 1564851)) (node (lf 14832853203) (lf 1071965574978715718) (lf 14832853203) (lf 14832853203)) (node (lf 68727329366109) (lf 130851816718356) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 10000343173) (lf 3244301) (lf 8117459201921619902512) (lf 10000343173)) (node (lf 4362346521) (lf 1026927929504596020) (lf 4362346521) (lf 4362346521)) (node (lf 8523341871) (lf 9297996781644673400884) (lf 8523341871) (lf 8523341871)) (node (lf 15906676933) (lf 87970057289736) (lf 15906676933) (lf 15906676933))) (node (node (lf 927837190414786694) (lf 3293509) (lf 1071977664975962192) (lf 927837190414786694)) (node (lf 11879653513) (lf 1134992877669023772) (lf 11879653513) (lf 11879653513)) (node (lf 963883583311200390) (lf 990868890009886732) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 9298240007367613317292) (lf 107761535320076) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 5838725143) (lf 3506553) (lf 5838725143) (lf 5838725143)) (node (lf 97318524493969) (lf 7084306412609045069848) (lf 97318524493969) (lf 97318524493969)) (node (lf 14698602707) (lf 882803945067020336) (lf 14698602707) (lf 14698602707)) (node (lf 16980582645) (lf 1071934784022380558) (lf 16980582645) (lf 16980582645))) (node (node (lf 10478164982626875817996) (lf 783712100156669963) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 8120705081) (lf 7896044218846057807900) (lf 8120705081) (lf 8120705081)) (node (lf 12839492372788973043740) (lf 135805658841168) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 17249050861) (lf 8117450182627737239578) (lf 17249050861) (lf 17249050861)))) (node (node (node (lf 13355786375) (lf 3424537) (lf 8781650074967428808752) (lf 13355786375)) (node (lf 1335331) (lf 1035935129564659776) (lf 1335331) (lf 1335331)) (node (lf 11806492703664705568800) (lf 1135043461646352504) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16175128805) (lf 9127460872) (lf 16175128805) (lf 16175128805))) (node (node (lf 792721505079378060) (lf 3342675) (lf 140753327095916) (lf 792721505079378060)) (node (lf 59926672416781) (lf 131953073455150) (lf 59926672416781) (lf 59926672416781)) (node (lf 745539) (lf 990869989521514510) (lf 745539) (lf 745539)) (node (lf 140203773452463) (lf 1071933684510752780) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10330320810210796666888) (lf 107212987154443) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 8855301943827497320592) (lf 9297996766251510611992) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 121510330671253) (lf 891820490371940420) (lf 121510330671253) (lf 121510330671253)) (node (lf 2040055) (lf 8117261028144852451348) (lf 2040055) (lf 2040055))) (node (node (lf 10537312397) (lf 878300893987373086) (lf 10537312397) (lf 10537312397)) (node (lf 1414164371814629402) (lf 1135039057962696732) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 69825364451359) (lf 15973376110) (lf 69825364451359) (lf 69825364451359)) (node (lf 141304358756543) (lf 130852219371546) (lf 141304358756543) (lf 141304358756543))))) (node (node (node (node (lf 548871) (lf 141304359002353) (lf 108862389141536) (lf 548871)) (node (lf 122606352326811) (lf 1035935127954047016) (lf 122606352326811) (lf 122606352326811)) (node (lf 12550774941) (lf 9297996775047603634216) (lf 12550774941) (lf 12550774941)) (node (lf 8657821729) (lf 7305541231908302716936) (lf 8657821729) (lf 8657821729))) (node (node (lf 756688309946753158) (lf 3309873) (lf 8781650085962545086532) (lf 756688309946753158)) (node (lf 3154452519) (lf 131956697751652) (lf 3154452519) (lf 3154452519)) (node (lf 9445602264933327044768) (lf 891787500996575240) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 8255299691) (lf 78074720927756) (lf 8255299691) (lf 8255299691))) (node (node (lf 46731190542357) (lf 3359079) (lf 46731190542357) (lf 46731190542357)) (node (lf 11879702695) (lf 138554572406908) (lf 11879702695) (lf 11879702695)) (node (lf 15906480269) (lf 891797393312735258) (lf 15906480269) (lf 15906480269)) (node (lf 1007715) (lf 6493974567954688507918) (lf 1007715) (lf 1007715))) (node (node (lf 50031738724379) (lf 125357412974692) (lf 50031738724379) (lf 50031738724379)) (node (lf 1098979476296319124) (lf 7822176177757792567324) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1108003719927611542) (lf 108863664291910) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8255266875) (lf 8707754996888236507156) (lf 8255266875) (lf 8255266875)))) (node (node (node (lf 1089541) (lf 3195139) (lf 8707854082677108604960) (lf 1089541)) (node (lf 8191210140627843072142) (lf 1116999921515298860) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1135012671697289372) (lf 1117024660526923820) (lf 1135012671697289372) (lf 1135012671697289372)) (node (lf 1876069) (lf 81372987424776) (lf 1876069) (lf 1876069))) (node (node (lf 918828892453707908) (lf 3506491) (lf 8781641079862801956934) (lf 918828892453707908)) (node (lf 8486285992611741450374) (lf 702645114417414168) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1026932878448541828) (lf 806222408020246540) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1639378441399468076) (lf 9445426597056309575692) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 117110136316053) (lf 3482023) (lf 117110136316053) (lf 117110136316053)) (node (lf 8781505959783715618958) (lf 9150287705672744402968) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14966972559) (lf 882803943993278496) (lf 14966972559) (lf 14966972559)) (node (lf 1728691) (lf 8117450176030667472910) (lf 1728691) (lf 1728691))) (node (node (lf 1286173) (lf 878307490654584856) (lf 1286173) (lf 1286173)) (node (lf 1564823) (lf 1080959578549895196) (lf 1564823) (lf 1564823)) (node (lf 16846151899) (lf 655411) (lf 16846151899) (lf 16846151899)) (node (lf 14020088513050675347548) (lf 9445732846229017837588) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 13221666949) (lf 3162383) (lf 11811815472) (lf 13221666949)) (node (lf 88521357598865) (lf 1144021519816441908) (lf 88521357598865) (lf 88521357598865)) (node (lf 12953575583) (lf 8486457139288823463994) (lf 12953575583) (lf 12953575583)) (node (lf 1892455) (lf 882780299124572168) (lf 1892455) (lf 1892455))) (node (node (lf 88520417992845) (lf 3227975) (lf 1153043558988234832) (lf 88520417992845)) (node (lf 12550791341) (lf 131951999713310) (lf 12550791341) (lf 12550791341)) (node (lf 5436399685) (lf 666610813599121422) (lf 5436399685) (lf 5436399685)) (node (lf 61029808201775) (lf 9445615748240659480588) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 14429659287) (lf 3375485) (lf 14429659287) (lf 14429659287)) (node (lf 132503030849681) (lf 9150359763266782461976) (lf 132503030849681) (lf 132503030849681)) (node (lf 51132995625029) (lf 11811577904) (lf 51132995625029) (lf 51132995625029)) (node (lf 16980549861) (lf 129751902421006) (lf 16980549861) (lf 16980549861))) (node (node (lf 121506840682651) (lf 878304192388087836) (lf 121506840682651) (lf 121506840682651)) (node (lf 12953526453) (lf 1080969474154692636) (lf 12953526453) (lf 12953526453)) (node (lf 1135028616763703500) (lf 14765416540) (lf 1135028616763703500) (lf 1135028616763703500)) (node (lf 16980549853) (lf 108861986488346) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 13355901063) (lf 3195163) (lf 8117459212916736180292) (lf 13355901063)) (node (lf 1859747) (lf 1135014321366990912) (lf 1859747) (lf 1859747)) (node (lf 12953575601) (lf 2023475) (lf 12953575601) (lf 12953575601)) (node (lf 16175128745) (lf 1071931485487497224) (lf 16175128745) (lf 16175128745))) (node (node (lf 1543675923) (lf 3408215) (lf 9445732885811436437596) (lf 1543675923)) (node (lf 15906250925) (lf 1116994971833925690) (lf 15906250925) (lf 15906250925)) (node (lf 1695949) (lf 693635709898276884) (lf 1695949) (lf 1695949)) (node (lf 9372026984762365821102) (lf 129751768203276) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 10330428900450345582600) (lf 107215269134347) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 434227) (lf 1135039057694261272) (lf 434227) (lf 434227)) (node (lf 990909030104334484) (lf 107764152664132) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2039929) (lf 720657309608706068) (lf 2039929) (lf 2039929))) (node (node (lf 8117288054694580748428) (lf 1026927928028200990) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1564859) (lf 1080958479172468766) (lf 1564859) (lf 1564859)) (node (lf 122610245099679) (lf 17181335680) (lf 122610245099679) (lf 122610245099679)) (node (lf 9445881521099734106302) (lf 7231916398394055458848) (lf 9445881521099734106302) (lf 9445881521099734106302))))) (node (node (node (node (lf 77978150488493595035746308) (lf 141304358904001) (lf 10738073632) (lf 77978150488493595035746308)) (node (lf 122606352326799) (lf 1116999921246863400) (lf 122606352326799) (lf 122606352326799)) (node (lf 12953493661) (lf 9371810772940340330536) (lf 12953493661) (lf 12953493661)) (node (lf 8657707041) (lf 8190984947447971807240) (lf 8657707041) (lf 8657707041))) (node (node (lf 221195) (lf 3424565) (lf 13288210502) (lf 221195)) (node (lf 3154436103) (lf 131956831207491) (lf 3154436103) (lf 3154436103)) (node (lf 680003) (lf 74774777298952) (lf 680003) (lf 680003)) (node (lf 1941739) (lf 5903624713299868942348) (lf 1941739) (lf 1941739))) (node (node (lf 83417800140907063963435012) (lf 3506535) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 97318524477583) (lf 1144052853481914492) (lf 97318524477583) (lf 97318524477583)) (node (lf 7449747535) (lf 98416626106394) (lf 7449747535) (lf 7449747535)) (node (lf 2023669) (lf 87970459942926) (lf 2023669) (lf 2023669))) (node (node (lf 85232590957989897477251082) (lf 16107724944) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 516135) (lf 6862963500321660567580) (lf 516135) (lf 516135)) (node (lf 6376104027) (lf 13289021510) (lf 6376104027) (lf 6376104027)) (node (lf 16980598971) (lf 990873288056635412) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 4630585349) (lf 3514795) (lf 8781713116566119088160) (lf 4630585349)) (node (lf 35736342749213) (lf 878307492130979886) (lf 35736342749213) (lf 35736342749213)) (node (lf 4362592315) (lf 6862999539014284247086) (lf 4362592315) (lf 4362592315)) (node (lf 64328745918533) (lf 7305604282303086018568) (lf 64328745918533) (lf 64328745918533))) (node (node (lf 9961593105863866925062) (lf 3408193) (lf 9445795924111591833670) (lf 9961593105863866925062)) (node (lf 3288670217) (lf 954846693550620696) (lf 3288670217) (lf 3288670217)) (node (lf 6912860231) (lf 891811141905858572) (lf 6912860231) (lf 6912860231)) (node (lf 139104396091565) (lf 87970325725196) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 7822122132367603810436) (lf 3506547) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 35737416622121) (lf 6420178589958019465240) (lf 35737416622121) (lf 35737416622121)) (node (lf 1728595) (lf 87968916832288) (lf 1728595) (lf 1728595)) (node (lf 8121131109) (lf 891790796914212878) (lf 8121131109) (lf 8121131109))) (node (node (lf 15944730714125) (lf 131954482806808) (lf 15944730714125) (lf 15944730714125)) (node (lf 9076653869361316282518) (lf 7822230220953321111580) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 9224371956933029675162) (lf 120952453726259) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17249050875) (lf 8707583863400931000346) (lf 17249050875) (lf 17249050875)))) (node (node (node (lf 4764803079) (lf 3293455) (lf 1071953475720052784) (lf 4764803079)) (node (lf 106113677893785) (lf 1026927929907249210) (lf 106113677893785) (lf 106113677893785)) (node (lf 17114325179) (lf 1080981571198697536) (lf 17114325179) (lf 17114325179)) (node (lf 16040911075) (lf 9445615746041636225032) (lf 16040911075) (lf 16040911075))) (node (node (lf 97317584773263) (lf 3490121) (lf 122060555403356) (lf 97317584773263)) (node (lf 102266259734690) (lf 131952670801960) (lf 102266259734690) (lf 102266259734690)) (node (lf 180325276237892) (lf 882803942785318926) (lf 180325276237892) (lf 180325276237892)) (node (lf 13503584176538181550126) (lf 8191246158425383026700) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 14429708439) (lf 3473789) (lf 14429708439) (lf 14429708439)) (node (lf 132503030833297) (lf 6862999526919656341528) (lf 132503030833297) (lf 132503030833297)) (node (lf 51132995510293) (lf 990888681219186736) (lf 51132995510293) (lf 51132995510293)) (node (lf 16443547829) (lf 9445723835731228196878) (lf 16443547829) (lf 16443547829))) (node (node (lf 121506572230797) (lf 1026927927893983260) (lf 121506572230797) (lf 121506572230797)) (node (lf 12953526441) (lf 8412670146501176623132) (lf 12953526441) (lf 12953526441)) (node (lf 9298154428528259072156) (lf 14899634270) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 70927023726687) (lf 10335420442) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 2751668233) (lf 3490077) (lf 13153992772) (lf 2751668233)) (node (lf 6778429475) (lf 131955623100483) (lf 6778429475) (lf 6778429475)) (node (lf 141300197744817) (lf 806222407751811080) (lf 141300197744817) (lf 141300197744817)) (node (lf 16711983273) (lf 130851011411976) (lf 16711983273) (lf 16711983273))) (node (node (lf 5570256915) (lf 3162463) (lf 8781713150650979549278) (lf 5570256915)) (node (lf 11879686285) (lf 1135012668878323776) (lf 11879686285) (lf 11879686285)) (node (lf 1695939) (lf 882803943187972116) (lf 1695939) (lf 1695939)) (node (lf 141303419363565) (lf 8707854071681992327180) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 88520954912905) (lf 107212853870620) (lf 88520954912905) (lf 88520954912905)) (node (lf 1482931) (lf 6420178592157042720796) (lf 1482931) (lf 1482931)) (node (lf 1098999269653250196) (lf 13154803780) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 1693423836756623416) (lf 8781370836397368541204) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 18144022421519) (lf 1135014319085289502) (lf 18144022421519) (lf 18144022421519)) (node (lf 2056379) (lf 8486340030305348829214) (lf 2056379) (lf 2056379)) (node (lf 140202699514015) (lf 999920075568562268) (lf 140202699514015) (lf 140202699514015)) (node (lf 2105473) (lf 8117360113933724549152) (lf 2105473) (lf 2105473))))) (node (node (node (node (lf 1597573) (lf 141303956250817) (lf 1071944679627030560) (lf 1597573)) (node (lf 122606218076303) (lf 864785690951942188) (lf 122606218076303) (lf 122606218076303)) (node (lf 16980123805) (lf 9372062974519473537064) (lf 16980123805) (lf 16980123805)) (node (lf 1585337443753263136) (lf 7305550239107557474312) (lf 1585337443753263136) (lf 1585337443753263136))) (node (node (lf 1206988891270258698) (lf 3408183) (lf 1071965570347958342) (lf 1206988891270258698)) (node (lf 11745435815) (lf 1144040762276560998) (lf 11745435815) (lf 11745435815)) (node (lf 1728707) (lf 9127780360) (lf 1728707) (lf 1728707)) (node (lf 1925347) (lf 81373255860236) (lf 1925347) (lf 1925347))) (node (node (lf 86321931657363) (lf 3244397) (lf 86321931657363) (lf 86321931657363)) (node (lf 131403519221903) (lf 6420169582758764707864) (lf 131403519221903) (lf 131403519221903)) (node (lf 5302181903) (lf 16577151002) (lf 5302181903) (lf 5302181903)) (node (lf 2007219) (lf 7231916388498450808846) (lf 2007219) (lf 2007219))) (node (node (lf 120407194837147) (lf 139651064135806) (lf 120407194837147) (lf 120407194837147)) (node (lf 1564857) (lf 1080958479038251036) (lf 1564857) (lf 1564857)) (node (lf 6107586587) (lf 999907975236206643) (lf 6107586587) (lf 6107586587)) (node (lf 9372081034554964132026) (lf 1153002877057892372) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 172037) (lf 3211529) (lf 8191237171017337569328) (lf 172037)) (node (lf 4362346527) (lf 1135014320159031342) (lf 4362346527) (lf 4362346527)) (node (lf 4228341807) (lf 7822257255745224917044) (lf 4228341807) (lf 4228341807)) (node (lf 15906676963) (lf 8781343808202534502408) (lf 15906676963) (lf 15906676963))) (node (node (lf 96217938927759) (lf 3178821) (lf 15972810832) (lf 96217938927759)) (node (lf 11879653543) (lf 954848892573876252) (lf 11879653543) (lf 11879653543)) (node (lf 56630151012359) (lf 9395658764) (lf 56630151012359) (lf 56630151012359)) (node (lf 9298240007368016167084) (lf 96766418878476) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 7822230220957885309060) (lf 3408249) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1369121227842879528) (lf 1080950782188306456) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 102157552558725185994768402) (lf 16577200160) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8389566549) (lf 9530114062) (lf 8389566549) (lf 8389566549))) (node (node (lf 51129505521685) (lf 756690503801831452) (lf 51129505521685) (lf 51129505521685)) (node (lf 3825639449) (lf 1080962877084827676) (lf 3825639449) (lf 3825639449)) (node (lf 8389369941) (lf 122057803939920) (lf 8389369941) (lf 8389369941)) (node (lf 141304224719085) (lf 96767358402586) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 4765048839) (lf 3227925) (lf 130853695766576) (lf 4765048839)) (node (lf 864779649745649816) (lf 1135014320964337722) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 1581121) (lf 9298185950421209350228) (lf 1581121) (lf 1581121)) (node (lf 15503777959) (lf 8191246156226359771144) (lf 15503777959) (lf 15503777959))) (node (node (lf 97317584773257) (lf 3244363) (lf 129757271130206) (lf 97317584773257)) (node (lf 128655344124066) (lf 131952939237420) (lf 128655344124066) (lf 128655344124066)) (node (lf 180325276221448) (lf 135799216144398) (lf 180325276221448) (lf 180325276221448)) (node (lf 140203907735783) (lf 9395896332) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 13745439023113) (lf 3408255) (lf 13745439023113) (lf 13745439023113)) (node (lf 132504104607889) (lf 7822257240352062128152) (lf 132504104607889) (lf 132504104607889)) (node (lf 121510330785989) (lf 1062947930162167856) (lf 121510330785989) (lf 121510330785989)) (node (lf 991351) (lf 7231817312605183361044) (lf 991351) (lf 991351))) (node (node (lf 121506840682645) (lf 1116999920441557020) (lf 121506840682645) (lf 121506840682645)) (node (lf 16711622825) (lf 9150611967044938924060) (lf 16711622825) (lf 16711622825)) (node (lf 6376087583) (lf 15839158380) (lf 6376087583) (lf 6376087583)) (node (lf 141304358985951) (lf 1153006175592775706) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 84122371432581) (lf 3277089) (lf 1071964470836330564) (lf 84122371432581)) (node (lf 6778331141) (lf 1144030866671910996) (lf 6778331141) (lf 6778331141)) (node (lf 17248559289) (lf 806229004821676040) (lf 17248559289) (lf 17248559289)) (node (lf 136354878750888) (lf 9445723832432693313544) (lf 136354878750888) (lf 136354878750888))) (node (node (lf 10403111059) (lf 3440993) (lf 10403111059) (lf 10403111059)) (node (lf 1433647) (lf 1135023663994601556) (lf 1433647) (lf 1433647)) (node (lf 1925315) (lf 9932529684) (lf 1925315) (lf 1925315)) (node (lf 141303419363505) (lf 9445732841830971326476) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 6789122479188201341064) (lf 94567664214060) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1482805) (lf 8486213928416270598172) (lf 1482805) (lf 1482805)) (node (lf 12618104419007622332438) (lf 1112510067393658948) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1153058410315284664) (lf 96766955749396) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 52228882915343) (lf 878300894658461736) (lf 52228882915343) (lf 52228882915343)) (node (lf 16845856923) (lf 8412490009113151242280) (lf 16845856923) (lf 16845856923)) (node (lf 1144036915530023070) (lf 1153057309057876060) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 8658083961) (lf 882793493264105504) (lf 8658083961) (lf 8658083961)))))))
set_option maxRecDepth 524288 in
private def p40494 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21f28e7c49b239d4a7e9458730a53b052c8e5522b843e48aa929c82724a61bba94dc2ff06814a6624d8505247d49e6282927890bb253442e5297a14a148c79c5279893649e42e752958aca157c93b52798aca157c93c51a78eda469a949c8ff11ab250c46a52918eda055c2c7528f8236217e49d885ea51b250447f486d90da252c45f528b89421a7c28152898d424a12943c26f00594a1634f8730a507018406680c6a5030ca4923527f8b4a175293ec0cd22b549ee0308045019a022a93cd2770a0546963b691a4a4ef1a6c34c8730a4eb085c905527385be008c065527188f20edc3be882aa4df0f9416f4921909623ec490926d8c761aa2914c20f245149ae2d7869b0a0549a60148502a4cf0f9416e52658b6206a2931c26f05bd1b7636e8502a4c31f8c377525f937a094c4e8525d89421cc292dc5a5247d49660ae8078a35f072c8d780a8a4af0dfc14651af89e6069a272c4e509c246ba92ac1770111494e17f845f0681494600d81aaa49f15342e3524d8b6206b2426c8b31099492e37d87dd0ddd21fe494887ea4931bec923c69d0ddd491634e82df0056140a921c91312862582920c0cf244e0064062523f8d3a140a91ec0c92477032c91cc06101d548de2d2920aa46b16942ff523380c20334062523181f645b2917c06101a60312911c031244548b634e82dea45703ec914c5b1034d489e28680cf03c602a2912c0310139488e27191fea4431db43b48602a43f13cc277921d8eda1da42fc521b83ca099290cc0d7242f0c7c06351ed842e47b290ac3f50351484e0d991cd01e246aa439c92910e5484630990daa41f1bfc377520d8c264002905c7e30bfd4826024808ca40f1edc3e18730a40b019c264520387ee1e7a900c2b7067d47fe8fc809c88f311e424583b6a3fb13c48fdc37d06f600b28fcd1190d5547de15b8282a3eb435c8f9c613204947c60be8088a3df196c26451ed8652032a8f5c15d048e02341588342a3d31e8435551e790561b8c41251e58652031a8f1d0910c22422a447c8fb111d478610581a6a3bf085c2fd51dd899e42aa8edc01b23b3143c05751d7893a44341db84c909960a74293802d0a9216328ead1d123a70b041db51d1859205ec04651cf809e14142b384aca28f142c8a351cd812600e40de809aa397022c04483dd030547261088215076d471e01c80a122321aa28e2c8fb1241180628480ae8bfb180427c85fca38713ec28085faa3831b8436d8502a37f054c2c651858ed2115c8c247f18ed21fc28dec1e503ba15c2427c84f129620f28c9c3a3073e08c2472c8e509d9210649d884092b7464c4ad51bb90a224764a6891ca26f1d9c89b5187a30e0e1a8dcc451102e123a1f5c371031a0faa8dbc37107d546d64ae895aa36716740ff8194a3630ebc24751af81e206528d6d1a3013923064a688c0a35706548d4d11d1085469e0ab91a58a82163a8d1c84d1166232244bc943112d4686089838691532574454519f83763d7a41ac89707d220d44564e33837638ca8ced189070d466e31f8730845b08b41c35199889e123a8cbc45b0dd923b68c988eca2b31d4c1c7489b840a0e6c8ac887a907320e444d438786de0e1a8cac7690f221fb2474c95311d13ec60dc8fb082d7462c0b5519392ba24f28c8c1150b8206347b3518f917225064a18940a31b05b48c5c837128d08b644a893e845308a41d7822c9d4706e475148bb907222ea8c1d18302d9219e4a18866922b24bc48a493190c605a241dc83b12621c528c4c89510c9461e45b889592a622528c2c79d0fe1227641d889d0735243e4ae890ea307219c4a188b89ebb07047ae51818f221cc28bfc757071d0c6618c83b69ee7133c6464869837606cc7b94837906e21a28bec3790ed21e74398438f86ee0e3a8bdc78907d145e64ae88eca2ef1e443f7517583be09928b8d171023145ce0a78184a2e32314430c92910c145be2a08572a2db16ac0d3512b8eda053c2a0858c88d710e4235839b225622d20c4c7190e4e15c20c0c189074606028b5c20f22d303ec0d3516783c6459602680a8a2c7076c8b0c04b0151457e2448477076d457648f88c39276230a2c0c7650b01456e286804b03d202a2884c04d221145664a188a0899312742644577809a1424055456f8ade1c742bb51578e321c9c2b65155825e15ca8a9c03b05c602748a8c33f229f21144a6888ca29b0314063808b0112055c22c83dd2219452e18a86eca29324a447a51478d2e140a8a2c6910a05450e17a86c0a28305dc09a488591f6221289fc5ad0e610fc61f8820d034944f618480b6a2770bd436151398b62140a88bc03b222e0276049809ca26f1d1c3bf40b7812a02da89ac313018d44ce011801d22630b1c045512f87b2123a896c57d0e2a23bc4a989329197252c465512b92ba2272894c4d12155449e01580230cb61322892c05d016d448e42191219296213a88fc175076d44764a5886ca23721bc4a68850a233248447d884aa22f0a1c88ac847110724ec44151138b7e1cfc3d5490192062402888c43707d30dc41f441258a7215f208fc11f024a00b2887c52d0de144363b582a3076d442e29880caa2131424257510787b2096c0c346e78ed21b9c882c2ab0cc931261e083c71891440e0a7858ca2030b1415f83b698c31d8c3b28c60a1ff0eec23250fd8c42194a3b8c75f0ee1) (ReplayFast.packedGroup 6 0x1e743fa519b8c8a466a9c9c4ef09f61b029c8c91511414e3e3d085c6a71b15042c6534b8a4a4d2a276c87309d94e2e34886f50d814e260768198a70f16640cc511f82fa447a464c8c9109a026a9c2c54d02314e0e28387030c8e1b02436c86d26f94e060338088a6931bec49b87e326914dfe3f185f8a6fb03c40dc8194a6f705440aa802ca6f3448405a537790e6215405a537581e206529b9c85101694dc63d086aca6df1e94357536d81ba0bb49b3801d014d4dae3aa864ca6d31a942e3486d90da15429b3c2ed25a14d9632d84c4a6c7099c91651398a5a44e29b0c62f095d4d7e17f80b6a6bb019c016535b8a0224da9acc7a50d55499e0788599012a21c417f80b710a221bc00b930f04ce499a438c2d905b6099c1f2883110e20662937c26724dd4d5e0ae8118a6ab13bc0545353906e05b29a8c0dd26994d3e17680a6a2cb14248b2534d85da15da9a5c05522794d2628086e8a68f06ec04f534591c600642585343839245a29a0d2e9095d4cfe18883b6a67b037c1638368a677119c45588b6a6731bcc2fe93378c9e4cd62bc84c0a66713e418980c8a6630bfc065532f8b32065a996c5630e614cae4588962a653070c01c80a0a64f013c2595273839249ca992c01d05b14c8e2d889368aa3155c253453f8aa215ec079853ea643058c03c531f8fc6209a98ec17505854c6e32784c0a63324ac369531780924c56033808aa62344742cc931103294c4e88e859903324c4600988a2a61f1664986c0f103314c2e32787d50da14c26018809aa56b05dc95a53078a0a013c2b384b2a60b1a74981c5292603196c37652ff8b3a252a97ec05501694bee1739224a5f305c40bc83b6a5ef14a426352f581ae0c7c29880c8a57f09dc41652b380aa02da940c4fb05b149d6295806d019549ce07d8136a49719741575237813a000405b521386124492905c1ff126647be00580b4a3ab1a1c18486d4a3a301b447142c3857a0b0c1db51c78a5601b406251b380aa46ae4219121016d455628292f2a29b0f9487fc53124e543f618980ca92bb011c8ea495380c245324a8c0972425253604991c6929700e48d546dd8a621b724a1c531256524ee34d924a9273011c8e849378a5a482a49ac53124e924ce04b91b290d306dc434492f8eb24552492c76321f919563b186548ca31d8c32846538ec6194a253c493094d0f9e1b883e68afb1d942be41258eca04923bbc75f0eed1dce3af87728eeb1d7c3ba457f8eca15fa3edc7610fb51f663b087d88983125426043ed86e20fb20cdc0970335064e04b81928333025c0cc4197812e065a0cac097032902e604a80b88167025405940b5812a02d2486c43721fd026e049809a813f024c04f40a181260282485c5312501240e29792be91c714a48f748bd8a5a48da458c8bd1161222645e888890d722f443548b39286238a44fc943113d20ce4598832910f22cc4434875916621d242cc8b310b1236e4a688da802f253400b4881929a22022d1c9030b4523c648188f091d7240c47548d79206235a43bc90310ed2426497890c920f254c499490592a6254247dc953121522ae4a988aa90f3257443c48e191f62382418c93b1061233e49d88ce91bf252c46f48a39296228a416c94b105923de4a5892491e7252c47b471592721c52473c9370e29238e49a87148c4b242431248e1920e189246fc9050c49168e47985a28a7f239c29f44ed91c213b246ec8df09d9236e46e84ec914b238c27648a391b613b21cdc8a507352286451839a913f22841cd482f913e0e6a00bc82f002d20ce4198016906320c400b482d905a005a892c51f012a4492979c049095d46fe2a491bea2ef1da48bb44cd893a1332262c49d09891fb63b487ec8feb1da43fa47ef8ed21fba2a5c49f0a9512b624d84ac8fe71da43f9410386fa040a3bfc7670efd44163b591048ccb1dac33244cb893a132a263c49d098d18b6250862c8957126c25544b3893612ca258c49b0961449e2949126a2071db4881458b8eda162a2c9c76d0b2516363b6858c8b231db42c8432b8a620caa630c75f18c1442624d9108a5e3035c494c06d0a5644d247cc92911f146ae04981b701e246ac05052ef804e0b4c0d552ed8a52140a966c5a925994bae18b83b6925723ec49552e98c82192439844af893612ba8efc52f0b4a477a973c271022d485e2989216a5bf018c96f52e588ea0c741b452e381ba14340f192e185da02b296cc0d925b14b7e03283b6a5bb1a1c36a51678a0a03748b352db8a5a16942fd52d98a1a078c96bc04501514b562829166a5a7073c8b64091858e023e047801901214b4634e831505b10cae035832b018d4b3e10d83b6a59b169c39852cb85920eda453c39b117a229a437c94d10dd498e34f9262a5931a0c34086270cc94b1e3bc882aa57f16c410f92be908b253442252c5893e140a961c7a518b94b0653887ff14d923d647a8929118949163719244a57f069c01080c4a57b1e6c3f8514fa29e0d0a95dc2d10a054ae619283b6a56f018495ac047010d4ace3f2832d0ddd4ac6194910a8dbb031406480250db94abe194869d05b1163e3b6858ea55b1cc493b84a10a054aae1bf813aa5531a8439852a78efa20a2489c94312254a9634e82da912322cc44852a38a821cc2499c9330e2949263f19248a54300840d6527386521a74939487d9206)) (q (ReplayFast.packedGroup 6 0x272a9dc6870a2e228a9bcc05526f2210a907c7e3241d54e60e6951eaa6f0b9c355553583ba5096242825e8bb30574a1245d38ba613cc2ec41a38a02068c16f553389ea0b7aa98c15502960222a39c04528e54b860f692e0aa5f213449651f9a3f20282a96c5b1041e17eaa95c04912a54df62cc937caa530bd4a93c69705b95496298922e91eb23d42e3552382f60e2409a55219096215c04e80010169547e27a84f307ea54760d5951b804e0b72a8cc0390386026aa8bc1bb2a2b00f404d5513892600f42ab81c30136210c42388491146230c8a49369094d51960b081b101e2046442d9121223a51929aac04526aa4a0aa88c0fb2a1f0fd40d554738a1e51caa86c53125051b1e39b87708d7f1afc27a86c690cb133c386c4d11ccd15f60a283bf02d2218c4329179112a15f43868386854b00b48fd82a5076d542e0a1823d02d954263c987950a05541e22387d8aa0b019c47155038936141428155018e761dd2a7fc72b0766161c33254fd8f1a46daa7dc22b04620934a7cc06d0a56031aa7bc73f078a46828bbc80f08b61b8c8bb54f5887a119aa79c6df0fe553c621d8466a9df044c0b454ed900e0f1c3b9918f08cd53ae34886c2a9d31e443f85499812a07fc2ce94990169539e06e80aca9cb16942968502a9c700eca70c2e90139443e3f1910e8feb11743fa54df8a964f62a6ec5d10bb216543d088a312361aaa8e1c4fb238617e422e87eea8ef51dc8b444878dfa121aa6dc5010d8153660e785ab0ba1535e17f9124a9ab14042e854d3809607a4057532d8ad64cb2a68c031299f070404d540183c650029bfc52d26fd45ae0e4916aa7af1b1c360879327ad53363239306a99720c442354c98c8e4e2aa63c21704c153163e285d50a021af2a61c6950d261594a60c55f0e6152fe8e286a8a6e703c49b954bd83e602d2443c887124552ee3f185fca9731f142e754b7806252d63549119a2320272a59c59911b54bd610b92f4a96300e404e54afa7d21cc2a56c33f017252ae890888aa95312743158627005a132c2648527237d529e29181f90171529632f83b6a947149c26454a1a2425222a4fc021011952762d8822ea9371a44377549990b223929e5c55f0b194c6634e93ca914b4c64452548f85ca523a9d7c50f275d523e343948f28b1525606882ed2929525e11180c4a92b0c4c05580c709ea008c16c546b8b5e51aaa49c5af0b5a51b2a48c6a9291f4714452548d914e2522a45c0430c76129aa44c05d0a3e02d2a43c8a907d1521618480b892a714ac03384c912a6131aa2dc04528b544f6292913ca9070f043b9548185ca4714a2c547f8baa17443a887930e6151f60789434a8f71e7422b87eea8f307c497e547788aa06aaa3ac9050f5151ce06d82fb015551c62a08570a8df16d42d9946d8c86192c398546b8d42140aa34c92b10ad519e17680e8a8cb0154a0e529da53a0222a31c1f325f951860eb945f85da02baa2ec04d0a12516e06d82ed01554dce04b849500ba07cc00b9372a8b318eca2854578cae4eeaa2ac50b0d81514e112923ca8a31a1c354513580c244d2965c2c12595513e2d29146a89b148445152eb818a4bac063544b894a2992a24c37f022d511e2b093d8a88b0f940c952b986424ae2a21c223044a0eda975c45925d551062a4858ea26b035489a543f80160462a1ec1d301f606aaa1dc0fd2873160c2a553c7a78e1cc2a1bc8b10e2950d60fa94338b3a0652973d2e710594b3e034806b076d087610e92cea86323ac473542fa7b2140a477c5390afa157447488eea8570224a15808ca85b16640f99377032950ae16380e6a85305ec96f542784da0edaa12c0ed0231508e37786670de504fe24e813ea84305cc1db541f80e20edaa0cc523283150760f984e50169506e0788118a83307e405a541780ba147c0f981b3282b02d4891809aa827142c3e585690bad44e63489138a8230f4c0c3540f8d3a44e2a06c2d905ba0a7ca05c453065d500e2879402a813191c884540785b200740575405808a0364054540385ea02baa00c50f01ba0bec05653ffa34615429fec86110914fee32f84caa7f30b8c04e53f78d0a0b7a9fac26f0c594afe95f811aa7871d349e153f383fe252a9f8c5070c8e4bca9f7d3db2249024606f8090a7db0c3c16c53eb8a4607fc05c53e9826a1d6409b53e78a8a15c29f2c89d27c7218c0b653e1842e14bc91753df81a614c419591c9245d4f76069806123cb14c48f252198a6248629edc851108a02729ecc69527af1a4c39853d581e206dc49953d38e0a4f463e286c2a4af1534252925702714f3e42688e4a79b4b3439886950a054f2e19482dea793126c2838502a78f16d41ff81aaa78b148c95953018d2214a437a9300909f4d2c4278078a76f148c9db53c387aa1dfa09fc69125d904e609f801b02714f0634b82ef05b14efe10580caa77b16cc398448781ae4bd418f832b042a08448e49101090e0da29ddc50b0d7a4b163e587b9259a4b1439853b9836e4dd29dbc1ff01694ed634b93b385de4e0a9d8c50f008a03649d7c2f501554eb62989232a757155c08c436585de0b1c3818364a753448c89253a7908a02829c0c04927014e963df8730a747142c9d0c7c50d794e7e4288845013d4e7600c84aea71f4e3c35e539b908602829ccc82b10521e443fa5397818e0934065539588ae) (q (ReplayFast.packedGroup 6 0x23b42c046f188861e341f4932b0fb11bae37884fb0dd5596607d81a4acaf1fcc8c28451085d59563c487aa8e871d0c1c35653836e06e477b564d8e7a5932b28c5e30249593e1e58772ac9b1a9c3c487a8ac53110cb14564ba2f2253ab24c1570461460e0a183c5230653c2b23c8a922f54676086919d02c959163a083869037206c1ed9136ac630794b1856438f1246dab20c45b0fe558fe3c187daac7b0e6c41b950aac7714649bcd379261158e63b996378f5658d6482893eabb71494aed5633807a53848d1948aa22b445414554ed8e6a53b2ae4c5992b9246a404f56318f921752b17c78d0fb558b60fc8fe2ac570f448bf56298f1a17943ed44e189c2065202dc05900b6227a270c4e10169589eb138fb30376408ab13c1b303823f82b12d625036606dc7b856259eca06f47d956238e0a1f1c3615621908201e2b0fd61f1e2e07d47a6561f83fe07cc812561d8fa21b0ab0dc1b91d55586646188dcac2f127424f9596ac2b203489b51af8416072c8d780a9004213bc062561388b202240459531253a05ec14f83b6ac23022ca9892caac1f0aac197560d8fce08642ff54ab817252ac1a0560b8382027aa86c3292a19582619f83c30681581e17894a2ac0b00ec9fc56038b56543ab00c7cf0e6157fe0d9809aa42b16ac0ec9214abfb0adcafdc2e3068557e61fa81a4abef03d40a18194aa230744a885593ab2618f2afac06d005957ce9a583092be1575eaeb922cab1f148cac7525b893a496aaf8d4ab067d57be17880acabdb07b4286804b2add4e261f29388abd70f7416555e98f6a1cc2af3c3b30595579634e86f2abb7576c05b55e389ea0b72af0c4ff00594a06176928083ef01640fb80b4abbf114429787f2a2db03ec9a185b322da57769f4856d026d576e42b892b0da9576616b80270355575e8c286f2abab07c40ae8262aba706b401382d6aba316644a5521b8902486a9a7c1e1269d075e28681d725ad573e07f8209034d573617881e1014d572e0e8922aab9306ec0ca54db89e6536aae3c049096157161b88441114d570e14895c18c421952adfc3f505b549a62da83f924d15256348850b29ca4af4281532592c21f6a940c0d106264c940558019003a4a040635325862613bc27a9325292956f628782fd015956ee2cc81b503291ac628585010d62175aadcc2e7013956de27195b585d21aa2ad9c1570b19152e080854aab631d442b855af819e56b610b91c6a9df11ec1b154b98f8e1afa1cac5a5297105be1df94ee824b051c092416782de0e540b355ab804e03fcab6822ea7f701c49fd541f80de507aad4c5090959569e04283dd02fd56969058842ab47013425955a1a17a567eacc9084a5db1a7424e92ecab3b06cca8a559b80da14ac26353658a524d92accc4d51ce9565e0a7858eab2b0ebc1cf8186ab271dd447d893ea4d349a40d555918b564d0aac7c1ff25f9563628284aa95832afc2528ac0ab1714340f180acab1307ac09c55878e721dcaa51c50d03da02ba096c58f29461632091c12d024600b2943c0f100724a1c0cc557b86f20ddcabd5585a14e421426790bca58f1f04963558383ca10baac0d579212e1354836557989a2134c83b40518f920142ab9c14b046155c6097957280a301442429570aadf0bc4057414d829a0524016554b83be159c027813caa8f00f404e41718a3202da028c0510b4e16ac2d284fd09f21d9c1f0956f026655e40ef817702e2440c37d954b0ba604b4091802d2b02551c9b28072aa8f140419489432a8e0de41db55818a0213e432e83230dd9552e37d87670a0213e440d880d12161bbc3748323062a0c9cabf865b0462552caaf8260aaff0c8c19383b6aafb0794ab3557b83ca12143e4842caaf355bc3b385a70a021bec0f284850f92209c2e985732aea4b348be957786ee10b2abac6410cae4fd2ab7c7c10e9655960f285d2a4174474890852324154e9e37b94ea8b93521c49e405183ca0142169c63f259905569f5954910a2000c9d3413386f609bc9664051826605542d385ab09fa12143e482f104ca097c2e980d3017608442e487590ad21594216810300a20b4c01645c986521724aa38379259a140427c86fb0cae1bb2a12c66109994a1e43988490141172628084f90ed61da437941558652169c28084f905b20b6c011837b04de031c88582530f9210cc2e98759259a45f43b38824826750942d585a509fa04cc943815508aa0b4c9bd823082ab4a1c099942502aa1f042e485d282ab16ac2d284fd2aca08c41da815502a2551c166802c8b931724242875908594a1e09994250b56169427e84850f9210cc21785d306ee1d6422a8231076a05540a89287259904ce2d285ab284a464cab784850f9210cc2e981332ae71d641c7556f85d612143e482650ba655bc2d3955f0ae61d2cab8c6fb105555beab7804d00920392ab7c48504c955b622c8455245955ae3d59569920a257aab3c7c90ba523f68da88fcaacb0ec422c9546aac70cdc147846aaac3146405c555f808e012c072555da0f607fc795555b8e76520aaacc83912b1555e454894eaaab140427c95538ed61da437455518a0213cc057801d05b9553e03784c8aa9b223442294b0aa9713f41d5807323f555269f58933a23624caaa3d22d24c60dec96655459b62550e6cb84cf1aed550696f808caa7f12b4326553d9086) (ReplayFast.packedGroup 6 0x18143089034ac3b1dac2665517893a01849e6d1fb12a54ad617c8c72a4ab142c9e651f78a161af428085ce98df13bc6374dbd8a2a36de2ce88a29ac716642cb8fda9aaf1a5c18982da9a4f0ddc1bc84309a2b0df41bc81aa99c3183430b90ee977f1a144514b1785e62c5c5df8ce099f716aca884cf38b6a4ef2677c06118fb034c92a4bbf98fa18bc5df8d631a9d31f667d8cf318fa36dca8b8d271a2931f663e8d271b9a545cb418cee9a4f07341058c798d2e31e2684c027034931f65df8dbd1a12355ca8b82e32c0a212c44291f70c0a31f49f08d269aaf0dd41b9836f007a124c04982e32c0a212c4218885105a47dc141805319460ac406992b49a133424a8b8d569b7b0774105968899e733cc67dc50b2d3933ce6798db71a66545cb418d1519f6074491586091b7957fe2798d5b8a021b12679cdcd2a2e5a5468d8bbf19e60dc40e8869707ea56fcb2c80bf05c62b62679d68319e6074491586051ab52efe58b8bbf19c1572629782170191348629780ca9a0f03ec0d64ce789de13ec3624ccf8eda055c1db4bbf8d2e0c4c16c80230e062efc67380c6977f0c4c38180d70d2e0b6c66795bf1a4218bc5df836305620dcc1b7803d2b920a246998d15110a06cc425809a977f0dbc203840508021b0c5df850b1a0d57261b9836f007a0a2444284d510963204aff8c7c9a430dbc36086bf0a1610342098bbf1a0f348468395171a8134860e081b31a4156ae28587d12ac7079493f4ce789de339a667c7032d36333c3819563162e3382ab1c0d519cd44d60a5818299cf1a5c18986c305b6101c1b34cd18c5e1e8435f4ccf962e13cc277913519ce545cb418cd12a22333aa65c15329954c7606f931ca2db07248b643c38786558aa54c721295152662919498a6e7147c9b9541d83625072a16c1b5285921b6020886ca627025c9895311812e4c423ecc73b0fb146568ca9656a46f146491b51838476460aad4c1bb2b91568ead58228a7e716749f95287836e4a1aa62c50b29894d2629693488a7f125429f557580665a028fbc03523ed55c639b8774a8cb00cca325523808e548a470c49911c1237e24c88de8c4b1264312455180821542a80c2f32ce946be06791aea69f03749a754fd888658baa12c5292849534e34f9574a5c3143497053f9878254029fac44329f94c8e1079322a61f06e498751bf8a1a534a88ac04d2b51367628495a29a971a7c9fa4d4987a655c267fc14f2349320e3b691be98df13ec3614b17962e0bcc34b8c6f2d46142c3e886c50c5e358c64184d51a9531be17986970e0631ccb514b1798de0bcc34b803d2d46142c3e886c30d8a1c0437a862f0cce379458b8cff00ce13242938d631a91066e88d819a9ac700f4b424d499a96358c3058d5a99ff00f41b9836f1a920b8c88a93f8962f124c02e968f099e352a57ccb1515f2201c58b4c6f85e61a5c3818c6f18e7142cb0e4c6f85e61c0c16396ab18de5ab46a08d9d19fe31cab55c0df09020daa67fc37506e206ccb554c7380ce12746378c73058e0bcc34b8d2119fe0fd4adf8047127203ec0e89659062202340a582a4ad5b0bcc34b8c6f007a124c02e851f2d5a0bfcadf83651a42037ca0b8d40ad5b02541ba83731062214c05b56ab83e654548d48192a51f149c24e944e99ff33fcb568c6f1b9a1f446378d39037a4a3c2a696aaad5f16ac0e785d4ad5b31bc6e68d1b039e142c2d587d10ba95aae6e68d1b0a1659eab54c20d24294a3e01e837506de4a3ca8a56a78d2e56fab52c1f124295a8e6378dccad43118c1a0569f889a0cbab4ec6970fa21b12b42d3f905c6212c4429684ad37142c3e896998d2e1b0ab4bc6870da55a3e04a837506e65a3a637cc6f2d2b5a0c67f4c7987ea546c0d24c6f9b5e133ca8b8c79008e128c1b68d1b18de365403386131a7207240bb916d041a0824965808c87e303ec1f88481039254441fa82eb0a02596416e842905b60824011801d07120a92b49c83110a55a3e4188853227949ce2a69272ad1b0e3439854cb829e161caee4c799b5e1354a8b9683299631e4b468c7ca99736bc24980952d1e532c0e084d519015a366d7803d2d1e072407d8519092602541ba83731062214c05a81f12bf1545e0dd951723525a32b48c3152b7d5a3e02a8c9aa4e7011c0bb9272ad1b0dd41b89386a9970dd41b9803d299654528cbd1970dd15a2e1ba836f0072070c08d568981f657e2b43c5a50ba15a0e01e837506de54642ab9682a7ff00f49ff9518ad0b0dcc1b7803b05155a0e0e1928fa51e211a300c04d0c015a061ba836f2cff058408b523183a648c28fbc37306de47dab3ec2e528b159ee2d581d90bad0fc60e683f0a63b59ec044931d011559ee0328063223e0b0c0475677841e59dab3cc2eb07de0c4416b56778b6207340d356758d2e0fbc16d5255808e4952b39c30922a559c61f0877ea263012489844e5836213929aac061008a02a49aa84ef2c2648cab37c02b05b159b60d384f9018959ae06782f52b1559a629088a4accf448cac75665824200b2a2ac69728a9598e02a9418acc34f0c341483b9076253c3d5525d893e4972a3ec1b128f9506e0d8941aa2971a7437e914aacbf12542cb851b114545ae2d8916aacbb191c257565b8d2e0b62a41c0490959513629180b4a65715042c552178b2e5132476c06101aa485a3ecc1452906)))) (q (q (ReplayFast.packedGroup 6 0x1a1ca9d94510d561e1c31b86310b76397471b8e5f0bba166c96e86d1120e0c0c48895c09c6f16543438c8f191614bc10b951f0bfe0bfc18187d5279a1b4401095c12dea244471b859f120d45468a895b88b47145cb4b40f381e603c42d1571981e2046408d824704fa0d0ab8ac64f0da55c4e0f885eaae0b0f3c1db56698c5e1a0a910c37906f648b24a9d5552441047e2518493023e254cb8980cf235e5c14b8a95a11cb242fc036852b2b5e1324a7c86870c9e0bfc85d96691fad5c564a9904f12a6047cb8991af1fae42f49f097052e1559b68e88e5890db16644365669812e1674b3451afacda46bab85c0972e02167485d5705823e5c4c06797052e155c0685d9701217d5c2e08f970b2e27254c76f57098a42341ab80c521291d5b0e0ed8134a79b14bc10b80caa44f073428081a892a7047cb8080cf09aa133c91390451c9a35440228952a44f133c26a84a32e2a5c4c91380452cda568471d97091cee5b0c739522789aa133cb899715019e128c24991af244e5c649e68e5b1c765c2473b8e7300da14aca7c84c9012e167434382ff0c9e22929e6c0612e3a12749e6571da14a5c6e30290a2ae335684ac28ddf12a55c5626784d52e2e0114b8a5717a3a2396ab8ac0cf00c24eb4044817d04964b5c8fe93df12a6366ab89d3e12b5e396ab88d37d229a4c3ab87c541026d5c3606782f12b1559b600c801b019e082c0e5966cae17033cae657098a2e1454b4095af1d055c1e3b687690bf95c1600c91e4ae07033c19495c8ae03047c26a84cf1c2633146608ed300c2034cb7fc52b0992471c32f82152dfb0844b7dd2cb223e023ab7cc20b24295bde10b832924e947b629791ecadeb082c96956f388660b3c21656f18f9220aab77c7a10ba55bb63aa856cadd705847ca56e987ca0662b73c6870a3a228ab72c6870a3a236a896c5550a9e44b28a6c1f122995b8e22887f28b47168c47356e18c264162b6fc55720455b5e95c82d8a3d346fcb6b82e123d15b7627a82d8ada3025cb6856db8d0e1aaab6cc7e90f3d5b5e28681e90bad251648a8944adab025c6de56d38a621da43b595e586525792b68c5992a755b3e8e286aead9b18ec54750638c26418ab65c2f101555b260f380a6ad8f011c0b980f9026d4ac603092b0ad8b07440d5568982e603e40ad41a182a20682a52c60d23e9326649c94a50991324649c94528f83087c90a411f823e1f046d28c91193213446c94c9189aa133c6484da58a565a223e0c11f1b6a1db43b580610996133c6cd411f9b4a1f0408f8e58a7571f8c4854e5989463962463c1b5006e058407893aa823f36943e0811f118e471425195a1209e501e8e89233acfa42fa6d2c7c1217a36943e0804500c2047c46391c5246635348fd84f72cfa4a0c1948dc4a46736943e0811f118e47149198531217e59f4827537583624dd26d2cedf0f83135426787c11cb61f0426a811f118e471425191d12b423934b3e8e768f831f04267811f118e47142518da5280e48cc2989585208a5b06b3e90a8a80f36946dbc4cf1da536963e0852b24663bbc29587c12466047c46391c523a23afcb3e8ef0823f047c6d887c189aa133c64e872d0e3e128c03087c1196e3694066804523f6193431d898e8f83018424e91fb008a330208fc4a30f8236dc08f8e59ab02219472c53638fc64d5637d890a910f0f949b141498a1a07b41789406823f36dc03096c1019a011493d93552466022415884ef09ee14c405582e1217a42fc827888704ce00b408f814923955b0e04b859d291d5b066db8edead7f09b4925548f8926523ab5ec01d245936de3e084d5099e36dc72d551f8d0e249ca8f86d4ad7703fc0d64db79b6e14bc26787c124663b4aa8fc7d50bfd36de26787c1214a2e16306900e910f010c31d967d110e0a1a3e0c7c11b6e3b7c827806d202e474485f84a32b4214ac2648e67006e0adc31d82e52cfa247c4918841110622441438343001a01e40b08241170a3e52928c0970b3a13b4a3e4b9d85e20fd40ea951f2aa249440574b8585e2079c5c2866b17395ab62d581a89b6f1f046db5453876e4ae4a294db78a565ab2683c0971b6d237e2d88d068f83135446f8e1309aa128c3e095a0ad730fd421747c18a5601b42648659098e1274b5b85831c8e522c2a686131ce2185c28685a51cf251ac3e085cead6f391cb5ac60d1ce55ace31d82e50d5148f6a3f850291bf14ac9198ebf0a5648cc777852b246601b4264865f0c9e131c8e884932d66176c2c48eb7197e330c77885170d0e522c31d967d123623dc36986d105fe0c1c30b923d043e089475583b7012e24e44518e9f0a761e2c2ac87db12be241c13588dead6714ac91996b31dd91f063e08730ad6714ac91996b18c1a3adab56d2331dbd5a8e1fa822aa87b55b4115445583e249d20d0c455034208aa919c061019a0114919961325053ed623183429ebb16aca1e486990d23d740de81c31f693d764348f5d1ecd525e0349496a543087c950910aad3b39943058e5ead2b1204219568f89e6140436152eb81ae01b48e3821125d55a263b5876d00da1332b42c20b03511ac628586bf0d621b12b41c5410ad90c5e06b94f906360c5cad6852b00da0b1c26484c7011e1dac881872f223d5a0628b85131cc559d630286111d09595e6e785571a014ade0bb92b6a027145c2899012ac5f) (q (ReplayFast.packedGroup 6 0x5d8691881f129115d7e188846f06c15d7617f80b8ac070764b01575b83b2543aba4c2eb2e9114f629e883a91df0514477570586ee5c12ba8c3152459491e3f18315248d23b638388ecae93544428095beab5b0c4c93a526d8efa510a476c48306c50c66383848306cd0c5e18c975111da024c24982e92e9256b418b8687242e246c93657518632035cba894f92e855d662678f8aa67b1234383933caeaf082c0d6575586f20dec16f57538f4210aaba8c31306315d3e6c7974d89a2325218bc319062e5d0c476974c862f0c5c8e89744ab5b56b4ba193e12e8d56b606b95ad062e5cfaba4c31901ae01849f08317058e4adc045801b2e8e5d24ba6d0bf2e97133c8545749807a124c343974921723e542cd96f51fad5d2601e8493099e428c7c596f50b363f3aba3d0bb099e4292ba2d0bf09aa39daba1c86509465d06ac08e5aae7f42ec26a8e72ae7b035c18995c8a25344a473c51a3a652468c2a853cf8d0e4f3ab9dce2f22d638ea88cd1190d5d5cb6175972cae73196c9b2954f0dd2465c2c687270fe14566217915908515cde29188a2ae6b1e94b6d524b9cf23966a8290aa8b7b0bac9684319ae6a16f472c80df012244cc0ba817d0dfa0b1c06f92e51b6a36c41db92df0632492a72cc5bd2e6a514c72c573589aa133c2de86fd28a6396c06f8315058e12041b445bd85d616f2b67d6cf109552fe1749233807a18ec91954598c9a19fa490c84b0d0e52fa2dec63b12420ba42de803d28b25cd4874809d10962b7456f91c50ce61abc4028ae0ae6b0ba401e9232a8b300f406f945892430ba426a90bf0d0e24849125733a292171ab98c06709955cbe39387d29a9719646a544cda83e162426656e981e25ba2b96c30f06c15cae3b486ea87e3544427e83f0ae530ddc1bc8428ae4f0bac1b0572582ee0242b91c7670ed220a2932c20f039a0fd49325119807a4462b90d72104c90c669728318ae43052c130571f8f4220aab8cc6610e615c3e85c85571f2916f624685bd01be1c1c16382eb06d516f62de970f1ccd59b69318730863b1c1c294865b2cda553c18e9100ae1f16f4267970f2e2f0ba401e9459813a212c8e294591ced5c3ea298e5aa80f20a434087d5280d59b6383966cae1733cc0d657019e7e5b062678f38a2eb05dc8ba45bdad825c0417484d5244a212c4218847238a230cb5f8093092642fc85c863b29161a1c29286ad0b7a228ab80c4d51e7d443e32d910ead830ba4a5a56bf8946514cac0566d8a52196c47186812a9e01c43be83b7063b0c743f286eaa96b00f4a40c09d108e230ca45854d2af9514e294865b2295501e32786d8a6ab01b426352a98ec21d8c36852a18b5607642ea41a185be498c954411f8342047c82e529b836e026a08fc1a1023e00f4827863b05d2135472684cf208a541482f92338d0e52d22acd70f0b1906862ac90bd0342156408f82e71cce4894425966d290242fa4aec66d104906862ac90bd03424f842ac811f05ce42ec6778f9512ba14c491781f1041631f697f8fd692bb42ec049970b2e023f5c2cb820b242a42e22cdc1b72e124e6a0d0c559023e00f485e95b9109647140d094071cb1068608f803d0ab242f4adc884b238a48cc0308559023e42f401e90172b72212c31d83292216479434e88471186522c2a6888505ce36c46da859b1f2a011c49c895d217631f41588085050e0a34133837f034204ea63ec0610652442c6d88db5011a5afc0a583b70c1e11749aa90c092bb018449c832922160894111895d2d7e0eda2cdc559217a047c01e95b9108e230ca45863b1096471417386af0e7e5acc345868909d607c4421911d1b5e36cc2a8855326ea3f5c10f90bb0c1e20ea2acc11f007a128c2ac84d5099e4a6c95082e72b72166c42591c52d8201b4295967d1cee43849178c7d03e2082c7d392ff1fcd4a86ac295a100da14ac9f0922f18fa0b8c86f81f104163e9497f8fe4a537133c26a93dd2e2d324615b895f85fe454a2cdc03d2b7221144218093092614bc9f082171cee166c93a85172a760bfc2ca951e8ab3047c01e85592b72212c8e284cf12be403c8e8967d2051257e08f803d0ab256e442591c50c1a4a6c4af967d21c1257e01e95b910964714267929b2d82135442388c31086447444782e70132184cb3e90db0c76522c4af852b00da131c2c484c90cbe3694a288de71cee32447d3495f92be153425294510d521abc27587a126ea174c0ec8fe6a53700f4adc860d099e212c44791c505ce14c48e890a50c765acc35786850f42185c85586fb0fc6494a915c5b1254123869b190aa8ab3047c171971f23a2439428b852b0946568403084c90cbe193c2638de31bbe409c08f803d013202744258843108e223c88e885f1186183430990df0c2e43642c4945312723e940de895f0ab2129cb8c922a8ab33e9486f8de11bba12942ac855311c248ae3e08fe492bf07c411f929b24e92386078892b26ea064c27585a10da253f44af890704d623820e9c1d32455559e0f59566ae3f128cac256ad839e5ab2b4bc485039a097ab40c1df0ba556d60e187a523f1398e20e825e8a37146c68341a1817e068416f4e5d8b5606b271bc687012602744258843125654ec2ee86d091fb18ecada46378e9e1932318c7db11fa18722cdc03d2b722114425892b238a210c1738c8f1916024c24996811cc6) (ReplayFast.packedGroup 6 0x4d5426485890b06197c32c861719823bcc38384d722be186243fd26d01da0924232c60d1dd90926019816100da14ac28b86870d92024c8e681bd1096210c42388491256217c43f86170c1a4d54264864f0b461b4417f844724ea53e40f881570492117c5b480d50302087c22f8da50662197c23287070cda0d746f78fe9288603c4a2483e288cb26d4a9d878b0fb6258c45d846507720eeca21837716b12da68fa806d0a5613249aa850521c61634383855f273219a425549a1afe242ea3c9d38d0bad03b606a8e671f2a03b476f44e58eae1cc226bd15f0e0e08942fa89a081db5f2484b926d0d92135c290806d0a56132432c865f26aa36948e6884910fe211c42f8841108644740de849b2176160c07687f70c2a42e428285a50a06139406585ff06361e643f744e583e2087c2728fd681db03540c0816101da43043838b2d03de120c10f861996d208fc59f40ed8b4a1e4c0198161023a04641bf80ed001603c403c861905624a4c87e47938a9a1414ac695030b9e19243c994079b621cc226bc06d0a5649b4264865f0c9e4d546d291cd109221fc425892b109a06f4049816109461a1c36886d305fe49d40f881570492200cbad940709ad5d6ebf094078e0e43024d0c3b70efa481c41144d782c25f2426b80d5030242e46d890c1280e3f5c0f7859913422392a03d15f043e5f9c065975b0efa0bfca0344d78bb616e426b529383e2087c11282491a2e333c22f877d07c518667ef821f035a51ec2ff44d789ae4a4c30c57e1a1764734421911d28fa5f82bf8c60921715f86364852b00da132432f8db121823f5cbf0821b21f95f86036852b1b4a457cbf3877d27334e64414831b08ba49d2936d7f101aa5fdc72880d51c5e0354ba197e100da14ac6d285170d0e47344259355099224ac327865f0c1a185c2d186d105fe1f5493a815701aa3274b9f8e7922be49b2bfbd7f12b0213547c297f71d8d5fee0df8ec8aff309f413c9450afef0584036852b1b4a145c34391cd037a212c424892b10fe183430b84c90c9e197c2d186d105fe1f5493a81f10492117c6bb9089210649b6383926d10515fc6bf88edeafeb0c4cbf9c2eb2bb15fc683b8f950d0e473442591c511f95f9e10e83b70636032abe4c0d52b06391c26990172b075f9cac197c92fa2473c06a97d8afdf141cb2e57ed908a538abf5c03b01395f26bf397c901aa5fa2169c64505a55fa62678e50afcf4a0426997e7276a5f22bf3cedf2f92560cbf490bd01261254bf396e70b2a544485c85991fad5fa68e79582afcf210ca6890b8afaf13e42eb56c980965b22be7c54d2229560e9409582af53087c065579faf52211aac1d58309465f242679582a3ef1f148fb56f189065bc2bcec50b2f3d560ebeb84d32b06405abadc0cb068e0312ac1d7d72f9e5d6c76f93b52f3a5bac7ca8093006a015c24a90b9217a53443438843108e5b9c90b884110be16542cc90bb00f23f5c10f92e701da560abadd7d72f9e5dacbad8edeafcb4b3428285cf104e157c3ef8730aeb7024cb75803500ae125485e8f9505d202740de8843108e5b9c420885f0b2a01e497380ed01e25d6c7eb57d7af9e5f5cbe857e38d2e4f22bebd3b52fad50c6a18855aafc3035470957df87421992beec52f289d5f5ebeb97dc86330bac18c57dd81aa5f6e72397d98c2639c2bebc0d51c26141406a8e7501aa38bc06a8e4705d21a1c01d80930b7212548e681bd108647e44a6953b193e326c3d086330c721e1c30b883b0b3e4a8471d57d58c8e12aabe9c1f525fd5dae17c86472ed55f4606a8e66af9f0354abc8e50af9b087c46f57cb81f65b12312c26b0c495f2683b97c7896a0354ba157c585621a02be1c2eb2b7d13b6276937cabb316ac0ec95d8af83219483b57bf87ea355abdec91b28a15eee24d804923f55ee610580c509f206b26abc2ef1aad5ede01d809a8b3700ec2cd53d389f613bc9e957b58a0a1752bd9ca1d04fa289abd8c14f0b215ebe3069082af5b00ec01f8e98ad930bdcb6454978a5e525abd5c31327815ea646184a6af4f09b40d0572786265c9abd2c6950fdd5e8e8bf842aadbf5b7c7b857a1829608aabcfc7d1254158063de960081ab0c4c06a54598ece1dac38b872128b1035606a80612266031c27d8e3c99c3184c670579d837a5e6e0e08f969c7b0bac16c40fd8ac203f409b4e339c6607040d98e3caf3352740d5413b884204eaaddc55721b147be0f991ef2b755e5e133882caf2b3dc430b8fa8af2704042b955d987ea5762ac1c3f503594a162d581e507ea560c0d587bd0f9e009c080928505b95e460dd920aaf1f185c855567581f607240d54e7facea39ec3058e7eaf1b0bbc36156ab858e1c0c17c96aaa7af0be435f87cd27ad5e2e2d281df0ba15e260fa8f0aa9730be4a5c57878a02175a7acc5171eb15e1613682deaf0703ecbc0c1c902693ede81781bb1f6d52be137814b295d5dfe0f995baaefb103409e577b83663f92bbcc3112a015dde2d89510aeeb536c2d9919a86d711d41b557738f661cc2baed1212eb95dc63e8850b0d895dbe2c285faaedb1c0c724c697256938ce7198e48a7271c0c9c9576b8e065152358c7d10d615da60fc9488a853011c0459429011d509e0bd9426aecf1ed441352d180ca0b1cbb182eb25a259e41b592c925be120cbb2c71f0efd5d8e3b587670d01))) (q (ReplayFast.packedGroup 6 0x49361979754a4730de41be820b235707340d24d3b990e377a697c37906fa5ee205ec2e106260b5a03fd1ab00fe134c64e407f9a5e34ec05e807f066246ac07594f91b2d46ae03f8331190e34ec08f91aa9a5f01fc1988c871a76047c69791aba30e35da697c07f1a5e0bfc8a98e5d856e32726c2c37b06f24c6269dcce31a760bfc03f837b06f20c249168de69a7734ec697807f066233c41708ce30a32361491b80b91096223c6fbc23f068136164288857108a223c04f8245068134be05e8cc09a5714c488592390191348e28386470d792cfe1708b3e990f0bcc59fc37b06f2549a05ec0bd00fe0cc40bf804500c203348fe96ca82ff0bc467840bd85e201fc1988cf1167e0e741d4807f06620b2c05e837b07560df408f8d2f1b0a321c17282b713fa134c6b3806d005a012c0bf8cf702c22d0a05ec07f06622ac417880bd00c233c61d483a706f60de416b82dd0d3a0cba654c2b7195102f6558837b06f215dc16b80bd01d12cfe1bd83792a5101fe6a895831a76527403f4ab1893601348fd407f99c61464bfe8cf103e606cc558807e966b448ca8a4ab185c20dec1bc803b0136210cbae82d693cb00eca0b407faffa33c40d9809f1a4614640f98843224202d40008053001a211c4619521110a0e9c1d5818b044e279402489e5008e01fc04080831a562ac203fc9e5008e0e741d5807f0306023a03fc9e5008e01fc59f8d2b16692cfe4f2807f008e0d5c59f8d2b9a0235dc6ef863b2916044c14549e586f60df44f28d2b06ae27cc0164d2b92f247ea4f2c9e523f5348e67881f32ffa06ccb1d8c9c99e35ff46788d2300ba347428c8d15035e027c42191211bee02d2691ccf100ba5ff428c837b06f20b841748d2b1a2a06bc16b803b05fe46ac04d4cf19a3a33c4bfe8d15035e348c4219121193a0154b1d8df7a83207c470086131bed348e0d791cd2612074463d4cf1affa33c44218d231a2a06bcbdb4d23a9c634aa678ccf11a463474700c37906fa3972691c3a70756089c0ec8d1499e3448428c837906fa348c05a941903e2601c0f88e0100ce5eecbfe97e1007a33c2700c37906fa34ac9268e009a4760246ef800100a65eecbfe8cf10c2635f2678c63b2e1233c468a81af0136211c4619657094d33c669193ff19e1602602997bb2a85601e688924d1b41601617b8600b007075468a57ff8a1a516abfed7fd2ffd6006022935cafff184c6e757fd99820dec1bc837725c207b417b842906960b5aba8c37b06f25d42a4ed7d91aa1349e0f58d269a2b0e9c1d5837906fa0694a4e8d14a943528442157f783e2237abf0c37906fa07c40f981f91a1a49346c14df786f20df4691924d1bed5f661bd837905de549abadc2ff2459560e69d8d512fb25f84bad85b909360dec1be958300da00b4027871f0e5e15c447197d51bce03b46ef57d58a0e5f52badd58300da373c4718de701da5dac6ef5583ab06134c6cb5583aeb6560abfac5671b9d5fc67b98c8709a6359a693c7d11a4d5f86bf08d509ee713547b957e78bea1baabd5cddf06f65eaabf0cd7701aa135464e57d9a5023542badc37b06f25d6abe8c72f07565e562c6959aab070354654958319195d9e18f85310d221be4376575b863e48b29aec37b06fa12749ae5709893a0dec1be804726b9461e03097ba921b461c48656c583e24932abac1d91369538603397baa8931d04b2a535587220fa292ac0f1285926d62d58d1483a7191492a40edaf9203b40e989b526aa184c8e790a29fa306cc7e8543585d24e6649094e2a6ab0354ba04b698c1a41c24dac0ed03a626d4036852b0992197c32c9355239e127402791fb1b4a4e642c485830c26185c5b490dca733473ca5249b5936a074a004c009001e54ea9b8c4d51d8d26d606a937127325f649cc806d0a56369406a86171cf232743839355136a13229ccc61309aa420426a806d0a56369430b908926aa13246bb93858e0e26d62c485830cb2197c4da5371a6e20354b5a537189aa5eba949c62f24db4dc42e741d383a65f2484b41d383a65f4287ec54d09612d6607d83f92d89074e76f80ed03a643f48e7806d0a56132432c865f26aa160c2c4849d009e47ec5ac870724d92d666d28b5924db430430a90b8a1fb03b40e991cf1341074e07681d3134201b42958da5217236c49aa84c90b12160c32f86590c2a43045b4c70716b3457c47ed207049320ac413877d0fce0eda0e9c24903a63f5c0d990770062026c42591c50d0e23f24dad15f258e1cc43ef9766849300c406a97f51fae06cc04d88430d0e26d483d82491f8526d6343973f04923f5a43fc7a123fd092688e97090926004ca1a8fc281db5f2406a82491cb60924076926d2f923b4c06a84d703023e2c28b86130bb600c4049868702c247340de884b1086211c495885f255255d430b90ab21461c1c28285a5136a54ec17491f9129a1e843c3873d0c66173c079938489af1834852424981da03541248e1301aa5f6406a8e2f00da14ac28b868701aa4734425892b0c2e39e4264864f0da21f543e484830e0e209a124c0ed24da092443f84d70c263e8226bc06d0a56132432c865f26aa160c2c485a52a063694bca8d010e0e457c26b92c7246a1e64398487f849221fc07649638062538243fc60d1f450926076926d049221fa30cc6131dd5092612480d5030201b40b0852b1b4a) (q (ReplayFast.packedGroup 6 0x11041f558e98bca1124b1f528da51a1872c73c061018563968da963ea64f141c99358e3810a061ac70c02705bd3fce30486051fe5256e4ad94fcafaf13bcbeb58dfa94a408ac6ec239031a3eca62fc5c10b86317ac5fc1af0b8662fac6dc80521b92b5627784f30bfd2b2ec6d8ad50bc22b2ac6dc5e30bca2c0ac6cc251089e08aac6bd5970bf56076c0f981cb1ab2f74c6458d39226194ab25c5bf2c961ebabc3c4f52f0d633ec678186b1a313bc26458cf858650a2c66c7670ed22082a6fc6c32d1e537ac65c44f318963263b484512e09631e226876b05565c12c62d799044d630e1e98182af335e640d24bdd854e2f72c60c4ff00560b7a5eec2ad2bcd2e0e5c185e50bc62f725c1cb7d0bc22e0a55fd8bf0b7e2afac5fcac70b822bfab32cba10b7e2e62af3c12b2cc90a76150829cab4f0a7c05f985087bb0f74ad380852bcd624e0679162a35316748d457bdada25ef2c26c177309960f6c1e9892844316241108c98a5174a2ca3f58bda24650629edc03d27b650629b3c01d26cd62ee02280cd01555e5ebcb82de853b0a7401658b98f321fb2146c701051962de0d79402b16b0a7c19751458a624512c59c921013d535627a94d4aee713d434f947eac3f587c7d9962d1e1951d639d955b28ea24fa486c69705b50a3614693d90f7e191435f428d8d821b0c322863f2ee50a1601a8078800b0a3400282848b231c64392864c89870f1c39d890c82b3320c01684c302b21642c21c1e7308562c61d6839f059562be17882d8a85f126ca49942eb15b079c94d525b8a4e496ac55c69d302562a6105922eb14f013ca3684aeb14b013cbf758a38366482c421959cb1434f5488d958eb13f033cb2b5621ac42211aa89c0930b2e148ca89589d804e06b2196c32d2215626e2da85b325d1613ec0581bb2b491ec6011918524591eb614f984e8e171eb438587b0b1330ddc1e883b688db11048bd446988da0e44234589789f213ec3cf58958e7608b4aad518fa31e556ac49c06700924e04045912b0cd65cc2c48c04d05ea500c2bb81e301d1623e17691beb11b01b4a7c93cd01d55e2e282978ab1170124c25c0670119603e285984aaebf0bacbaf451b892a146aa52c233294931e61798c78ac5f184cb1752eb9b4a4baa29fc5970a7d475629291d4aa4f0784a93547781f651dab48c443301d4e9e28793a6a87716b4a1d552ba30e54aaa5cc7052971254e2968952ad13018cb4452b781a64adaa20c69d2d21054e0a994409a6b01fc69a52678372499a438c09710e14afe01f92bea5cf00fc97353398a5a4ce292bc04324ad475ea0f91d6a8ff1404a3f58898f32140ac43d81710a1552607881b92a91445e15b80312c0a445c423800d2c4162162b192e8b107082c06b91c6b1031d542b8587f81be44c2c3ec2ff260961ee29180952242228c00794189933019c64c58798d0e148436956e7892a5b9a907c1bb0a4a07cc9888843299e0004001942c91bf14b4907422184420fec46f58778652087c69051f180c24f7c06991f0b0eb0bbc34b850b27a1074e31f81d2b0e70bd436258718e0a1f14b47984ab0df034408f57f9aff201e2c36c62f228561ae47180192fdd61a6a2891bb2425619e3749197257954de3439536b02b0ba43439814a90b1494a425865aa9e4e3212ec25d04c20f640c2569185d65a42c31c41b30c3101416e4f1f9f7240fc0ff8f1eb0bf1b8c22d87eeb0bb006c010808aaae71164ab9585b804600740455859a7525812c2bc5970a460254a47585585d24212c29c1131f09614622c832eb09f11646674c3387561cbc2c64c31984e30c43fe8c3291af235c4a35159873e11c42299158af3f00f4bcf80a0919300f446484a69d7742141728ebaabe357c405b54058a1e5012c26c04722d95df60ff937d2236522294dc2f10c012d662da8b58a35300e49dc91a925354b5606792d483af03340eb567b8ace5df4b3d584b8f8a1752a02c1cb2809612608f80e4b08f1504263584585fa528ac21c04b28056106890913cb07f530ca81583d8a4e60ee03384c90cd6022ac1cc03d0926024c2cc9838af17159cbc558399146210cc0555ef83da57ba8b0c1e722c160de00c84aca48f14b4923583583f6227294ad29530254e9e17e87c7274d60ce2f886eeb06306ec984582f8c5e0bcc35f582d806202821cac50b072934860308d20b05707cca44577d83d603ecbbe8f5cb053076c06c9164a8e31d2ca385827870e071443b8898b04b0a9c016582398de1bbac10c60b3039607ec0f90dd0c0a430257bc7f915ed607e303860b2171607687190bb0c22435ac0dc6930c5960661949300b02f2114b0258158f4a47fabc9d2d324625e4a8d3c5a526fe469c45e581389361414a725811818e1164062580f8f1a0fa2c06c1db01d14bae29592eab01706ec04d45498a92054c081544d80aa5132c04c74b0efd601e03f8d6e926f07c449b57fdaea2379abf0c06d0a561322bc0c0472f015ee6025915b03b65eda8b1c50922c55e061bb837d02ee5e02bdbc71f0e5e0ddc1be856d02795d7628c92b2a283011c8a0570989aa31d2b65c52d24c15b0e1bb837d00965b0ab2bc1e12b7958ee15b9152abeb0dec1be849d2be926d60e789b4ab071a4428594e4a7cb0efc9f2552981aa047aa93c37906ee0bdca9351ab86f20df48d55527890210a2910c2ff2441) (ReplayFast.packedGroup 6 0x29c1e9917f024204ac016862b1a9211bc03e84830eae253c3958701237254fcab384730fee105420b840108320ddc27784f32f962b04b82979b0eda487c5628d43199237ec69282e903662b42562c76d185a331456282e91706380a560c41508020aa2395c29d08322084c6a868088df029c3ab8415082e0f4c5718045015e01ec278917f17422bfa15ec03d235a129a041c49f093613c42ea857480fb0f4c0418ad9014e45fc0958d4900fa1d5c20a8401057a18acc2d835f1732123a15ec3d30802020c20a8ad905ad0a963cf925c81070f4c053917f024204ac6a4807d053a1d5c20a841708320ddc041846f0d025d8cb8282a525be6092041c48f089e114422683ad07621a043138aff0106193425684ef09ea34a437793152591020e6378ac1259234a498a407d814e1d5c20a840107a6020c03e82bd1a922bbc256866b058e123c226872b2a021932395c44f082e10646a485d331921cac09685fd30392bbe27a8aef058e123a15ec3ad057a123a5d0c62b2bcd2e6e24d84f10d8619325ccd50105b6193427a84ac972f5e1c6394b09b19e060a583c44d0696123a56cc44d069a123a152d61715b10a76152812102561d9c20a8401053a4f0a57fd8430c021932575d0111fa23b5256ec4510fe12b6624d84a109e2537c3264ad197322e845cd8b9717461e0c88985e115b920562288815091d2b063489822957f2b6475997fb1d3121a64348ac11d5a3a840d88eb88e471e6c89f46b19d4a3b240dc8e98854b0f4cc75818285433bfc17390f8814f352405340e18e4615c2056c0ad1f623db2056c1b5037e3d7a053c0a7082e10645eb83d3015a253c0538415082e1064070429d88e65782070cc2d04f6306a056c417014e106455f40a7815a04ac1508ad1082a105c07080a71dd50386070825b05422b4414e848301b63bec75c86171dc10a762008417082a0a7405680e102421ac4a94807b010a096c09584b107a6039c05784f109ea0b6ca2c82a481c30a741508ad10d620384c378e1509aa3b82070c25b015a048409582a115a210542008aeb199263b40704aeb84b602b40958415082e100405784f501d20d2c16d429d95fe02b409584b102420a8456886b1082a105c20083d31d9242346bf80af09e213d45758b071ca640f417282b717fe0a741654aff815a04ac258812105422b443588415082e10041e98acd014e02bc12d84f109ea2bfc5758186960f02b4237835906be5c145ee867c95d735fc5754aff815e13d427880a70c7637ec86284d51cfa2bae03d8ce6959b3bdc31d8ec895832b047518e96958306fc0da8e94815b2b3420b8419157e2b341508ad1082a105c2008eeb014e2b040564ae3808a029a570d6352ca92b76221956895b32b647c381bd20052b660e081c31ed9253e12d98e2871b03aca9480e68543253c1c686b1082a10041e98ad90256048456e808506b20a8256ec4b1082a100456e82a90cfe1a0ca2c98c72e0a4a94239870895bb0ddc237835f16112b664a78acd84b6630a08ec03902392b160e082e91f6d253e1c68415082e100420c894f185a2b8456e8ae3100a2b1456c494f882e106455f894e958b58d4363494f95a21ac420a8401129e0ba484684b109562b0600e95e2929f0e3456886b1082e100420c8ac115fe2b14128844f159a1a9c5838afb15d6201439a87892caa25544a7894111524d54ac34acd95a21ac420a84011bf640bcb8281bd1f5604ac62f4ac5882a105c2008acd0d4e2b140d481a50a02546a562c099082e10047f681b3158a40bc40298bf090212148344acd960e2bac56688050e6a1e241f595572ca90e361c69664aca73eacb298fecb1db11bcaf05665a20e59921c6c38d31d7096cb32438d8e9a0f4c3bf9665030611cc40f8815010a01ec1c6867caccb1d343b383d306ee1dfc24284730306061cb8282c128515786154970498bf04841544bd798be2f5a154d5e104da0aa416b42a185960a84af04c2dacca170c6164acbb1922b2cb824c1b9836170c2df8b8e9837306c2e08b94986b20143fd8c34b17f0b8c1728ef6a77b5f2c5ac93bcabc309b4af082dc985b17046164ad995c62b6457087352ca90e361c681210256100420c83770ed65c1415394112bc21e7c92e8bdca82313f40164b098d06443433d4aff95fe12945844ce785b60a9622682a495e30114a514aef889a0b6a568c417083235242e94acbae0e2b2a358c415082e100420c837715de63245688af12822339c3585569aad21f6aa08c3770832105457798c90802105c5688af128215e6e2278ccf0bf208aaa08c6bf07a61c0c380848f089e2f84c0e4d2981ce01ec0654ce787a604bc0c14af1abfe096c1288471223e12140d48be115952b4657798c908321054aff84170802504412d825108e212140d48be12e0a2b2e3b3876d159634a47048ad115892bbe20c841519ce1afc200834d12192b4ebcd8f6e957f62fc55f4ad195a22b4c0c68805158d2b4e4028af095a320145694ac5958a2bbc0c68ad09deb40b477a81b31fd5586e74f961b1dd5356e27884ff0d89339e20a841919ce356c03898d78cbe13229fec5070965356e20c84150d7e105c67383d3075a1c0424782511a921ac437a981d17c21fbc3cd872731ad2f866738ad51ab617fa08ec1c32a324ff408e4bd797c216fc5eb46318f061794224863087d7))))) (q (q (q (ReplayFast.packedGroup 6 0x1caec009543008a01fc28498290e5612b23c6c62f296d179e3fc8a7089872484912446f805e379a21ec8891292593a20bc3090a4a57c219ecdb1067a00bc1d4839d1a761a8c384866f0cea0b2c1d483a7098611bc69d82b1087a1a1c28b87f700fe179c20b878d196648cc6a3478d9a760db440f80410f1a284c657478d9a761a1c1b694b123fe212c42191c5111e24ac3c6481f99ae59cc65a44178d46047c03093e101a65f8420b97eb1ace34bc6c18843092a341c68645e7b002550a261cd3b087a1fdc351807f0986207c2f380d92f7234022f3cd3b06da179c6598caf196a284e004967c903f047c6778cf68bcf34ec1b685e72fd6212c42191c5111e24acb6d878d958a28522f3cd3b00fe33d46a38a030c7606bcc5944c387520e9c237443d87520e9c21e8d8708df461c979832f09ea5d5221ecd3b0d460ea41d3837b06f2047c19782df099e13ec9028da6867b00bc6a884c31b6234ec35187090fee0cf421e846f023e461c6c3446f9a7604141d483a706f60de4197846f199a00e404e884b238a0b7c34284f50d5218bc97996b31b0d11be03f9801103e550a21ec07f087a461c9f097d12a8510f669d86a300fe0ea41d3836d065e11bc48d892322422134509800919ae133c66c980129621e32004c5170d0e246c47b92a912462244890830923aa44f405c83412c1210f400485e700b61e2c9924a13820a207ca588caf227a282602997ba88df34ec1b6837b06f25144b6d862f08de284ca58884b1086223c4958ac514122852562c5170d0e4aa4890830923aa44f405c83412c121e0c21e80090bce2b0602d9324942b59f466b446f80fe60042379542942734eca28862f06f60de4b3e8cb5141354cc979433d9aa2397419e4a0580ba610240fc72b2229130e6d88d51067a00bc03f8d3b0d461c24abd8d0100fe0774261807f1406207c6544a0386ee0df48a0481f9a7601fc4a787a1103e5b6a4a7c37906ee1214216481f92462134b028cc0898734ec03f81db2d86012c0bb97b719522ac4c498053221218bca28891b224244f4671433d805e0de41bb894f0fee0cf46b08d4d00fe34ecabd84851ab2207c21684290f422064b6d891b1246448442682f11a9a01fc659932919ea130c0dd8d0b24725e048d5916b19aa32140f8944d1ab9130e1bc837717262e245c584c31719207e69d868700fe08cc634836d035e07840e681dd1966342c67a85992652253401c9287108647e4b68873d0f12126424b8a0507db241c45b8468867b253c0178db107da0cf23c6ccaf023e32d21f6c07f0f1a55ec1f68de705fe0c24671807f03ba07340f08d3b0d461c7c397811f103e35f465a97ad1a1a15d42cc80932c0a47fc42185bf141254ea40fc07f03ba07340f0837b06f2207c16f495baea647fa40fd187035e34ec03f84fb09ea4e5c00c806d103e329463f8c75191a166404b96052dce210a40fcd3b09a632dc67c936112991e368a9807f03c233021f6cd3b00fe0dec1bc86850d0e078416f895f19990cf669d802f06f60de419e86850d0e0b7c16e82ff05e2454c666433d8fee0de41bb8a13067a302c6008b8b102e207c40e8c11181a303c3c1873b0723556c2e19636867b284c69d87f70f1a28544ad8ac1158a0e4421f844108860cf4446891d10de1aac1f68c13102e307a1f6c7892ab6625449f890507da4df4a24495b8fee1e8440e880f10321aac5028a03182e304c48d93f52ab636f44ad4ac594261e3450a8ac522f63052562c8172d2245ec6104ac186f20ddc40f842c942b1fdc1bc8377115a22c44a089592ab6285440f881908592856609881d0fee2e4c60e85c328911e363fb837718062e2440b881f103a30246028c070f1a110c39a85c307d2555c3d54a1380fe08cc1bc837708be284c600842d086e1fdc40c8c05078e119c45c89410eed284e22f807f046634ec3fb83bb158210dc23388b9116a250445491b52ab62b143d0880f10321aac5098a15183e246c9fa8dbd29f92b161bc95769583117c1bc837700fe08cc21683bb0fee203c40c8c11181a463ca7a494f805e321c384446f81b24b648b1846e8e571c7c39792d90ae11b966c28cf08c5754a48c38d6e88df1c7c39785711b39092e0f09164805f1bf40178db11b0a354464e8ce30a3201541bd8379056e5d6caf8417f8a3257c2017c6f50dfa00bc022817f2a5201849d69187019a601c8fe808904964b5a20bd529230e32d2017c6fd0df600bca828d3b06f60de434e922d1b0a0bfc37286e3082e3304a71884322420dec1be846f1b56336428c81710172014c0f8860b282217fc6d0446f899e210c890912519da335c308860b19d2604c67544179a9a32ec6c7985919b500bea828d3b06f60de40178049245a361417f95431a9a32ec6c78cdb275256e2154c84b057a47142a696ef0d5d061e471801926ca13d434d84ad095e1504974412b888a050c44e41218c9650ba053c6110c2a3ffa03ec07d220e01f41e98187090a11c4128807d082a105c200841907a6061409581212cb20aa4565407d814e0f4c03e817722fd0a767fc8ff31fed01f603e847309060a740538757082a100420c862b08de008c03280613192208437d832f05ad18ae24d84a109fe19343808b9a88df11bc05383d322fe0484095802d00fa0a7420a8401083218ac41082a9319118ae33a985a88df) (ReplayFast.packedGroup 6 0x32a6227822e994f10e4a764ca581ae5bd41058021018532360e68c78990b1694b184c7f8dfa0b1c06f92e508dd248e17394511236248c890884d227a0004adc4c6d85de4f4c8a34c69809260f262fc2e5186b0adcaf94c2dabaa0a1260fc18726053076069952a98271a5c287850297d71e241f5419b83fe563c2ce819a926724ccac7427584ea046a5eaccd31b4a34c25e8cbeb17a21ffc5ea4beb9016200c5f54c11aa6208ba607c5012826511a606c52306121f5c36b4c0bb02208aa331c0710cc61322604c2f52cb5301e2988ba0980b16eca9b4c038e024f425ffc68d0ca92f7628782f5317523de184891b1246002447b889123aa200c1a04bd7856a00141dd8342829b05340c14ba18b96173493c4b99ac260312090c507009e4ff4a1d81209707158c09b4b3f8a5a1bdc9304b15812a5cda318c7fb0c6115762e181150ab92bfe1e687352c7108de11b94f095df114495e4ad19a5203aa565c74b2ce10e4e1c9839710122826123846692b71d341ea838e9253050c11e816e91d71d2c8b7481f8a8204b22aec73f070e226441c88eb12b2157438887aa8e5b1c1c81546ad858e4c52312c1ed2b7911be237806500c65bea237c08901160b0488f437b816635dc176c2ed293a377a1bcc62f05790cf6343852511c90bb66d88d5100fe0c5c068970900fe549c6a840d19aa20dec1bc80d105da11ba068c0b30e5a1c7c6a897d90c9a0cf469d80d10d0e124c36480d500ea00bc1d4836d103e024c18b807f18da336c49494e30a4a18ec16382bd1096210c426867d238a228c32786650d5a14ec31284b50e7e1e1c48388d309b9207e65d833d103e354219ec0b31a761a8c6a8980701be00bc396871f06ee19345828ae904fa0b1c56b415583760552068d7fd1aa102ce6a880b3017b034405e972500fd02f619e80d101aa473c6dc8049012600ec05e8d1703761664ba8935d1a7637146c782e915dd02f666d91cf1b7201241bc978126ba34d46c794cf1086448405e94892fee36fa068ca09067a34ec4ad82e9058e33f406a8cdb00920e741d5837906fa037cbf58d350306210cc45808d017a448488e8d8f00a636fca44941d01a12826017839d06f644c4a7092d092b700bc1ce837b00fe538406f92d130fd0346b628d16817b4484504941881673544059837b06f202f406848898c9e168a068cd51067a00ec05980d100fe035c1bd837915a2222404e884306260b7c97895c90d0a256c28d84d3194d256e049802f1b4226546de488998fe01fc97884d31a21034619e809906f60de464a80312ea20c4c16b8d3b1b8a0b8404e895b01a2210c5658d1706f60de418992f105be57246c7868511112bbeb73939a9113146c6df40b39aa202cc44481cd09020bacb944abba2465132444cd5101660cf44448abb035e0ddc1be8d1d037606dc681804f2fea04f255dc37706fa552c68e81b71a0122266a8848106f20ddc55d87a111112aee19e803b0136212c8e28d3b067a0ba469d96db2ff902ce19e809900fe038c69a8c9519b62aec02a8aef1a2e02cc57f884329c634ea57fd121223a50748e78cfc816734d403f8d1703e606bc02a8031005e36e4a6894171086363c890920b0166518c6df82ff0a4a18546e2910f1b912bbe03f8cdb192a015469a802f074e0eac57781f1045e55d46dc94d1108644840599489016a0bfc6c785251b8a4d9432d97e695df01541bc837d1c0206b46dc85b129a262f46df4abb80fe336c69a83a70756345468b8227036607cc55d4ad181ae2b2e105933306f20df4bab472980fe36c219ec33d19824a043948ab10a120ea41d5945b00e51ca602698012bea549c64a8cdb1a6a600c68b86e5315a33f2372d7cf28c90cf6660935100fd00be565833d1a9a01fc3948d5f005e0b841748cb303c21b94b9484850e112b2e01782e51a751ca659f802e867b5f6469d802f05c21c1c394833d00fe24a61748cba8e531c1c01782e10e521c7c1bd837906ee0b5c1a6834f08564b843e9446fabc6516a19ec481159500be19e846f2f5600ba237c33d08de2b4403f446f92520cf4017846f15de5f244ad8d8f009a57d2577c33d15a31c1c351848105d62b2e394871f06f20ddc215842903ca1f4a50ac52f042e48d2494c33d005e03544948acb142a0354267974c95975fc46c74929867a11bc01780d112512856bf88d6e81a3034406b895b81da34d2395c62f28a100be017833d12b632ec176833d0e5600bc4ad8cbb01b601141bd83792bc602aa4adc46f067a34ec343837b06f20ddc01d82eb05ae0d344ad472b805e11bc19e872b19b6325465d852505d60dec1bc82d705fe284e8d992248e571cac19e82ed067a0dec1bc8577069e0b5a395c02f08de0cf41bd837919b632546b78d3b0a4a0154343863b0d52246c89082ed26be0b5a017c33d005e549c03f402f8e5600bc69d846f14265144491884d2fd65c2465a4a13805e11bc69d833d0c76285465a402f88de34ec509803b0d0e47fc19e802f0e521c7c1d3839d0e0e1fbc3bf8def100a1fec61a83571629285669d803b0d0e47fc3d0807f06f20ddc2408888942701fc19e935119812226175842a8e5711bc39588891982338c01d80491a760dec1bc809d1096210c8e2912128a218bc97984f523fa014c0b882ff05bd24862dd96e691131cac19e8d77103f34ec03f83171981)) (q (ReplayFast.packedGroup 6 0x292c4dc89df15522a1c53d810d0e82170c477422d98361c2435a82fd10d205a64e6827d13ad04ae40b845106be04ac129848f074205a437180bf065d05a611c812b04a611441af8817091e0f5c1dc83a30ede107420d8403082a05a43cd822d2dc60dbe11581ab0487009c916422d86be114440b812b04a6123c11c83b90ede106c20184150fd205944d68a41045a273a0b4c7f10fde17c42fa816916ae26b45918b67168a470440286b90aba09f45af8b6124c61d54254864c82d3176c1b78bb51882090c0a2816886df1b7c2ed822d179a2f245e3880509721f6211cc45106be205c0958253091e0f6c3b7841b080610546228b651796043411c87f10bb617d4628828f848615f211cc45106be205c0958253091e0f6c201876f083629741eb83a30f3605943f491c1045e08ac05280bb035603ac00d808c82cb1e643cd835f102e5b8c2fb8e968257107420d840306be114440b8415025608e41478c4517f22f2c62a836f077e08d40a1810d2c8a224c44c883702ca01d438987250f361e643af8c3d088a314c36f94f31d320e84156870923724f3417e80e48ebf205c1af86e30e770bcc3844713b0be1fbc61e86df18a611163b18afe851f08e41af8451102e1dbc20e841b0806105414784450e661c643a5874930be1fbc2e981390d921c4c39d8bb5188e30fc2e1810f1f411cee20d84030e761d7c4498899121e20dc4928299125230e23afc3bf070e46840868bc48e770efc1b78763189a30ec8d0829917151c4e3a585d317e62dec5fd85c3021a3e82222c81707b61dfa147c3db102e11443bf87330e321d2c3f786df18862fdc62783bf23424624494423988060d7c22888170ede10540958b650836107411c8b671646170c5ab85d302722d7c08a8fa084730f6cc04412b86be114440b876f083a106c201841504721fc4c2f87ef0bb61b7c0958233051e2d5c5918b67100a170c946955a851f1d7c1e6828f176a2f245bd8e5d174d0a3e1e6816902861cea0b4c3cd1d4a311c39a88050b864a343b9412b88a2205c1af876f04721fbc36f985f083a106c2018415091e0ee41eb89450ebe04ac6008bf3176a311c61b81430e6a0a3c2228169100a1c4c59dd48d0ee504ae3af836f045a2f345e48b7b174e2e1c402812b127a556a57fc2990255251636f86c916ae2c8c5b38b5316c62d141478169100a1c3caad89450ca51dbe12d912e8473100c20a823907820f345ab473b845a2fca1c8c6e30e1108e63c0841d0836100c1af8451102e10541c8848f07ae05a45918b7b047a1dba0b4c169167608e475c4169848605a21c8c403083610741af8817082a117c70182b104661e6c0d487810e321c9c1708391176a2f34591880520c22bfcaad83430b7216fc2dd893f111a2f1444a884510de591404f930d020a3abc2ba867522110e463c0816916ae2d9c39d88050721380e119876e971704ac44941699d662fec0b48c468edf1e043b7841d0836100c1af8817082a380c75c8bb5179a2c8c5c5873b100a050c8308773128e0adc9a94eb99d722d5c5b3873b100a170cb1c4eb982863a946238eb3900a170c57f4169821a050c0b44ea5821a05a2751c14310f92e1e1488299170d3a860a195c49837286460d98da9d331b7ca798665093a149c74bc5030d721c2272ec2991cb93a568c687749cbb0dbc0a193f902d224f4086812b174d05a69fc918b02d1380e5f98bf916f62cec116c73b021a08b49fc4e01a91a4fe26fdd46b253d377e28398a69b93141c2564dbf8d221bd43744dbd881e0b7a6b3c14b31b1357e2b08569255935768a693869a9b142406691609a3f074c8a24c0f807a56e25cbc7d118e6303c5cb4d1b842e097a3dec7bd036e346c71d4d1db01e1c046b34d1b9abe346c0de81b71f6634747e281b71a3e346c0d78d0706620dec6be4d1dad560c5c7f24d1b836e35346ae8d1d023e36f47f287f7007256e4267884b10864714447892b05ce346c7868fcf2a0a3f9c56295369b7b00e47f295b9099e212c8e2892b1fd23c347e795051fce54dc3fd91d49a3b341c0db81af1a3e3f1468e8d7c9b571414a41855f0aca4bcc033804909f216a46a1935d29521cc26d3c6df1049368631792f29b0f121498f4d7d8a0a012497984ad0c8219242af92cd2c0217526b3c2d3298935360db81bd1f66353468343798a9a0de26a6d5ab1fc61a5c6a687010c163fa26b0d1210d0e228c007913c8f7b1ef46afc1b71fad35760db8fbe9ab31a5c6a6c2f318e5351e966923c9a871db43b584c49a631e84a9b4d2f85e61a5c8a381d32ee13436adc912322791f3e184963a8f7b341c68681b7035e134c68f8d1d1f9e344468e8d1f0a0a17542e887bd0f9e34a62af873125d2352a688c5050b4e16a497484ab0aca344268bc2e3222d34360db8d0c9a2313e428092cd0cb218b401184c89a1b13547e24d0ba59a157c93b95029a0f06dc0e18fe09a073e840dd8f649a031f1c38086be99f30e8c1cf822e99ef04541c34cf5900a16fca24413b827604da676c04f0a0a59ea0e9c5a709f2074a675d861015d33a622682de99cf334c3614cd985fe24ea66bc40b05b933561e098948f7f1ecc3df925c99a71eec3e6925c999b09b4190965a99930754c024cbb8b3e4c3265bc5ef2b6532d62af958c99670a643668924995f177c05a487d888246dc102887d115d) (q (ReplayFast.packedGroup 6 0x617c0e3850106be1dbc20d8403082a557cc70813482230594052881715de106c20e84f324fe16c438c807501b21b6c2288817014a1e6c3f786df30be2bbc2ed85ed02ca08cc056812b06e20d7c3b7841d083610541cd8125174a2c7c5bb8bb31392271c5d68bab077e050c220878910fa15f4a8581910222218c43c9179113a081c2c0829505365a4c892412588a2205c052879b0fde1b7c056812b06be1dbc20e841b082a04945bf8bbd17ca2cac1df87890e261d7a092c12b087e106c40b80a515de17b4228879b0fde1b7c1cd8165046602b41b8835f0ede107420a82990e4e0f245988b29028e04941af8451102e1dbc20d84150d722c821e4c73b079211143afc8632a151cee0a183bf088a4f8a393cb7d16322de40a293e48e33059423e80a5102e1e6c056985f038e0d7c17880e48d730f041de8b2f0cf22c6a1cdc7630eca2f6a092c82f115611b2087c765073623c42c040a58ebe0d7c40b816505c21054201841b083a04ac056810f014a11f409280e5038f205c2288769005e1c9437095de814b0bf4052870882733d9c3de8eac824b059406c8451024a0d7c40b812b015a1dbc09c416d831a170c5f59827115e1ef443b81c68273114440b841508061074119847d02da04e22e4c877038a1ef40e341398836100c0d4847d083a114440b84150b921ae437a93f10baa1fbc8ab81390db7586c2f9c7bd1a0517263b4802f0e121b6c370950524c617cc2e487270fd260742c595652d12186a2e4c7690fe25dbc398416d80ea1da438e87330e321fc43f785db0d921b7c37095050bf65af42c7814102da1cec3ba85c9079a3a522e4cb390b922d723bacc4b0b922fd239dc02f0cf255020b6c16d077e46720b6c73b0eea10fc0b6829907820ef43cc818d0b0a081438798d310f51e665a0867916651dd659b85c916a91cee5b58b3d0b931e242c2c18d10f905b621f83710ec60a64453889f123222b4329870f07d10496170835f08a2205c20a84030836107409580ad02ca043c23e83710ede1da401781250dbe1b8c37080a502da1c7439987190fe217ec2c287250e762cc458f8b2b087e1d8c14c80e50b925414597858f078220140a08b3a8e770efc01787690dc61b8439285fb0e661c7405286df0d9208cc1b885c901ca01d4a82858f02823a545f18bb117021d8c14c84451d42218c48c8929124a2f643aa8bde8e4b4b3c06545c98dea0294371874b0ce6174c8e085110962571c00c93cd01c9161639986e30dbe1b245bc8b2117862e945de878905321d8c1e48ea10b9224645e089250ce62eea1e4c3cd07922f0433c8b8882db0b8420a84030836107409580ad02ca043c09280a502da16122e4c4410b921dd22c2c81706be2b7439386db0dc6059423e80ad08a21dbc2018769005e0b7c87f9785004e008c07283b702b654142c5416d880602b409286e10dc61da401787e90bf605b42a0966c814b02948e0416d815a059409286e10bf61fa436d86e305c2114420a840308361074095810f08fa1da401785d302da4704052851129a61cc42c285f3af0a0eda0b6c6b923810496170835f08a2205c20a84030836107409580ad02ca043c3b796e30fde176c39387190f021e640b68b3116422c643a087090d461ae417e95ab0a0617cc2978b2901ca4fc42b68125164d05b622888170fde1e643c087190e4e5b8c2ed82e106be1054201841b083a04ac0568165021e05b45bc8bc30e121a8c35a86b905fa56ac5dd85030e7a17cc2978bb901ca4fc4092856d176d0496b25812482db0d7c40b8451082a106c0b282e10806107409580ad021e5b8c3f787270e321e643af816d0bb608cc5d287090d720bf4ad585030be614bc5d580e50afa4fc408281130aea2ea20b6c451102e1fbc3cc87812dc60b841af84150806106c20e812b015a059408783bf04661c2435c82fd0a0617cc29780e500ea1c940b6950b028a2df2392c8630e2710fca43461b8e4e1c640c497b50ae5063e1df9644821f0d7c22888170ede117c014801f026a1c4cb7187ef0e321e0404185db09e2175400f8029026a12440d482330e4a630417f873b0b821f644fb89a512ce279c3a0810f077e59147d68f671f02226441c818f068224044ac888b0c3654ec3d747d98b8246440c689ab021e3d9a39dc9eb1362063475147259346497c4e689e113a60efc494811323125912389c4f109ee49121b7c115021e26aa0b2c2f102c90a3e7e28fcf099e3f5a116d7011e5905a60b489c082cb0d7c40b80ad01ce1cec3718d2a815b106c201881708a20d7c129848f0746059405698c5195200a42f891c1014a039a056c1650dc61b7c129845106be205c24783db07ae0ee41d1812b0ede107420d8403082a02ec11687f10be217d49158c61051e02b405280eb2d7a0232056c6e30dbe0dc48e085d50052007c24d8135015a27644ea89a313962e1c4e68145087e3802056c86905fa61bc0568f87200606c47e3428f88a2205c1af84150806106c3b78253091e0e8c0b2822d0fe217d42f885db07b60dbc8e08a4b1372277c543810d051d0dbe0b280bb08a2205c1af84030ede094c24786e3014a03acb5e83d7011908e6b128ec6845b1b8c3cd87e906dd0596129845106be205c24783db07ae1dbc20e841b08061054b7187ef02ca176c2f885f50e3200a400f84f1035604d42ea8083045a) (ReplayFast.packedGroup 6 0x13c467584ff093600ac00f802905ba10141fa8b26869b13fc278802b003e0d3467582f1069b26142f3849b0fde13f400f8029069a113c56c83d9079e0e9420d8403083a06ac09a823913c2277c3fc89e3015a25da1d2c5e7089e2b641e783d9074a17144c2834d005e1fbc5af8a2f157e28c43fc839114652afe250849b003e127c0148abe889f179c2e28985069a00bc250849b003e127c01284f700522c8406380cb089e123c3b783a5079e2d4c5af8a2f16ae28c455fc41f2c02271409a8abe96af20143f74b5389fe00ac20182de9643179c4c2834d0fde13f40148b5708361054201841d0356039c4bb49858bce13fc01583db15b226141aa82d8930b179c1ed8ad909fe00ac590848e8bcf179c33c8b5d130a0bc45a94b5d803e0094045825b011926165a985c50bce0d5420184ff005619cc33c841505be1c244c2832901ca25f24c2c5c50e120ca40728985131d2d4e2e285e70cf22ccc24d801f004a12045af89fd1302096c4d4808d00ee39422f3c5c5005e2d4c59985e709022d745afc49b16812d762388b330b8a1fbc250849b003e127c0148a2f138a1ffc4028a3314621da4a74879108325804b3b87d30d621d4409e4b5789fe59ba599c4f1003e2cca5a9c3550b8a1fbc3848403083a13fc01586b70dc60b7a5a2c9e1100a277a4bbc49b003e00a44cd899d12ee1fe411c899f026a0f648dc4b41b0aa3aea1a6c35509fe00ac1a682d8967b2864549827d14992c1e5168a8f0d4e2a9235ccb0705b1101e3f784ff00560b6416e8b070dc6101c1ed86b68d631ae435849c9880e0b722f3c4ff0056618a2e2c5c51392179c3f784a1093e2cec2018d5b0c8a45f435b4b3b89fe00ac59cc2f305b91ade35b87ff100a2ab235bcaa90ff62aaa310c40105b9171631085e70b8a1adc359841915fd2726310802f0ece334c4e4498584fa26124e4c9c90c4313fc278862105e61b0a593c13504722772310c621164d2cce057825901552c9e2f384190b8a28b413c8a488c4310742f3c2f30c4217143f78a2114d613fc01582dd0bce09ec53245e78942127c33986b30c8a29b4537917d0bcd2bfebd9827904f6291a531c80910062ab2310c6210fde298c4048aa4953f09f49e18a4c94c718844d589c98ce60bcc6ad49ab8fde255e404880b15511886310849b1af523ee24d903a8c43321c66945c592ae17143b39137073a334a2e2c5c512ae2c9c3f7862122ee1ebe4058aa28c431fbc35185c50f5e23ec4ab84a1164e127437a91050c422a6c0178cd3093612743b68d6b09722a1a310c3c710022a5454f87370c42564a47dc4ff09e21b045998aa28f5f17144ab87ef0d6626ac4ab86bb0c8a18f627f84a10056127c8be82dc8b8b255c2e28a0713921ebc53686a30936127c24e8a6b0d6619bc5328a670e6e188431e88fb127e2bfc4d7959714c62cde25c906c95ff0f34ab849c98b8a255c35b8a6a92af17143f78b3713822cbc3f78b371382255c4e48b3315561ff455449c9966e1fbc2e289c1139219d4017876915fd2cde2e287ef140e202450c4b33900e200455686b7154d2cbe5378a0f900a29b24e0c4ff09e219e433b86bc8b8b171448482f312af13fc27886c30cea356a484c4ff0056101c20e82dc8f5f13fc27886790cee1b022e2c5c514221adc35989fd141a106414089fe8b8b1fbc50c85c5100a285a2e2ca1114321a8c27f84f10cda19cc50786c5141a188439e863d1212255c1ed841b0806270450087890f5e1714c048a0a965728441eb8a6a9653031c12980ca964f13fc0158b2385e60b62590c44b05bd2c7e3b48b1b8f22497257fc4ff09e2334c577c2f30d890a5614a825908612b761a9899693d3284413e8a48814f029c83c8617200527265528aa3100e29aa4e3caa5100a2a8a4d5caa710022a8a4d0c1f92829259e34395da928b13f400f80292f960744204813c91e3506c11e937c91df007c012942a915713f427b96170c05227e11e824713d1222e9c8865290fb276425c89d490f31664b73487780ba4f6a431c2a30cc9104e20982dc8e77512c530424189e2007c055841b015108d6278801f005202bc4ee8235048227cc53584030e76632a41cc4ff09e20be467347efa182126c24e91dd21111f6639c87708f33126c00f849f005205dcaee47758a5e49aa0b5c06700c6163a0a2c145079a05ac3b9475fa94a268239dc3a3236118a603384c68a8b14b49244457809213cc2d692f3310212b2081c17702ea012431484ef0a4e14b4256875f02a61514081820f2d5a17f43ce8457190a1fba314c37d02ee05d4024849b0e764bcc256875f0aca15142d295030206487431481cf1a8d1cee01384f50eea086456a84570e751dd690f84f306fa008488f8775049e17ecc6b81528eeb487c1be804908dd1d7e02492f3095a1d549f3473b88b60b7a393c5a5093615942af8dfa8e331a5c1fa82f3313a0b72389c1cd041631e236fc3f505e6547235ccd07233e3e1a2c0c1c30b8d111647a8550887f5c3c83b43c9b1c206aa1cdc31319490dc629883290e490d6e1738417061200048a84297b17a4732149c297052620c214ac3d706b646e2004c0092db5081e82e81c79e9e071606a8e748323113c22680c8828f050c21d889c82571cd44028772824b591c49e4111ac86071443b88ae815b0444228816508fa029440b879b015a)))) (q (q (ReplayFast.packedGroup 6 0xd7c4be411192ee063c521811104ad0d2e0ff8fb284af25dc55f418f92ee1fbc9e18a0e821b126c00f849d15d6500c2c840a992ee02a408693c3031d09463398a6502762b2c2528a60831f290c088ca6b0ce6299433c827d140d043623880a907b65d94054801f00520434088841b082a26ac20d80a9046a100c33984810d6213fc01582df05e604ec1c889ea8223044405441398936127c3a58574822319cc35884ff00560b7420088931466293c1408a94821b13fc27e84f10056043416e84050baa13fc015862109fe13c43618b330d622a9c054802908620d2c8c289852cee28b44ee8a8f0b861a9cb29410d815213f42788403083610542ea834b046a043409c802909fa06ac5248a5b0222277209cc767003e00941299610822329e48c889f2821b27a409d40a98fde20144bb84ff005629b405484150c4102a64bb8a6d14960d3405489b9031e04344ef8259133502a63f789c712ee29b43588aab046613f4278801f0052096c128825713ea069c4ef85d50152170c4498a5d0882063409c81050221224e27f802b12510d363f7897714da1ac455589c709fe00ac44988a9069a26e4128825713ea277c5f58a5d12531e742018899b0be0b621a6c15d113220dc4bb8a6d149613f4278849b003e00a44cd825304b227d42ea813512520d32358c7ef0faa1adc3f786b10ff62a92358c67314e22a4c35883db02761294c048a7c94e31fec3f746b18faa1ac43f74a6394fa129454949778fde255c4bb8a630ce62a92531c977154a25dc5498679153e2862522c44f027527ae54a84a514fd27a624e9742939327bc25289ea8b8b27a4547444f951e129453c4413894a2a421b7c49b093e1d642ba434d8ade29ea0b6c36f148a04344d8411594f20454524413b869a171409d81af13921ebc209816d085a0fd422746b194c629c43fd8a6e8c6f2c8453545c58b8a0d343b386368b8b0d343a389c9082604ec0d7816d0b8a13fc278849b09ee1f4c934879708520bc435849c988260d3409d81af003e00a44d5c13d159604d23d7c4fd09e2126c24f85d70e9615ca226c029035e13f40d58a5f31ba27da209d3c3069910364e492c0869b05b43f7834d165e1fbc4ab834d8826103409d81af02da1fbc00f8029069a04f43a8880b08991d4e3b48791005e4972226c49b0ffe35dc6bd8b1b14e110963a8849b093e15b21a6c49b093e0d34212813b035e13c424d801f089a04ec0d784fd0052543a227c49b035e13c400f844daade1ac2212c13b09fa13c40d785d0882704ec0b687ef082629b2206c40d09fe00ac21182dc882706bc27e84f10936007c01489c90ed21e443d7802f24ba1d443a985d1027a29ec52585c1022a3e1a09dc13b089a13fc01589aa8277104c3f7842512ae109420987ef0f5e1fbc2098425027627243b484a1093e113a4e4c80b10062aaa212c9c908492c864018aa693931d9c09d86378942127cb00839d226d1096212862f0c6e2cf433c8aa48c6f25dc2094425882604ec2e287ef084a128424d89c90c6e2b764058a909393128424f8767130a113c547442588261fbc21288091525109609d85c509fa13c4250849b084a1932209c13b0b8a13f427884a10936104c326874f084b1d542e74413827605b43f784a1093e2994212802f139229bc2098a070cf229b43ff8a710ed25802209c16d14ca272453785c509364214226842708262bfa4e4c16d0fde272450749e388b61b8cc5a49c982da1714212844d139219e450349c98936278c842442582da29aa209c425084229bc3538a208277113409d84ff02da27242098a6e939317140b68add130a29945908a0704fa09ec4e44b218cf229aa56ec16d157f283c3f749e38d4e09f44e4ca210842290a4d5c42119ad04ee09d897790121fba09dc4ff02761134209c4270056104a09dc13b1355179e3ab864c827711342f38977084229344e483df0efe126c00f80290e9629f44f189bb0276614a4f1c49b093e1274acb867115122cdc54e49c9949a17144c28a9304fa28624c2c4a1093627224bbc44d0b8a128424d898512ee27263a4864c930b13fc0158cd692ef179c5498a310ff30a0452645e7889a171427f802b0e8e1f4c3cb842705b911360b685c50fde274422685e713be202440189e113c61d1c3c887d28bcf05b44e8880b0fdd11360b689d10fde128424f844d0bce277c40089e313ba1da422745e782da274422684a1093e1d9c4ee844f805e5802226c7ef09fa13c424d801f093e00a44f085d7100e277c56593c30e9604d42b943a58ffe2a8a1a6c7510ae508d627e874b010505b611a834d09fe00ac0b6844d0c420e92226c259132d0e96226801f005204d41d2444d84b6265a1d2c4ff0056272459984fd00520e940d38253132d05b611a8233069a13f401484150836100c20e8a4913ba06ac52d8aa50e820d2c1d2824104a6096c4f989b7077e05b21d2c9dd09fa13c424d85d50d610d2e3f7801f005204d409e8acb138d08d627f802b074a0b641a682350696265a1d2c235069a2b7211cc49b210d08d61a6845f09fa126c00f8029074a106c20a84030356113424783d913ba2cac09a82390482113c00f8029026a126c4db8a49021a3db415b8235019a38aa227cfef1f7206c47bc444d89fe00ac67443a589fe00ac1d2848f089a0b621d2c01f00560f3c1ec834d09fe) (q (ReplayFast.packedGroup 6 0xce419b8a31059e28fa363c02f12ae1fbc4078aa9078e1ddc4a488bb127a22a43b484a1093e2a4c2528a7d0d8e29343ac917d0e62297c3c087df0fc21b3e21b91b708ce062c119823f048e27dcbd089ba8d8f0f1c3f7880f06620a045188cd504fa041450c86c708ce10e421b8a3f059e297a363c1110466091c1ee89ba826300bc0988a6f12f2267c39d413194da0aec39a880513222994363893d127e24143678a51026229fa367c90f14ca129453088050e6a25bc2508491093e45f43ac8a43050228841678a3704fa18ec50383430f521c2c337888d0f0a299c4c682990d9e24924c8c8050e6a1e843b484a1093e1dc449f890513221e748be84e50eaa290c53083c10b7e15744e8870b05ca103c51042bb805e13f427884a1093e12745278a6d1512199c533899f12ee29bc3fb87350ee224fc482899122fa1d5453085cf0b7e19d43838a07208e134415d499194de1cd44bb87f714a22644098c7892226595453085b90b860dbc09889d0932329443c48a431322290c52884a1093633d49b58a609513293c536802f14ca1294530897912ee1fdc363893f120a2a7401784a514c225e44bb87f70d8e24fc4828a88953b00bc4bc89770fee29bc53687370942127c3ac917d14a2593451096550b8610844e84a8b826215ca544c02f12f225dc3fb8a6f148629fc1408a210c76103c38585c313a129fe5218a510f1218eca3a4a4f805e255c3f7849d0e0e4114267904e9367044400f80250e0e1c0433a811f01d208bc0a5808c92af255c58f89790e9e2b74252880b14f5267e3a78b1e8f871da4250849f0f3a45f427287590f8526762679044933728f41678a5c932f00bc409899d12ed262e1768331091d107620e80ae887b1d3c21e47c3882629ea3a9c4a513651ace3a38b1f073a58522c9c7c90fdd10f6250849b0d650446088802f132d04463e1843d0fde044427e84a1093e13dc9038b1f243a267c2c98dda887b10f44c581111006265c3a9899e8f8710f44c581110f861d1c3f7880b133526763a38b1e8aeb04a43a8857492f31d4458f490989a239aa2bac49b093e17342ba46b38d6619322c9c59312f110f64848110879740ec31d905c8223044400f8025011629c215dc3cb052210f415d498d8b76236a2c9c5db0bc2164c4c649918d4651d24c7c4ff09fa13c4250849f09ee00a40d59269080626043984987881e295a4bcc5e512f1260e21b933b1555179e250849b0bcd1396250849f06ee13924c0c7670ed2208a431c4a1093a218a088c111132d24a627e849f09ee12742c5858f02ae17fa2c9c49f093a055c2c947db8baa15b23d6c3cd078a29b2366c7410e6a292a221cb99018d04965368aab14b90446092899d022202a440b899e822304944ce80a90df61fdc088844b0cea19bc53f8783088662d44c8898f130632cc36692432a0d110e4ce80a90e02049408883d7005e29fc278801f004a13dc06380c5023e1eb416780ab015213f427b88170bf21c04278848516be10141fa8a25138a17542f085c31de9044609283d70cea19e4337802f02221fdc40b899f08862a745548a9314be1b1c49e890f236a32cca7e9629147e17844fb87ad1511110e33c8675024a0f5c0888817133e1fdc3c1866f005e26444cd898f130e110c363893d121e46d465987db1252260c2f089790f5a2632092ca7f09e2007c4bb87010df60494055898109fe126c0158b41023e5032092c9770e021fdc33c802509ee262c54580c7059e2674527812495571e2488841259336261c1e38773086e0492545c98b12ee1bec38087f70cea19e43378a7f133a26444cd898f149e0f1c3b9893d121e22a45558983053210e4ae084b9131a2a2c4bc823f29d92aae14f8349065e114c4cf9691130d2a7e14f98509517127c24e929092ef25dc0548a6e8d6302a43588aac94ff26740548707132d29c624d849d141f56045074a4f8942126c399873d0e6a19345484a45829632a2519c5e3151528b6351864c94371de43984a0fae863942506c50123850d361d5834c8dbf1a5c36f47458e8a33da4f1c2f92c4526ae1df91a08e471da4391497d8fee6082494c7fb31d1224e28695ee902b0f848b946b787b620521a3c3472b4d198e28394c8899b458cbdc44078a8e32da1d1c5290cc502a63d080a886930d244f14249ae4609221c8c5292e7103ce1ba80f286b326d49424355807256d21a6c3a30999090627a947e831f142cc384033806659fa076c23301d9059624a96e482232674054c1650fde063c4e386b7022202a427f802b0482101ca3d82dc84831fbc0c788051335059608887ef031e1adc4e380a909fa13c400f802906aa106c0b2841523722d142ea824107b2100c09a81ab10d10a9608f80e884af2bfc50689ff050227f20c7c11107b602a4358818f154e205412b8359132d095e08882570d62063c55382a514920d3411a841b145a09e4508434d831e04443588aa704ae2b2c3a582a5093e12848be84ff0056007c014813508360b72152c49f09421d2c8be84ff0056105416e4257831e02a408883db0d622a9c40a876702760cc41768839130a29120c7c11107b6063c12b8673005e1d9c08886b1027613fc27e89eb149e1d2c20082a484af04440548ad909fe00ac71e91b8831f04441ed80a90ce61ac433c818f04fa2a548dc827906aa289a0c7ca1b2372) (ReplayFast.packedGroup 6 0x106c4ee80830229043608884ff09e2128400f86c317360e343aa80af14f2101467a8a5a810713f4041410b808629243b484e50f3a2cec2f340438ed2044427f84f109ee00bc0218451102e0d7c3b787ef0152042c4cf89bb021a29341e7840109ca46e452f87810466094c12c926913ee27840a1818d07d6161445786070b9104360888817005e267c05684ff005604343ce8898821b0dfc08880ad102e02a4518829504f22862085c043102e02a408880ad021628c454987f9022202b427f802b0c41042e0888043015a13fc015917705b1020e3aa8082808704c415d86b5021a010c08583c709fa13c401789570fde203c2ea86cd092212743bb893d127e251c4878905120204944b589cd048a170ca768ca70c3e1eac1cb8a35099e14d438787850f0e479c32a88a5215d0496017813112ae0aec35a810d0086042c1e38777129222ec49f889509fa13c43f7880f0baa1b341988111070e041409285c30b7e274c041875513ae05a4140863b138a51d43c489cf059e272c21c8ca7046e08cc1ee89a2824b1ddc49f89050d9a1fbc407802f0ed21284248849f093a1eac38587810f0a1e1c39881132d6615342ae891b0eb6259445186670a6a276425b9098821700bc4ab87ef101e1b344ef8a4b048a170c1dd810b08ce10e4b798a3c82170eec45c88b7112e24143a2812480871ad408686cd005e04c44ab82bb06621da4250849f0216010c525825714ba45f43aa8a910502103c5174257886e1e2412b8a9105360cd431d87a8866b0eec08889591176119c11b827d046626e41ee8a1685370eec08281290e8626e444a88b7046d095e3f7802f0942126c24f825680871ad408686cd005e04c44ab83c70ee6042c017813112ae1fbc3b484a10936127c02182578eaa0dbc3984043929222ec49f890502620f1c085854d0d6a0434366802f12ae1fbc40782bb02220ce40218a470c761ea43c48a41081e095c50e8335146a479c1a3842113cd010e2dd893f120a225449e88a9078e0e1c02193ff0aa222fc14d82e5144e2aac4c3429b92e21fbc407811109fe13c4248849d0f521e143c488a314ae103c3628a2704ae0cd43378a39151a0d2425b986f1db1010e49f8895078e0e1c0218905127a243c3f7880f0922127413e82810c7609dc3d487110f0a1e2414d840f12da28043378a59072612e425b84bd14aa239467f8833020e26b21c9c949117624f48bc890f093a57041cc83930afe26b467f8a54853718d413b863b00860cc427f84f1093a1b1412b866f14520f4cae086510536105c08f8f3c87a725a4248849d097212dc25e8a2511ba20c467f810713510ce648286cd005e255c092c7ab0e161e14089d48b22ba5aca085c6b5021a1b34017813112ae1fbc40782bb0942127c09284a502161d6c2098c4922fa16fc3bb8ae107a5042e15d81310d6a0434092802f12ae1fbc088810b12aa225c4a0811329ee556c4dc82550e020cc40888675142e0ce44b78a2e8227292c1e38776821700bc09889570d6a043415d81250b7e129438586a30cce1b3433a810b13fe16fc19c83372caa287451a82cf1481042e27884fd0fde203c2e783bb0216285c2df8339066e51244cd8a2e821706bc198811109221ddc66a893d0226155c085890f28921eac385870f0f0a1e1c17296b3129a246c48f911d10be4c342058a2913fa25a414892e7114612fc32a440b81460e340e68eac824b1b3401789570fde203c19887690222007c0128a7b078e1dcc49f8905024a1c0433a8a0b0672288c051838d30920954046436f8e021642092c6cd0942127c3ad8a750e6218ec3c087a8821b1ad4017813112ae0434092836f0d9e29ec1e3873508151b3e2098739078e102e3b9893d11522aac20583d2884308fca7843d394a6129452b436f8936127c3ac8a8a846f1eb45044125821a1ad4017813112ae1fbc40784fd09e2175409289df0f8629742098a91048a170c21b8a7b0e7a59541b78959137222ec3d68466824b13f4278802f0262255c3f7880f0baa043435a8769078e1cd43b9893f128e25244828901117608dc092875907a6049a092c02f0ed2128424f917d0e621e0409243d3893a108211bc735078e13f427885d50222128424f83d306de049c11b89c90b86052c12787ab0f025a340c14421848a170c85184cf0c3d049e4e984a513ad043635a802f0262255c3f7880f0ed213f4278866709ca1e043ef879d024e175408683c70e6a04943bb893f120a444c3d585c313a60dbe097836e824b1cd41e38777127e24143d585c3139e268c21b824729d9043601484fd0356277c52e82450b8610dc08689b90f5a0492086ca9b13be044424f849d22062a1c25c810d215a093c2f189f4824f00bc09889570ed213943ce86b505761b3c3ab81272c56108450b8339145d1d5e52e843713721eb4123812588ce22d445481248d9f1da427287810eae00bc4ab84a109360f1c39a8773127e241451687a88d8f0234ba146b5805e04c44ab87ef101e0aec3b48aa9078e1ddc49e893f129222a444a88bb0d8e249452f843708ce08cc122823f048e27844fb89bb08ba1ad452684e50f021f7c36746b58662044466a810507ba286419c8a310d6a25be051838c924b0f1c3f7880f06621da408884a1093e1e748be84e50e661d545268a7d19aa1d144d5810513c226ec12a83dd1432))) (q (ReplayFast.packedGroup 6 0x1274ba18043003e009403e808d07be1d1c3b3811524ba1edc3bf407d80fa044427e849f09ee12741278175024d045603e8043022213f424f84f7093a0eac176812501a6045412781278bfe163c1674115866200bc1d483a709fe007c01284f7011a19c4374924c8153010c35980a380fa010c088801f093e009405189770fee27a403a80a904aa093404687790cee46f44e4873b230605a2054c0a9014625dc4f4807d008613f4278895b2c621e62054c07d0222028c4bb804309fa128424f84f7093a02a412796170ef217ecba382bb22fa10b2054c01f004a27a40468043005204d43d78139093a19dc093816d0501028e03e848509fa00a403e811104b2094c0d3825b008602a435889f72786278427e84f10baa010c250801f093e00a409a8a4d046a060c53e917d2322297a03ec0430222028c054807d0d6225dc35b835f154901f6051807d0086044427f802b084e04541ed86b8822b01f4051842700861d1c27f84f1035606743c889970d8204542e687d2833b010c0ce80a30fde007c01286370cf202344f441ab833a010c00f8025093a19dc363419d814602a402183e115961dfc0c1c0430e8e1d24531414b8296133c26a8e5e8297242484d41158086265c12240a380861d9c250849f0e521de4051863d240e010c24e9743003e009439480a3093e1d9c278828d0262052c046961709421de4398807d09fe13f43cf84fd09ee12742fc81152e8e067415d414b893e010c3b384a10cee19e49038b068147010c3b3849d0e52128424f87790e625d0c03e8111003e009405181830296023447782c71382047a0a5c251008612743b387290942127c3bc8731022201f4051818309fe13f4207879f0fbe5d1c3f088130efa009427b8029029606b406581ab2e023f5c0ff89f2829744d40a58129128a08aa128c11100fa028c1a282f3071906ae2678b848307044427f802b0f7e1e5c1c6834505bd01f6021876709fa128424f802903061d1c03e880d0e521cc43df87970356045627e84f7093a5d0c494952904ad01f63f7807d005e0bb41a38d3508c629aa03ec2510fde010c0c1874700fa1d9c08884a1003e127c0128731163e1e5c4c2829b069210a433c8357054a0234565811486931fbc31b829b9036010a128cc870086060c3b38cd28307010c3b3811104a2060c35889770d6e0d1c1af88388307094427f84fd09e2127438086c30d7a0b8431781830bae153415e829b1b6e3b7a14dc4f109fe0944380913a8307127402184ff04a213c438086bd0cd218bc36182e12e86007c01289c1011a585c3bc877d00fa1d9c250849b093e00a42b6813d03060eac39882f5093a0a6c43e8ed32146468c7c5429b89fe13c427b926910d1094608884f1003e0944ab7838c84af17e4ba3822905750946021807d04a2127408897432a5204c43bc87670942127c27b833101b61c1c163848305da23bc219842d0e62585c1a2898f22fa0fcc49d89850cfa19941d9822711565d1c31d829a84a3010c08884a1093e02a435889770d6e0d4c4c2843114c61d2c8be407d893a01f4ba1411584a2200c4f5407d80fa044408a838d2a52010c3a683d50936127c3bf870711de24bc0218245930a113a08ac11500861d9c1bb84ff09e2334c36286730d85045603e80430ece0ddc250849f0e9a1cc427f84fd09e2007c01284f7093a334c9348415081225dc3cf895b10261f7c3f085d50d7a19dc04696172e8e05cc115811513aa178c4de4115889a170cb138eea80fb13c400f80af05fa007c27880af0086256c24f874d09fa126c014807d026e108c3ed407d89e2179c021895b0e9a0f5427e84f702e604bc03e81270efe585c39d811514c6175c22789970bf2170cc6f8245203104560218819089d010e08a8257087a010a19cc1d528050a06bac8f9480870a04021882505021214239804309fa13dc49485f9022a0a0412b849d2e8e26cc15d41158502010c410828104ae128424d874f02290a0602187ef06720a021a3c39d074e262a19cc257008610f4358433586120a5601e93ee84af127412b974285030e94553425784ae0a043a880430222126c24f83350ed619fc0428295081a164c21243358256095c14087510086128424f8731066a10343f787b508490cd614082570ea2128424f812b0e621e5c021811109fa13c400f84f70052127419a8cff0aea021412d83d90bf206ac3418d67103a0d7c56c841d15a10cd612b82810ea2127c24d82958ae60a0400f84190052107c09a428180861ac412b811109fa13dc24e8821104a0d7c380811f052a0a0467f85f9148a0b3eba382bb857628cc4fc42bb8bca17844f6429b952a2a042f489ee8503010c358882505020a5624286b08503010c3588825022220841af870104ae13f4278849b003e00a41c682810baa02bc20a81350add0a0624d81ed03ce15ba12bc04313d6127c24e82370b16095c2f08a81094a29ca12bc49d2e8d08de27e84f7125217e20c6c68310c619ea0b4c753136104967b9974e81071b9c6de40438086020c09284ff09e21af4b66813189361274ac241258106010c092812b89361274aa2412592f2113a041c083133e1d3c250849b145a34ea08ac7c70c99043604295ea8217126c24f96ec8107010c552810b0e82010c4e387ef10560dfc55183c1025624fc44a8905090612141c38105021a) (q (ReplayFast.packedGroup 6 0xc9416d41d3aa3e0bfc6904133803e1bd4348850b228a0d240e9871b0cae04cc31643eb803e560a0b3c86b02cd0f460538eb681f3009c07c96d6814f029c0ce83d0874f1bfc92342758aca19246ce40a7814e036c1d240a7814e0e9c074810d808a581a053c3a701d2029c7f88f0f1fee1254289805d04ea133c7f7810d0d3a0bc4c5684191ed509d61d38f0f012a3fc402e8513092a3ff42048ffb0d0e0fac28492f3222a18bc2a682f1315a2e743008f6b1f6606bc01f85992da203c4bde88dd10b609d441843eb87d63fc2204d3f107d7133c7f740a7874e03a405383d1081a403c8118b9d1f660bc4c56869d0a32125402e84191ee10f461ee900e814f029c1f5900f021a0f4420a90130b32017424a80950a124bcc31784092426214446d81650d0a0bc4c5684191ee910262cc805d092a025481b82e505e262b42048685292110561d38f131e3a3c6c08684950a124bcc31782e52f790fae05383d1082a403c1f584138b3204321f5c09507d62144267900702ca40221e8c3a71a823c64818902f07a2142420940a7a7e2029a204c4191eed029e20493a707a2029c3089014814f133c053900a88130f448079843008a500c0ea8fb305fa0e9c204805d092a16648098097099e40247b6921310a2236c3428419807e499a20ac3a7081310247894413a5e618bc172802487d7484c1f5440d874e3c5a205c11b001644f2204c4cf1e210f461e8901087e716b48cd43eb899e40221eec4cf20010f4e9bb932e87a3133c80143a7a5020e9a1e2c04d2c0d067e00f93ad0a1e45140cf92d6874f0e9c0ce83c50d46047c80043cd803e1434c5d852f0b4a4aec94143c5874e06741e28bdd2a52401a1e2c3531c86133c72043bd8e024e8a1d3c0cd074b0d4c7234399804616f21cbc04d071d0e4e3b5972a871f0bdca514373809a61121b7c1e928bd0bee17d866286bf510c39243578b4a4dfa1a9c4d3201d0d2600f86910a62142c68f93ba868f07c410f937d1f650d1617a8662859f1ecc9d242bb839a0fd4b4241c983925962156d1af1dbd0a9e06998e685370dcc1ba882c851b1d641e8838e8503007c63642779ca2035479642578d4634ec38287c50c86192cc66850b259a173ca61978c84a307fc29181bb28290916b4185410a0e12bc027857084730b8caa3423797fa2fb419b8bf0846b1d5495141ab8b3225420cec2f10aed0636067824a83071534ae3416d9fae3e5479f90bb27aa3b7a0b4c7fd10022c4a0a3d53b1085051600f947b2b0646120a0d23b01cd04ee00f82a7055a00b209cc01f257a62243f84131878a051c49841258a0a14bc393411581263014a9d410b8b4a115a083c1b3273e60aa054cda7105501f642194e280870fd40e68d0905bd00ae242882a80530bc416e401f94e2010c24d801f2106041c306807c804b1a1c47b86a8803f041c11b84f709fa00a4021813b102e02a42fd802f0ed21f7c92e880f1026126c119801f004a41dc015808d021604463099080821700a4021813b0df613f427884a1093a173c3aa85690cfe5f7c89a402b89361274021906d02761da438090850df61c1c017811105920b04a2180e700560492054c49f093a02a4acb889f134a08fc4d74107821629c4083811101be010c47d41078222042c53880d30052010c09d849b093a045437d822d0612041a08ac13114e2045408580290222034c021813b09361c0437d9085024b126c24e8237045a041c3ea81248263010c24d849d20d904ae28b88452a3d00ae27f802b05fe62ba08ac07d022a126c0219082822b042c3028043027613f4278849b2c624202086cb9d1f65042e24d80432001020e0e089a080fb126c02190768053020c27b812b008604ec27e849b20ee00a403e880d0f6a24a42fc90810c0a420a014c49b008641dc041849d2b0200a409d87f7093e2a8c53c87390fb224f449f917911d2042c542858f2b2e24a40548141136e20441e6889f1d29042e0218111093614e4b28855b13e6184c2e09001049a2772041c02909fa13c42e78043093629e40418aa4820f010c11c40838b7e4202014c043093604ac6bd8107093e126c0418573020a29c401485b9008604ec3fb801f004a49743c087b502162a945428115011a28444978a490e82043208acaa500ea010c09d87f7022219dc0428aa3022a26da086c3bd0f565564b2241078052020c021849b1aee35ec92e810b14e204ec3da849d20da13fc9d18131160e009424f8107003e2a1425c8a990ce2023449785c48217010c09d849f09ee12742c5858f02ae1f7c91a4107808604ec27f84fd031a1f743cf84031045020e53880290b72010c09d87f7022213fc24d8491093e127439987510eaa1d643a585692746063434191a7010a162c09889b71f0a41dc8418d7520da35e428a803f12e62a945478a8514921a94319857b0976041c13b883b10621e1c46e4029808613fc278849b093e1094085856d0ade1af43a58139210a1a0c583811106a213fc021813b094200ac00f8029093a19ec15182cb021a0f5c9f48083104504e624d849f0ada1d2c08586830936127c2b6874b09e213fc212810b0d7a15bc021813b0222007c014808527d220ac20d8b072109049e81390df03f23d3a092c05d12cd045639a81448153127c24e85f50b15028e3ef919a8087010c051407d8ece1d1c92e40438152) (ReplayFast.packedGroup 6 0xf94bcb45c98b6a1cea191c57f1d7e15fc7758539064617223a2d2cb0b0917262bf8ec727e23bba191c4b502ca0c8c29c435380ba448446580b706a652220c1c1830d5d0c8e30286110645060e317818286470c8c2bf8ef2864701742bf85130d3a0b942e482ff016e57c442b82b1111e0d0422f8ec706460c9c37d976300923304776911f2a821f8c95345c98df65b2c776457b89e616b497492f287070b9448388a7070618e415a80048a73134c72684d31ce2172426987490c0a34ec73a86910a723954c0b87448a731bd434885070c8e348c25584af0ea2007429c857b1ce51d2626987488b93134c2bf8e1300ba144ca718843224202dc17f8e710d3a18443028e790b9239ca373c8cb00ba12542ef85e304022c5437384c08e9315fc7094747a6ce517a3a0d3f121b115fe04c84b502ca1b3c3a0857e8e8b017426784d30a26214446680b5016e07c417f861126721f8c72b47438fbe4ba23a0c099096a1c3c0b2473b87fe090a39cc0512c611ca6067958a8e4b49dc20e471b83c24db2388c0dd2cad1c3e0f0929a8e17134c71d424b81b2092a373c68911151b860f094028d9f036402295cc8d9b01149a746c781b24eba360c1ff1c751ae63e298cd1a391ade0e5922883cf079c284804b28bd1ad60ed936c8d671a1447246b1823e3d3a33dc6051e99199627984ef0fd608643014651a7be0b2495b464d823e388a321c5af083918f629797a88c6b047c84244438b4a075e298844e82cb0e9422181d702ca133c76398ab08c914f629883758a0a0dd2099c5310d221bd4aa9813282cb075c22183a50c6a133c778853d09a618342dc816500fe33147638eed1c263afc282804925e612b432086490abe4ba430b8ef30e0e1ed424197e48a7b133c03f8ec70a0a18346628e8f1dda134c29e8e1283a714bc0e9463785a6108231ac4cf03ae3bbc0eb856c8aeb1a5c17997708a7b0494a4141d788860e940eb84cf06e60f14bd744fd8a1a13f220bc5ab089d07a629685a5243a1434214869b03d2357ca6a43cd8d224e821bac5a5089d0dce28682738d3a10a20ebc443074a0dcc267827303ae134c1e285b902ca1434728945b2075075e2678273078a0e9426986870a2612541ba8e511e5a3e140eb8fc524a20f3484143758aea49f4796427f9e5a5f2481d427389a6043473b41658d0e017404a849505ca0c24909841730d2576c428885704fe18cc31c82730ec224740b2888f002e5b6c3c596a106ea14f21b9c44306e6134c0868e7486e7110c26784d306e63944310c0453089187e30b90e88bf3183487045e9a7e23cb22f3ce772f92388a2f0c3f5048513c617583f52ba5090ea44912503e20bfc12181ac88870e9430984f108863baa10ec0610439075606d81d48b9b1f7c41041d585ee075457144438aba110a2e0c50909fb0bc4c5d44438b820e9422190d90b9a1424a2d96e10a124bcc32486410c5e445403f82e50c1a61a486d85e109fa2e7405882291fd607cc1788bee89fb1a74296842509f9178628485130df6338433386fb0d3a1924320852d089a109420e85430e464ba43798dff1a4a0bfc23181f32955173626790808b931becb6544438b82110c28492f3222a3d2c02280cd00c21722221c07f0b9a35fc79782f100c2033402298bb09de110a2e6d5291e95172693d80890cd619d467f8b0b09722c022e2ccc903aa03a48b245c18aba16420cec0e90339164e2698e748b23134c738458b9c4e5f2474345858036527a2bfc4cf0ae915ee296843709f915b62b693f11d8d15d62698e5089e3133c2ae84f08adb134c709455d8c260e92278ceeb09e24fc484044f18a1e13c4026965c8ab7143c34b91428a73195cc0d4535a2425da2281c1f10e3113fe19482d889fb14b4aa9913f083913dea1b846c89e3134c72944e58f8e1c0436144bd85e6340220cc0e9275d0f7604b94b287a314b421243a5814e403a0a0c52f00c201fc15882c905820cfca2182ff02820312053c0a708320f741d293f101aa0f44813869d097a604ca71884322423c5ca4494412c3d12f618a869d2046184430284bd204912fe3ee8826897b237c81544a187ee0b7220cc3dd074a0f44204841922aa18bca1a9028883340a420a9022814f029c7fa440d8ed61d9c33f435383e20bfc99c40a787a2128405380e708320f741a9807f081a12f42828e4700924554256803b0c921904adc88431a7e3c5c89092cd2912113c29690252656178c2f28b030dc22c0225ec03b20461814812869d0a2656e442190231e2e4484465861100ba4494a44902b05fe07c43f19338897710dc2db44a1874a0f7402484190a6201fc25d8d3f0a0a455425686490c82157c5d084a08977408c308860520564d8c812401f803e1dd225bc01f1a5d128600f8d46893f007c9bd414d803e053224ec01f1825126e00f914482b3007c0ac4491803e44e2239c01f2fb9048e00f812288af007ca274451803e5252227c01f247d113600f940e887b007c8fd4437803e5422214c01f29c9109600f946a8843007c8a3441f803e470220ec01f0a0500b600f802c883310647fa44158d0e024c01d82e9082a538a20cc40d07a20d4c1ee8e4705c640a420c91550c5e4e6220cc2e3204600ec34380932b7210568ff8921108510361ee83531c8e10269f89026843b0ac416082c9067e0874998434987de)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x348c9e48e2f0f4216542c0461f89a610547384305814a01ec26983051cee4fc4872850509a60b8cb02884b238a39dc02484ad0abe4bcc32086490c5e12d435486af0d0a1e846f38deb259a4ba42ea81e5074a187c30690e10fbe480a182c6b3096a0c1490883a4860b436c28996051086448442682e3092a184430290e921c24f847a8805d016e522417f81f1060a3e9c0bb9534860b00ec0499265060a3f9a359c4d31ced0c162cc86b30e75060ebce87bc814b15fc76380a5096a059403d857f0d82060c282857f05ca1d240248cc1198a4bcc3179869060a3a3a052c57f014a3b1a2b6d81108dd02962b680a48d8315fc778456d89a612d40b2857f198233147098049060b034c23782a7864a085415340a580f602942bf81838ada3bba052c57f1dd60b942bf8513092a18447788e8f197e1a1c909809500122634428407b814a01ec81d8d511aaa0c1426981831c990c1625a84d31c9a4f74b7083a4830701241c1407b814a01ec79140a5814a12d40c1830509a60b8cbf485310ca6420c9f083a50c2e4d8c84446538c1a0e94c54922f19de3f140f892ff1f09186e30283a527c2420a182c3050c36461c02496d30705186e28282e309a600ec2988ca1193a047473a91cf1c5e0e0c00d861b1ce6169421492790d0a21fa30dc2e3096a18341d296f50e1617862ce9287229a4bfa1c1c5050a6212b425785650c82342a182c4d3096a0c149ee83830749100630990d88707184c3af861726c64372182ce710c2239e437d86111cf218149d58e72830701ec79680a500f612d40c1826b2c0a212c8e282e3009214142f48ce519c63d3c97984ad0c5e1924320855f0d5e4b3493b87a10baa604c7a6860d237a0e92135c4d31c45060e269960505c6212c42491c5111e45240a98e2327e212d47a58f4d1e9e18442968f530c261bec3f183a526461a747869253037616643d081830b8d054e3028f4a814b01ec052411d8d4634ec09940a5896a059405293dd0e9102962bf8e8e80f701ec05285e10c36047481d851302a64214b0286910dea0c8c4214153a106017425a90852c0a210c89094892ed24edc0f883a5191a3f1208ec07b014a178430d903b00f61784052861b0d8212d48418153074a144c34e96051086185c08e908882a7178403d80a50c361b04841852d0b4a017404a8513092a12d490e95431af235d434e96051096210c442912111960c8c1a980b729121b8c3f48301060a07c42fd857902a613049698fc503f609ac7c2804703be05dc09a80fd04be4fa4200966c84d7447401d86c90f7a03c4416826704d648b432983e5122224649868cbb0b420e0a360c05d20765814421912129124edc0f892151f89186e28293f10092473c97984ad0c36157c360850504e6437a360cd3b20ba378c7d2960505c64ba49f988430d823f9230dc505009212b42af92f3239e1b9c30d827320b5186e2828049095a157c97984b50c360e9403f82732c0a00ec42194172242376c7f185c925d1186e28982e70a0a4bcc320862f009212b48e796051096210c8e291210d521abca4486850f4207c430d85a50a5a0c8c1a997070bf600bc3f482348c37157c32086491bae376c97492cd03ca186a373c6e71aa235547bf92e929c60ba49f988430d823efa373c62f00ba02543648513092a0b9cb02803b1096210c44788852242232c14d80b729120c0418285e309821d8c5eb86e68d8344842e445e1814a01ec2bf8ec7096a05942bf8cc5198214e60f28d7c864714b402e9121119602dca4482ff03e21bb499b92da814b0294054c4d31c9902963a4807b09a63944269960510864484a44869d03e2604c73992150d8101ee05483230a72420482c804900ba02542898495096a1784b02803b108644844658dcf1ba6435c05b94890d3a534c29682ff03e20d4c2a587eb0fd243742bd86170bf60e942bc815308de130432786ed24ca3f8403d8267004609b4416911f01e248247d08675265a571a03dc69d05b248b401680a5081e01ec12f45e18a26017434e960510864484465981f016e52249db86fb05fe178c7f084c10c9e1bb427c85e0815302a419185390c0a40ec9f8905d1aa2017428994e31086448446580b729120bfc0f88d5520b614dc2a5c52d0df61f8c49d86eb0af6193c99a86028a6f1844830411d8fc60d4a054c605064614e4054811c89171a7459f411d8a26581430888432112420c3f1869d06a502a69f880a9023a0bfcc2c411d8c22437c2a290e6815302a417f91252fda2142054c4b50a26184c1d2861101526074b028843224252240f8805d016e0c1418088cb1096221401d852d1be237cc6f682e7012a1b2424a869d2eaa534c1a987e90af617ec2bc84c124ca3fa42cc81fb0e76228c7d486890d164cb432995c7122224649748537070502a628982e700ba58144258843108e21248e2912110be452405b8301060a02a2077d35b2d9502a6890805d012a125401d829b0df612d430983a50d3a5d54a6996cb1bb603bc0dd85990e763e8c0bb80a90a9a4cb42e387dd0f42121441340a98df60124ae384ad0c5e13bc35786ef0dda1e843f286690cd602a4245954081df1bec34e96cb1bb2376cbaa9489007612d47f185c90e9a05740bb97b11f46070c2a5854d023a04641c080ef1135152eae3989b0a964ba23a6c1f12d2d1cee2cc928701e2) (ReplayFast.packedGroup 6 0xbfc13f93b51cea4cf430890e684ff00ec04e88432242449417f805d082a184413f8e771cf21a7446f8e7304a2510471d427f87fa4cf48744065896a0e942c8807b066202cc16380df012261fc0328dd32ebe447a13bc4d300f603cc0e29081007609dc17082e904fe533ca0b88432242449417f90852d4e3f1213fc07b096a0e9413f96ab1ca109fe03d80f3038a615413bd081007612d404e8e511086448489282ff0aba4cf43089088838f077412f41c581e601ec0e384d30389088e9da90d8838b0cc4059822304ee09fc9da81c484ff035425a84151cee328437e8487074a185c3028e79248e39ca13bc0d51ce109ae9da8e7c8447088c9da8f4e84473d2c25a82230dfa388c1fe83a50c2e18147a992471e99088e20a8f5083a714bc15f82c506bd071e0e9807a8283035c189848106cd03ce0a084b5074a00ec03d80f305d2071c11193b5282e01742898fe5239e48547d281f1037a5052111d417210a5e747e241c780f603cc17482e1044609ac33184d3038d09ae37e8e492109088e03d814101e60ba411193b504d6134c2c5426b866201d4103422d8c6e5152111d76d21265f2479940f3828212d41d2803b00f603cc1119417276a3f1430b85ab05024222111c07f044604cc2f4826a84470cc411193f104ed088e13f908681e700ec25a83a5013a210c890807f01e608b42699769291207c411183571ce622f4221c6171cf10d5e37e912505fe1414163804922aa12b4bb186490abe4ba493b83570a5a1fa43774357aed200eca0b85c91fc5088e01d809d10864484a4481f12ed2505c269805d01e6141442591c5092a12d41ab8e77193e39d471d9231044638ba1abd1550c5e0d5c221846f0912185c87344898c2e5144874446fa2aa012428284ad0abe4ba43208649058e1c1c3da87df2fca17f4244847719fe5502221d0df28a24382116c505007612d41d2809d1086447403f822d08de14ec2698e23088639ca29dc4b500760274421911d08de141426991cf1c4638bc298947d082e38ea237c50501aa01248e7915519ca12b478286490c82185c2af92cd1ea64ba493b91a70f6a1f743cf8f4d28fa0ffc786422d8076027442591c5045a09de26985e6845b0cc403a80d522aa081c3958f5081e700ec04e884710be210c890884b238a16e40498495210a35d46bc86172112074c02e94172ed252247e2908303e248c445e8f85210e06f407941d389a609da0a0c14100f64ed4269807b02825aacbf44141828201ec198837b09a6074c11682e91cea378c147c0df058e0124baf846e845b134c0e9850500ba00ec24a809d10864484892948905fe08b414783fd1cf2182c1398e7287fb1bf4198837b058e0124bb18c7e851f00ec04e884b238a473c282828f193e39d471782231ced0a3e28292f3009218bc256855f051e0d5e6f194511bd50a3e324804901be44cc198837b08de4ba41fe81a0845b07c401d809d108644748e7850506620dec2468707267a5c8c64f8e751c5e088c73b88bd1ce64f5471d85ab039e4b4cb5685d5003604043cb9340844700ec04e884710be024c421829b1096471442685b9067a5b6c2ca87a10bbe17540d780f283a7134c02e85b90126125425a90852fd235d46bc82e929c6037c16397250122212c421884730ba3e140ae91c52242217ca4481f125a60a3c3de920b01e203cc97390870dfa2b5a0a0c07b09a60504bb582768283134c03d833106f6024c25a814101aa081c13b8ca105d2538c243884b108639dc8e2822282830cc41bd82071c4608b467282e929c601248aa884b18fe18bc8e294511ea102a61ab88bd03be03f4109858e814b436c30290e080f7133c2bf80a51d7e029403d905f028202940544141814a074c2cf853b0281167e20a905883a702940e980a88b27191c2ba41d38282029401d81d305d214ea0e9c09d1096471428281d28a774fc482e41d3a7e24bcc395905c8283029481d40f3aa765144b6d87870c6618e429d80f3257d029625a80a509a6581442191210282164c9098e51045a074c84086130c35074e17184d31ca2581442191212426144c25a822d1aea35e44258845238a024c24a85b90ca6420c2d293e108e60e9431a86172a765144b6d81d30f0e18cc31c821f1f8a167c41d4653896a18343058653074a422430fc4ef09f258c229dc53b2861164e0a0807b210d0c163d988228283029418282e32c0a210c89092131096471425a81410a0a164c02493f122aa12b431786490c82514469d8de31e9e4b3409290df0c1a182c1d2963121cd164e0a0960505c6210c89092131096471426980930446388c2c9869708e6191c73983bd0b03182c73c42238a0a125425a86872a765144b6d85950c5e1e84ac685d51942327471181251ce61834b6a83a5039e38ea0a0d6051086448490984b50b024fc40a090d927e2184c30283a51e9e4f8486f414180920b8c2899605108a210c89092131096211c42f892b111e4714049857f092a12d434384152a765144b6d92a90b2a1e1c31786330c724bccae384ef0a9a374c6e78f4b00c215b41d298df0c1a05040e9861f241208941118fa1284e048a2b6c06101a615b230fc2e30076024c0de80f3257e046402991ea8b0358144219121242621248a484d30c3e39c471185930c22181434b85070c8e39e473984af09561c04297804f0a9a)) (q (ReplayFast.packedGroup 6 0x172480d424380ca40644f28fd8807f019401f9078823b147c02e83d28123447c048405fae023caa00fc11d00be610c00f846e83970f448cd938a823b007c23786f50239051617e8c72823b0bd4b4d406383f20d2a00fc01f00c60ab408e81cb00ca4fc483b80651e7e019401e86910dea0f349f7922105fe551c421911d01320ce40a2844102d9051619c9121291207c437a81cf2b9e090c969980f028a0fec375876b0cba4b2c88f858486731bd427c955506711106aa38843224252240f8805d00ca162a1e6c2e118e50de628586bd06f2173a19cc6f50a161a4422786ed05a6515a156c065202e072c08e859f00ca3cfc02e85e7310e506208ec01f023a018a0e5c01f07d6018a00fc0650e1a007c31a80650d221bd40e586471a461f2c3dc94d32b1a157c6da9406803f16e400f8065055a399a196d4d326590ab6c52957880c70194031904e850345ac7de40638502017c02393f10c6a1bd4348803b05c65814421912109a64494a4482ff244207c4031817722da0cb44a982ad00462c8a196c4d300ba019430d42ada24252240f8912505fe017428f88cb0dea1a4429686ed2936193c32e87eb098224e42bc83cc80c744849f884d3291207c489282ff00ba147c465809900be1bd434880e7065a5c1c99c82ad0fd6018c9659428865b0174032832d202e4f6c85d432d9ffe506483d42ada24252240f8912505fe017428f88cb008e14b499c86ed0fd61974044893928410a0602f804700c210f437a86910a62554c328863500ca405c485861521821f8c3af405f80ca42e400fc065209e017c00f82ad0b2254644219121224a0bfc01c805d01261a44032849505020b8c39d8fc305e6198a156c06500be007c2c895191086211c42f805d03864ffc2ab8093092a0a0495f80f11fad0a0602f801f0b2254644219121224a0bfc348832c80bf0194827805f0b22019479f801f2a3221248a481c30dea1a4429881cb0a0e191c69193c90f4216542e3854d0955072e032907680bf219400f85912a32210c88e806527e2017c79581cb2e223f0a0e5c06527e20a047ff98770c1241ea02fc075003e1644a8c884710be210c0328b1727fe0b8c0e582ad0672155c88e80390386024c24a8cdd1e161664078894b261e4afc08d81190286110402f83812c790ce603284b50a624f8491781f118fa5d1a156c1cb00ca00e4a8c8843223a211c42f85571fae23c480b41cb80ca12d40e582812e01072e0e598772e01072eba38609202d067eb5d87450359007e31a801f055a11bc19c819f00ca2e740e582f50cc641ecbbe8fc28397143c37a869100ca14b41e89553083a190c2d68694833f143c37a80650396134471c85990372067a0e5c50f0d2212441a281cb088a214489282ff18120074a0144458a1e2304c368550868b01942688e6b0c12391219cc0651c5a13441a28f82855b007c23780450b221b1c0328045067262dc9f8805d0a3e0ab47e192551ffd0ab6032850f055a358c0cf42ad8a1e1a44296841d0b2a067e17a85570dea53ac9c587a10c5e111204bc2f3012e4e2c2d985b52335025e0e686de803f1bd43488065003e3b847a0850f0936190c83c8bdd007f1344734401f80ca067c31b846f0ca6007c79f850f0dea1a440328495093600fc3218e4f1f8640e402b809701e20adc156883f00f20584c4f8ffe855b00fc348801704ce0bd427f401f80ca007c2688e20803f627c03284d10dea1a4429895530a1e126c64a8e450c1239ac00f82ac8ca7143c37a869100ca3c0c716849b09a23e0c321c6471b3a150c321463780ca11bc02286c70a1e1bd43488bdd19b6337c78a86091e8614b41e8841d055b16b4329419f833e0ab40328f3f0a1e1bd434880650a62126caa985b30b6a18dc32186959ade194e8cd855a8c87191c69195b11b3918de287806509a232548cd9142855b019474682ad00ca384437a86911d6a185477484d11d8a1f1c691419f80ca18dc0cf8e8d0673011419c419f80ca067c75a98770c123b8a31bc281280a3a320cfc0cd033d18d603290b88c3742ec1288fd68bd3602ca678fb28bcf019485d45c980ba0194a0c982b1fb50f4e0f983d28b3f0194827459180ca3e5220cc6e10831162e85d9419276e405c9a18fd68aff06ec7b1454b8c2a405a244c489109514ee2138e628a2703ec01644d380ca3cfa244c88f1f69121e01081a488df019476f4415a9ae1bba054c17701510f36b4483b68733142c37b83cc835307341fc81a8872b1a5432143658d2e0cb21b0d19702721ba2196c2f32b7d0c6ebe682d51a410a06105952484ff477c8d2839484ef1174196426b873248620e2c0d7298d05962d280d725ea57242978a1527920c6cbd241418a0a073c2d594d90baa157c3da94d30e61019626984cf00c903ce177814080f70c541b2406580f60cc425a806502ca0dec2bf8ec71c2633141474065899e0192059c1f126210196079807b038a09dc03286130076134c05982e90e8209aa059c4d3066202cc02e8513013a39c442588431ba64fc416391c51256448446590d9224a5224bb4861705fe07c486b90dd0e0e152c86d94510d0e18bc979867d26162b52032c07b096a0e94032827f09a60b84174828106af4ed473a4281a7e20b1c06f972509020d8417f912510a22114a8c8fa484ff12d41d284d3007602744219121224a) (q (ReplayFast.packedGroup 6 0xa8477f8e051c0e40d403290b50f16039c7ad861321de1eb4848954709aa212c4218e85111e24ac8909505052243ea3d6c065216a14148e7879d1f5e3a14b02803b056e058402a96208f171e4485d8065216a40d470482a100fe047c29590910c2643bc3c58d1101d6540ca7c82d115bd1e463c890de8f3b4bcc63494828f2342ec3c884490f32039c3cd879d0f3d00264218009111e24ac562479fae7e420a3ced5050f922c3c77682e72c0a1e74a5f90e08f3b212c495888f108636047988ac5211d1e6e032974720e11e6608f90828f2f184c8454791a17611243c887971e9a3bb4b02884b1086223c495912121c237546ec82908f2f14143c288e326ca006403793cb09591e4603f878b01d601948528da50a5653e4688950305a20b9456f478b80fe1e143c4c505009212b42af92f30c9236ac6d2852b0f0f4a24a81478580ca4292224c58b21750a46173868706121494491835b227a475490994852c121b4c14895c300b211249c8477782c22ae23bac5290ee70144227476f90b20cf23b3c03d05ce5b3cadc47659a225f54295983e8eaf6294ad897d48ea7184c876474d8a4a518a3a4d8b90fda1e6c20e474581a61fccb20821531cd1cae18485210fae2c5c17196052ce60a544258843056a0acc447892b22420d0460686d5290a11843b186230caa08049c847279ab21c363fb981c812f0bcc04b470b89aa384a37cc843223a05b237bcabb24491b7e00f90be845b0bbc1164097839a025c36f46f585f25a62328cf5b0c0a3d5a1afc06506bd18d6018803d1c9d0cde56b8af3066e2b9a2d7c6350ca21ef47c6411d836a04722bdc5af0af50d1e10b83468ca7349c32945878fee161a0adc06f02b504fe3b4813e8a9718442a546eb8bb61d7a373c50b180508d63b6823486e336141b8434d8a4e0d32350c5ad28710c1634d8304855b1a8415640a7896a029a363c5151c6d1b0628b951e8d7b633493846b3808223c234ac50b25891a4604a8d608cc71d94896465d8a0a1c9a329c1eb172d0dc6b698370896f321c25b433d812a0cf224fc49f0461194631a81bb0f7a3d82321c3a5201918de821860b209118d676a8e9b03723a9a2f3d0b11dba41d49ff8f928b9f018cbc48f148b931724798900503e63f222e4c0631e2207d478345878c2e58bc305902c853b0a74306906282b7161c0ad444b99064bda01fc3a3007d0e665e78b91066e2eba0b4caf902d22bdc57a413988ba04e2182c5af2db1072e3b6961c828b0c149d28822827f1d448c0403f999e507c97b401f8d220e640a2803f003e04fc6c7839921320bf49d381cb2142181c84d443388620e7c225917f086510c6218842f079e45fa09fc3990a1e04fc01f82fd274e173c6d881ca807f1a4401f8399028b1bd40a244bd8f9a1cc201fc6a31a7600fc1cc82fd0397143c348852d083a16b437a9553039500fe1cc93a7007e39fc1cc82fd003e179c2e48663097917262f3839905fa007c33186050b91179e1cc93a70a1e04fc2e7c5290d221bd432d98668b931354838459fa0c2164630890588157012c28791d9301a02aa2c5d1f50c0a637a11dc23b0261144e22e94e887330e6400f909707323b7cc0c8399007e514c072851305c6413a289c6f505e62b7a250c8091729122e03694f9277e03aa228c2ff272d0e6601f801f08a20e6472d44518916142c3518d3b003e1a441cc86f52b02348c32387cb0f7212ac6cd94d329810e6624585290d4634ec34886f50cb636fc8cb86910dea554c285841d08a20b4c1cc448b807e122c2508e7089171284245803f0c0a14a432d8dbf0c2239cc3f18e788943144c2c584a109164c04c3582ff09aa3cb4bae8851108a581481d458ba8a6122a289d819091513fe3098eb6894312849b8986b0915128601f8e128917122c00f90a28917128400f86050c220ca424544d3a73a4f32250c01f09423b4c851801f007e396c3028f392c0a210c89085190c224acc17f848b8916429225ec4d520dd128601f9743003e411400f906d0d224eca1a5c055010500fea82803f069504ce60580c4807f541401f84a1074a1a8c69d801f0c2604cc851448b891642aa250d3dd007d126e85d8f3f31463f5a248c6131e9511bead29514888b002ca0a44418aca342a1fdc0470a2500fea82834b007e007c1d286f50d220bcc63983f98c26428a1e9c03b2f3e0a2c2a692aa807f4ec4a82803e879b0bfc0f89560807f0d2c01f801f27e241b43518d3b003e56ac0f297471b3634741c9c60b215500fe01f834a80f718bc25e403f803e01ec01f8ed2863f04dc92b82b10b0900fe03a801f2146007c79c90452c0a1844421924b063e429401f97911f9d00fe6cd86a31a7600fa03dc0df00f50d7e30590a48697007c84b4345a4e63f3219cd16b1e150c7e37b87c71b0d0bee1fc842c855b0bcc25040978b6a5dd201fc2f32a72025a00fc03f003e0beca39824380ca5f020e9c0f1033500fe237801f2882007c34886f9256a0be4331833106f6019425a83390486017c18f85312ece03541c9949b0cba074c00f86910df24ad417c866300ca00fc1a290768487007c198837b0df21a4428f805d048600ec2f488432242232ca449125055a07c417f852d12a61bb432784c10af217ec27985ad03950ce600f82f90cc60194b5597c083a71fac0e994ef06bd0ab6a44806300ca) (ReplayFast.packedGroup 6 0x5042c5817f07c21f663068e4687c3141407582e715be01fc97d884b111e18348e78d3f1a223dc40c08ab90f9257f40b18b0f0baa260c2078aec828305047798011028201940bf8e7921560b9c97d884b238a24acc0e8df31bde0f847a987cb21d20e460c3839087c337bc1f091d121d10506008817f02820194769855902a71814775414180ca05043dc85591cb5050603292fb1096223c0a991cf0ab2366c6cb8f8b2bfa117c96387db02821f647e798a11e711f6e97d884b111e0b9c15b833f05fe57f422f8d971b3614148e290a92a6e51443d0862f104e563425793950abe00740d047d98a0a14c43b941538c0a4bec425888f238a0b9c03290a31ba6373c15b833f05fe1f6460f81528fb3373c8e897e124ea436c32f821504221f0ea9b87a10d791ee63028e7082a702943e581528f171e24073879c8dd713bca414011802242f21c2d395085904f664183850279036606c86a480571f2401544bf890a481c25f46a58a121e7229fd48309de0124c1d84b0853718bc8aa4293b1260c820a6c04d2bea1e2a008c0110e1e00440bf83c50dd5004676f87b905ca00440bf814d0536141435282930a7d1a9697d884b12564714acd91d1186642fc1f0c52b1b4a3444a8197e10cb2193c036945130f218bc17f8cb5272e090214dc29b07c114fe97d843990864484425892b111e0e0a1f0d2fb10864484425892b111e0e0c9b2876d1866061c98182ff278a3cfa14dd2fb109624ac8e297e123a2193c14d90be870b44ac09a429b80da14ac29086872a6e61e436887a105fe1f545948827303905360a68e668527238c3db983682bf1a1c4ca921682131e84b57405783ca12143e4972104ca20ac1f0818480231ee40a6817f0212399c86091cf212e3b7c02b804f05ca024c01892fb1096210c4238885223a21046da8db121720adc2cb82852dce057485f94d3002218bc25784b122a613bc66c932c80230014143837f00225e0c7eb861b037650cc6ae8f3e821343043dc814d02fe399c0848edf212e4bec42388410a0a015c15b828502ba0794b1884850f92097c2d480510fea209a084c2e52172425c76f8057092a165c049803125f6212c421884710922134447965f053621048a4868b0d1236cc7ca82b7038614fc142815f02c60e1431c86a5120e171c8a995fd02120a4c21c882e870b058c0af82b70d121a2c97d884b110a223c0188005050e0e141348907105e454c21c95fc8f7305fc80b86090f72473c85c47b9829a03ac0c0901715721ec6b758e668ee31dc48f2890b06521ec23b8c69d23ca0ca44a1802300d234acb51922c829b0534125817f0dd6053437cc0492c0d022603080d3011105363b88669029a3b7a334c25b31161be489586292e6213bc33492f28df30124a4184b109de19a490243839b5e36cc79f8291217d096e03386770ce26344979414d8ee25414172814d070618a4b9884ef25e61e74317866b3116096c01d95b910964714a2886af2e3e43521c1c771070605340248c830f7205dc89591030076520c258854709de60ec12782552b72069c37c47b98ee254141c1804930960ac43cc473581263d1c39a96048f333cfcb3990be8ee31dc476f44df85fe07c426f477182fe05341c18f3f212e581402e88432242484c8929489276e42fc17f81f11fae137e34e8042884707c4021438385ca05340248075094605fc069806101160e0c8aa867708450e0e67793dd183a0b9485c8edf212e42fc7ca859701265b9c4219328829b012403a84a305ca1e648e791550706039c211867730b6023c1f0814c87071e64172862b07050a366a4828d01190e0e8aa862f239e01246da90171dbe3e541c181bd129a1a1c85f442395be2c3426f88d708451cd629093ce88471dc49fc873515d2108c587479982fe1bae375901684eb44acae3417fa0b6437c3e1817f04ea1e6496c879e8f3342ec3e187990f3e1ee43cd47998f321f0e85d817f04ea019485290e30ab31414abd9631090a5c8c688417fa1be15640bf90bb0f3e1f0c3c2455982fe1e62224cc830ab105fe0bf8275217611243c291090c5e44543df87b78cb614a4c3293648893624c3c28321809a57d488491152b3619040c4823482ff437c190879f0f6e42ec190827508923d3477687cb05ce438432d852911c64d94aa78d4300a630cc0c3839126060bfcabf817f0efa5f12224c52b00da474477690e10d0e0b9c86b8e7300624bec15b91ff1096210c8a985c3238a045417f939713b50c8686f90bb04ea1edc22483210f731ee47a647cb86b60ac43e547b9aa0a1ee23e5c30905ce248c317867d0c9e168c493892d108a216491b4321823e034ca7c91c71b4a360c19283212df9112660e950508921ee687083091dda5814491835b109618bc158892b111219f2224c67b1ea90a86765811f1d2509d682d90df21761edc224827505421ee4074879f0a1a459488491150b9618bc97687be8f731ee43e1d5051e9a43846ea87af21051ee63e195050a1a4bcc31787b88f870b8457847bf85ca1ee67a68dd5004a43823dbc78521751ebe172863b00491e4618485a284eb0a8485d811f0f22420c03f82750f0a36942958d11222a540c2af92888f23047c3c890828f5b011406695168f2342ec150807f0f0a1e2e2959115221201b426486592b3608d4c5681888543416c85d879121f2)))) (q (q (ReplayFast.packedGroup 6 0x3f487342a59026541487240fda5b2145440995051dde439407e9605061213bc4258843240a24ac890864f290a179436b40fda5b23bbc87282e32c0a0c244258843111e44841a0948527d6117c0f88fe5258e5e4ca6c403f823e021c07e8237014a00fc04380fd054a019428684bf0bba0d8426a8cad0f5e3a221b0c5290cb61a741b045dd89aa399225fc011014a00fc286957d090a58c496385a72bda15ca24fd67d1ea10eae0229607014903f6052810d007f05fc043803f01fa13543ec40fd810e047c01f817f01fa0cde3068f1681fb021c01f817f2d6218341d287cb2a0a40a201fc03f010e047c07e823789aa388a07ec03f010e047c74782e5007a0274032884b238a3ce4b3e95051ea102163e590e8807f021c0bf811f014a00fcc2480fd010a079424282612e420994118957331620cda07ed84919f6015c042c4d51cf100fe03a83ab0b9e0b9403285150bba12143e48981104e55ec01581e501fa256c21696f307de4e540429193007e3b4c7e792ff1f150216567825f010a08da07ed57d00561d2c24287c91302209cabd81e5008e05dc07e825f23261174b24849f2a8209bc15886710e6252b4b9884bf061242a22eec065012a14540ff85df1f9e523ca828fe6875701d41d585cf80ca492c77994bf21d10eaeb5481cf0b56573c4da87c9090a00acc6683ab0a6b256c39a43ab808e05dc07d952323a65502152c2a51125021e85e83ab010e02940bf811f054a14d411485cf159d14d608f82a50937485424d81512c05126e1178ca93162126a043c17f023e02941d580871e92408429a810d1dd114d631d82e510ee248c850950521a9021e3f7810d010d126e22c8336810f047c04381d90935021e08f808709373b7c24d9016810f0e3408f85ab010e019c29a92152c06006c94e4535808e45a4a3b8c10810f0b941c6811f0a6a15342d585dd242a33e489a87c907ea580cbc383c900360084ad18a9f010d17768b494772d8e08ba29ac63b29160af445f8eb50a6a3b421d5d0c1023e3cfc05285eb02fe190c2868e6700aa5d0c3ba85dd2e8901ce1d583a900e610f2321c17f0bd6004476f82e7007a027442191211cce19a49e282ff0c8519a602a85dd8d0e1dbc18485dd2bb5190eac09305217d17ae86080a525b23b7c01e82e5290104c696c8ede814b029486c817f0c0a42f4052c011014a04c4840428780ca41b2134d41f09910296052813104d2135473842698262047c052815f80ca428ca828f4b1b9a1ebc86d413190360296008907721721fbc0af871702fe0294152811f0a46165c40c803700aa1dbc3348d331a6e407c32182e50c760adc34e85290cb64c0c37482ff26ca1f5405b857910a2215c429885511022304447884111f20a1c2a8833b050a17ac1348201026119a60fc8b9d0cd1190e26886429033391417281f905e22e741148ac88edf124c3b7934a8e2f1c5c3f7c11f1e7d1c5e0af80a52e8607841788b9d023e33c40bf8597012a148ca47863b217e36d47eb869d0cb614a40ff886d11c60e8c8cb8f9500324be4224c4c52a9e11220afc01102be41da31ac1771f29186e42880b882bf05fc08f80a502be0bc45ce82290b9e0b945f7415f8d9e02960af817f014a1fba0afc15f1dbd0d163b7921282bf42e40af80a502fe0d1484b82e7023e3cfc02e93db202d0d160af817f0b2e0b9caa3884922920294249811f0126210c42687170c6a1a1442388c310320d141739547023e210c890803d1e7e0a5402e948905fe07c4021861a868b3cdc7c4948b2f220d1240cc15f014a5d0a38bc5972cbe4a5c472415f802241da052c15f014a004438b811f103220745668cc71d2262fc01295051df12076052881b8c0a05fa40cc71702be02940bf82e72a8e212c4218605111e24ac890811f2a0a205e7a590db1b9a3744148473587ea10b20afc0a502fe057c38bc17f00220294302908082bf13543dc40a5814a00440bf815f023e541438b8e8d1dc2615c7734717823e124c17295471096210c8e287170b2e1cd42918691217d1c5eb3e90c682bf3b1483c85972c0a210c0af8f2b0a461a44a82907e82bf3b14b0288430126541483f815f01a618247ff463583864ffc2ab9368814b00440bf9077023e3b7c31a95b91096210c447892b2242399c79f83830a4661f495940118e2e0294008881380ca429a408cc351e9d203e387858a8e2f0294008817f0e2e203630690268e2f1c5c052855921cd1ff6302860d205d0d2e018834a8e2f0044052817f0c0a4362070c71701c11fe603290a28fdf0194b8d466984522b3a052c0a5078a00442c5870f014905062dc858a814b0294008817f0fb602940a080670fde039c9c0853f8a7e31a433447ef8022029403f81410f1205fc00880a50c0a183481147e19f16428c6768fce8cd344ac33492f2814b05fc00881410fc202943f2c0651da51f860528c1d0c0a32fc7478eeb05ca14148aa94830c5e1edc39cc0251de119a627784c6814b029403282e70c0a42ac85196050a0a212c8e291550c5e514439c90a887c301947c540a580924d7430280a50a0a455425686490cd2157c8de802b1be635f2052cc1d1b9a3d2c6e896051096210c447892b22420a44a8280a4828300440a083e11c2603ac2c58eb7239e06043bb8e9e87c300440a0817f0fb60f84306902a8fb718341d243e18022) (q (ReplayFast.packedGroup 6 0x12fe343983888df3e747c48f03066a3e0a160d06121a642847748f491fbe0b9c24a809300724ca402e8843224209f6a6b873a82ab015c9d8815527e2015a0ccc065215105560aa805703321a8c69d81e5198a3474779419982aa3bb40aa8153033108063e296ae83333b7c0aac05702aa066410086a31a76102c043420180ae1a8c0aa8d3b0332102c032906d02aa015c0cc820100ca1a8c69d840b1b3609f4855420180ca1a8c69d82c100ca1a8c69d840b040242aa205c06101a63694b7f42c180c2034c6ed96ff214908060698cef0ade2bf4032806101a61a8c69d84a5160a181485182e30a56471cbf08adf3022084432f86bb0d79066602b86a31a760664285820120c21f14b5786b903be0b0481f8f1f1f7246a47bc42c18d4634ec35c81af20b6142c3e296af2a2a210c791920b1f7d08060aa80570d4634ec0cc82011af609f4844420180ae1a8c69d82011bb609f4871420180ae145458b849300ca024c00f82c11ea643a46f8830905c65814b39884b10860ad4159888f125644841a094850876177c2f282010a7d0b063518d3b03ca1ae2104c5191eb1066602b819920b640ec01e86a31a76355482c8f23012e613c7df419982aa015c00f82330412420c0328b1721ae37647a690e10a320c2417196052ce6212c42182b50566223c4959121223a0d04a42913d0876002c02c805b114e258443d8919040a16640dd983903321a34b1486550dad083603290a51e9a0834870420982aa015c00f82090d4634ec3028f4b1ba63e8417193f3012e3f82104c177008e019410486051e96428c106d6730562612a104c177008e01946f58f512152436cc2596050582210cbc88fe7309a5e0c106820931310556827815500ae43043e298cd1b6209f60f28d1c82ab42ec83b815500ae430403080d3003e42e485f859704fa3f5c6778f9505c6165c24992ff0b3607c434280c509de102a13ec20b309a62a47ca84ef09f6102c170827c8817155c0e1803d0142468c424862f22924e3a0aac0572182413c0aa8f3f0f8a633420590bb0612142c3e296af097e3f5a205c50b0f8a5abc00f90cd20fe37147ee8d1d035e11ba0aac6df1e7e42ec184840b02a912feb02912327d5055685c8fd705c60552205cdb51b62025a13ec7c718dd080e01e8b1709fa080c7d790ef1eb6581425f81c30aae4ffc421884704fa448442f840a8407124c28b80932c0a12fc4258843056a0acc302892b224237f47ab913d290a0c2402c82030bbe179429fc8a711461b5c48c8bfe89fb43d430290fa897f59cc328445d8dae1b544508623122a19521eacf471fba431cbc890cc846340e49098f2a82ff528404f405782fe002402b8231209d0aa645f948a80af015c387800907aa40ec72684d5209d021e4ce903a80af05fc004808700ae08c63068ff480af11741ea800906f641841548057023e156481d4057805655f43a587c9090a209c4c081e501ca08c402b82612e425aa45ac8f5d0efa15843fa938d283e50948be42a9810e05fc00482a888bb021c004813287ab05fc043800920c20dec15483d5090a1f2441389810c3e00acabe813300ce079422e849b91d6131a22ec17704be117464c81570c510f5624287c9130214e21ccd38100ce14fa154c60520b106163b584ca8267019482240a580ca4114a8294bf20bd021e004904e807f0aa4aa34011aa0a417a004c011007e421401f801102fe002407f808680a305847c24009814a04ccb868087014a04cc2868009007e004403280511cae3cd483a82e5030901463e48485104e1434b1881e305e201449ca955086c330d479642299e5230d48394185856e0d84af99094826700fc0088ec702fe0044052803f0012021c0c2822901d61f6c295806d238e0e6409981572b350e660bf8011007e00240438185014a0b9c11480eb132a33ec3b897ad0c1a40241d286c704cb193cbf0422981d6126c1144185810e00fc0528011030a5be48448ec70f92121441398cd005655f43a5957b03ca0e649ca842d1a92256c1ea825f04ca15848e480bf2f4d0e6603287c9104e63343a5853106521a743ee86ed0ce20e643de8f8520da1584b8c4185810e002401f80a5002205fc07281850462395c7678fcb1e6a599c97d423183ca1f2424282612e42209c22e8230830b039428a81851cae3b3c79a92fb10864484a3c9214830b16ac0f295cf090a00ac132877d19f606121f3c88f1256448414843ab9b4a35aa1c2c2e72961062e79681478f96421a004c0a5001213f40048087007e0294008817f01fe034c4c9899527ba5be40c58ecf1f964254b02859d028d062e0f287c9090a00ac8ba882712b60e12004c3ab001103fe30690008013021c01f80a50b7200440bf82e5001201fc0738adf0452062c2d581d925de48541fa960315da040407f822f076210d422c83e724c6068445896010e662564b2a8b0e845308a42e48ace8013019428a8535001212fc7678fcb1e6a4254b02859d0d22210a25fc1e52afa1f242428827272a10b46a4825f08ba59243fa85a92c6213bc314906c801314d417285152d4a12fc6c48ecf1e6a4254b0280092a4114d6032950520d912fe2d581e50f92121401595110a6903f696c8ec501a60794242917504c23e0c0f8820b25fe3f0a043c01120ee00fe008803f2b4200fc358817f00220294043803f101a) (ReplayFast.packedGroup 6 0x436a1a9c0670a4e072c02495050f96341402f8fac8277149c902864f06a65464425892b2a0a1e442938067098e160c2c492050092379c03e84850a9204ec23e4353aa0a1f2c7d3429b80ca0d4c14d83851096210c447892b224201946cc8d9521460a442e4429b9f1a14141df8f910536248a1dfc52d0ee50d4e17380651f1654644258843111e24ac8908d991b2a042c148807d215224dc1a942cfa242019403e8d1305223f5208dc59901e24df498785c70232046c23683bf115a219ca85418b80560554167818b1a76439c40980670a4e072c86c85a52c1a18a426485890b06173a0c5c02b02aa4f840c58065038e3bcc7a995050109062e0aa802b03163b1c9f085e59d1e1f9465f95050aff1ebc778418b805601940aa82cf0afe062c83645cf8cbe19642f2457f85ce4f84aa3884b238a15fc2d285cf0a4e58342f5852700ce4f8467186292a0a13242c48f510cbe1f0a2f5c5a50a4e583403381cb098e13242c485832a0a1f2c32f86591bce179623c86bd0bbb4b1caf445cf85ce551c421912100ca5c043e585c9a1520f3629687e3117a1a741e686ee8aff1fe4a828f4b0a7f1f2c86d42cf805605541678d3b21ce121440980670a4e131c29f84c8859f00ac0aa93e1059e3bcc0328075249602147a942cf82aa02a40158485059e1f942938cc10c52481429fc5890b06197c23ec65908dd0b3e242815500564f84167847d0317149c03384852e464f846bb9205098e062c3308583240e4c7a23ec2cf0a4e0b9caa3884b1086223c49591210c52541490285890b06197c32c846f06da31c467182911bcd11beb9188fc859f019483680651f1618ec9ff42a3841e5a5a054c02b02aa02a48308177090a077412f821904265c8c6a8846f026502a60bb802b02aa4f84054978b059e019415190b121e63bec7ab806731160ac41ad88e321e90a8e87381dd140605dc22280670a4e4814c4581cb098e0a8c2c484711de64f847a982e703ba45ac0bb853f04bd11c623e8471076d14fe28c81f100063fa2222c06521550b3e167806502ee0774242825f0432084cb91978b140611bc85142cf82ee0774242825f0432084cb918a03059e11bc40942cf82ee0774242825f0432084c0f89723140645ac9f0846f00ca3b4c03282e7059d0d4e03285191f9e000e0dd95a9000611120e3d1dd20e902a605490e7005602a484480750b9d02a6015815506a6071c05484852e4605dc0ee825f0a7e01946db8ec2815302a4242972302ee077412f853f8432280c109846e815301949f080a9094f5c0479440a985ce05dc0ee848504be07c403285192a4224ac85180a90f92209c3ea91d509375d2c839435382aa00ac1a981c782ee0774242825f04325c8c50181c710250d4e0aa817703ba121412f821904265c8c501802b06a61f94237c52719310d4e0aa817703ba121412f82192e46280c0e382e7005605dc0aa81dd090a097c0f8806522d64f84167cfcf037656a4001800b1e720a0628c9414846301947848d0f1f823f4c3d78fd480571b3c015904e82ff18a41679204805700ac76f407b8cb2286a015c02b02aa56ac03d802b02aa05fc86481bb0bc905fe9f887c7090a209c3f381af129e63340bf92650f7a08c40e3c52702ee097c1098c9882ff4f84932801f0f7a05fc17181c6846315fc7cb41c78b9206ec0e3907882ff431c0dd846e80f700ac0aa95ab218200ac9f8817f02aa00ac03d90b927c2007c3e398cd090a209c93285270fbe1a8c1188f831a76177417981f10d7e5a3c2fd8583233508c63e38281305e232203dc43f27c2007c01d96051086211c89088c3046201ec253417f82aa00ac3e38485104e4f840bb81dd04be07c42fa85f70c52425c79f82e302fd0b3e2c485830cb2197c23c82cf04910a067ca855720ed071e84c83351e81040e0e181bb05023df2015c02b209d01f6b3b820f02065a5a015c02b1dbd017e282865d095900ae86090bd02aa4f8479f815500fa017c0e380670a4e072c1a990bf06b60ac493287bd09fa33f47cb957d0056197424d44fd808e05dcc25446f9fba45ac7ce41c7a7c2071c79f4439839a09820e3c353038606ec9328f631fba05dc491835b0562622c31d8fc280bf4f840e3926508723d04642850500bd10e624282e727c210e40d787bd09fa1f2464288270a0a1f54237817704be07c429f852523aa24aca90453f85ce52d483f44fda18e188c84c4439890a0b9c04f83390c4605fc86381f10b4a187cabe81e504be33fc2fd435385ce4f8421c809e8673210c890884b1256223c1a941c7a7c213f40e381c303760ce478144fd890a071c0dd92651fba188c7e641c7a7c24994173809f090a17ac29f84fd03e205dc0e34231a0fe08c48354353a13e36346c882908153011c054407d82aa541485e835300fa425a1a9d3e11e7d01f63f1851f0d3a0d4c03e462386121a1c02e92132bb621443ea891d1a62209a2f2d2651fbd13f62f2827d2a32210c89084fd0bd7212c49591c51086024ca9b87a1104e1f548ea8f3710f23c2a13ec0390126434484f8f471fba0b9c05084950a3e166413e8bbf108517967b18f9d1f123c0c7cd8599092a0d122eed5191086448488e937d1fba521478545c99fba3f3478583351f8514fe84f817f1e8d13f67a29213213909f69948843224200e4049909f1e8e3f7424a805d04f9))) (q (ReplayFast.packedGroup 6 0x5dc023817f025b13f433792050a4e04b20bfc17f1025062e01580d900ca01d437d8611249505fe171818a828f019408590ae825b181410640d98d9e41dc06c812d27c21c32096cedf05c63cfc0bf802b01b200bc0a3812d09fa15bc21f82bd0c5e103438685270c5248142c4866d0cbe11c41798c2b10163092096c0672a8e212c4478843056219bc19f973107aa160c2c4812c828f007c0a343d5803e0bfc184836507a905fe85c82e301b242f43d2817e81b3036483b42b590960f9c42140d98056036415a811e81b33b7c171802b01b2059c15ac7012181059eaa388432242212c495888f070642f206cc6fb2181016e0e1943e8057036402d802b0e4e149c22b816700561fdc2cf904f02cf059c9f8805a82cf036402d802b0e4e149c22b805b276200ac15a80d900b61c9c00f845b02ce4f840db86111e9506de29383090a2e0b8c0db960488b7184486d42b581b2016c01587270a4e115c02d93b10056016c39393e11e7e3b7c23683090a4a0364015805b003e1c9c9f08527240a197c32786290b12019c0e587f7056a36e423882e32c0a0bcc613884b184624acb0786d7073e116c4008c31226e30ba15ac46d01b2016c015872700ce4f8403a90770a4a1c9c2c48527039612d458b801f1b6236cc3cc847105c60ad415982f3012e309c7eb846109ba000cc1a88d088db1b7c02d40d981b204cc06c904e8877019479c43238f761b0a06cc05b00561c9cad580d9005605b603286112145036602d802b0e4e007c9f080d91e7e051e85f8edf2c0a210c8909213212d03669d8805a81131a5c179940c80b7022482e808900b600ac0b68147183a03641918eee86ab184486c43538c22182c875416d828e02244094147a17a022602d824b01123afc02d816d0a0a02240a392f30c5e0ba4a8294e310964714a28905e828f051c044813282db051c04485910055051e827808980b602240a3816d06a60b9428292f30c5e3074a828cbf0e723a3a1a9c1470fca02220b6c147011200ac0b3c6111dd5051e044802b00b60b9c02496050c22182c42591c5028e14140b38067183a4bcc317950528a2017c3df41678a0a3684b02884b238a019417394510d521a141af84292151051e308806521463074a82960510864484425892b111e184440b40899dbe051c015805b02ce012428284ad22aa1d543178039020a1fdc6d88db503ca05b460e80d300c24f8404491f1212e33fc04590bb217e1d1433587d718ca12e4631416d9b6a36c42af8f3f2b72248c4258843217e4714890911d24ee4a54adb816c828f051c85c4167828e016c85c91cf1f29051e0a3802b05ca016c76f8155810a4ca42a6884b2b8e4714317936e828f18d47ca805b005616e43fb823303ba05540a384b51dbe128c03a8fd709b206ec46c81671659051e01582e50b7207743fb805b02aa3b7c02480890f4a3cfc84b8fd70a3e06ec0018be7173e07c429d405b8d9e051c82e81472076051c75f805b014a051e0a3805b00563bbc84288132a520c8e7a785192a0a182c87290df05c658141848527036f212c902888f1256193c1a088030dad051e0db8ec7036e016c015814706463cb49f097d10815051e1439505028d0c8e0328f2927c2182c83841b780b654a40db85e4863f32fc2bf41b7aa52016c01586110536541417395471096471424f82e7036e14fa14dc06505ce428c0dbc1e5007d05fe31d9118810b070c3d2932906aa2124275973280b7413c36790bd00b641dca948f3e80b73b7c01582e7010a1e940db829b20f235b46b88f832962212c421888f12564484148907f22421a7402d8fc302fe5414835405b83ca499402d852320f50a6e3d290b9040b0794173803e82db016c0b641b7836e41da0bfd1210162147c0bf41b785ce05dc0ee818baa8e211c461884b110a011ca45854d063d016e2d5805b242905fea4483232ab90216042907682ab45acc0e40858c761d9a01fc63b007d016e0f883f501720bfc1e4402b8d9e00ac0aa808500b64fc4054cef3003e11149f08f530a4e41842ed92050c9e43a484483090a322c5c6f882e32c0a59cc4258843056a223c495912106821b5c3699485227a10ec3478ac080b7016c01580850d4634ec0aa80a90265016e04293f102aa02143518d3b00b602a60338527039605fa02dc02b00ca3b4c015808502aa062c032801f27c2126c25380650bb608cc836830900ca01d401e8b171b323e2c171960522a6212c421884710920ad44479121223a217c8a48341227a521421d805900b621ec47f82050c3a06dc054418b8056055404293e1008e05dc032801f0936129c085c3092c0a454c42182b122420234029913c8153155c08d4085810a417404280a90056055475f90610266149c0c5810b2c1a149c03384c70b12072c9028d51077d062e0c5905f297e40ea0c5c1330d920042042c0a9005605540c580851a76204c873852700ce131c2c492050216072cb0683be810b00ac0c580a902aa02143f28ef30216149cb068067098e162490281cb19820efa042c02b031602a40aa93e1010a3d4c0aa802b0152062c042813b0a4e481403381cb098e1624085960d27c2338c1df413b80ca4f8479c4085827602140328e588277012414d80670a4e4814327813b06a60e14425892b2a0a1e4402f43bf8cbe4b2c88f988a80bf149c0e58de700be) (q (ReplayFast.packedGroup 6 0x774043825f03e23ce4b02884b1256223c42180490a32204c001810b1a5a0b3a0b3c20d014a00ac37d806502aa05b4858415580ca062a052c0a5041a425a052c05927e2024c14d93e1049600ac101816702aa059c02c93f105364f84106802b2c0a210c8909213014a1c248638f9d00fa070c13e40a580b24fc40b396051086448489282ff108e217c88e884b238a00ec02e824b04061254049829b009202948628f9724ca1ef47ec80f11062099c91683e5261a13ac354862f21fa4afa052c02b0df601649f890bd27c2083402c93f1049601240b5862f25e612c427a854d24ca02940428f9482d74dbc354868524ca02920b3c29b27c23cfc14d816b03ba05dc02c93f1009200ac017870902ce121412f821304324b2caa085852a4505ae015829b0a5a07740bb8059009200bc6da857b02d6192433a8585026e158c254872482d7016402484b10ac64bcc27a802b053614b428f805d27e2092c101802f02d60ac433795f105fe1bcc3f4832c82d707740bb8049241216140b595230cca55020aacf451e82055478186fb00fa4ca47a38f0b10f2210a14dc20d05360a9e032971c85370834153802b00b20a6c9f8824b05663af47728ed11dc23b8c7468ee7092a165c1a242b3805601649f882a70536083404982b320864154828905720a61a1c01d82e92cbe54f214dc049005e034c030829a856701649f882a7041a0acc79f9605108628144219121109624ac447838321a10ace84e8f37067258120b3c75d1b8e370c6358166854f00ac37d981c82ab3c0c7a28f4102aa3d22151c1cd05e65ae214dccef011619d497984b109de03842b6420d80b24fc4a828059009200ac0178709028e622c0ba820d0ed6199c1df92f3096213bc27986292c1a44aa106c067240a5cc440f86ea8413149c21241478cde19d490284ef25e504c615a8384814b0b047cf408780ca051a02cc2090d9e0294106802b056601640438130841b0164052813100561c042cf403f85d200fa052c13100b23afc052905c8413016481d42058a2e3c9a098c059209d03f628a820880b304c4015802f0816081403280fd02620a9c0698059005600bc2ba82f30cea33340478d9b223d081607e8131054e034c02c802b005e15d41798675199a023c6da911e81fb04c4069806123ca00ac01795290e12102c143805925b254a45a093e101fa41ea098c02b00b24b641028131041a0a6c159802b00b24b641028131041a0a6c033802f0e12079430f957d090a1f240e58629240a1504336866f0cbe209427e85730eb210b41f79395223e17d412f429b80ca3b0c79490731aca35a46b5829b05450836098820500b200ac15e820d067e1c0494792d91de6182c776433f80b2081409882bd041a4b6414d80651971083696c820d1d1d0af602c802b057a0acc15e813100ca081402c802b0e0256ac14d83931b450af6098820500b200ac384833f0c3e55f424287c9240a1534327866d104a1f541719605057a212c31d892b21ca3d3c28b83090dad0cfe01e82e3013a211c461957d0a9a522cac24131840a016496c802b026235b46b88ec51e5641fc15182b31ae60a6a151d08502cf0ad4b02413180b204c40158059040a059c15182b38fa207942ba86750c8a199c27e9731240a45bcbeb42a39e7e00ac02c820502ce1c04ad5829b1b8e37043958dca82cf4b641018166853756ac29984b6840b081429a9077040b54141028065003e429c02c92d90b720a6c6db420580b2007c85e92d9040a3b7a101c2e505c63b9206ccd950f5d02a6032906e80b31b3c06c802b005e0164054820300ca102c837420380b200ac017840b01b2016405493e100ca1814838412d80ca41c2054c059005600bc20580d90ff20164015802f081603640158059023e4f8438080650c0a184485a405980b2420402c8ec700b23cb401580d9025a1c0430880a9303904b60968059210a00ec173809d036f212c421888f125644846ba8d790522421a096c02b00b2036403295050df6184483a405984063bac1018f4b01b200ac19f870105460194101812d0ff201640db90da80b32c5c1c582e30612146403295471096210c305888f125644846fc91530682582489e82b308c2200c02c845c8717182c876433f8546080c7a5803d1ba2373486c823121b50a8e06c806504065414851420384060364151802b0e020c7e3088ef28547080c06c85e51ddd083618f8eee840700ac106870101b20194308812d803e04b406c80a90405083606c803d0926083415195051e9e3d44173809d1096210c8e281148547083421d80d884630b9c15a809c841b0364015812d005e083403395050e12121411893ff2a32155c302862f108e217cb45856f0546149c31481cb240a160c2c4866d0cbe196490388250fbe1f9c39883b707161d6a151d0e121be376415a4231aa0a3e94a5f8fa6841b00f4032807505c61844aa38843108e2124302911d10be452410686fb067e070c2ab879b07aa08c415185d92ced0f562ab81c3007a046a19fc0651f2252fc7c7420d8bce18ec85b417fa2465212096c0d900ca04b40ee802b214605dc023817e828f051c79d412d83ba05dc02380d9005604b43f2817f80ce13f433792052e62149ca658c83103e04da096c0d900ca00ac0bf801f0e02062c0bb80470259062e30890aa82ff077406c818b0056) (ReplayFast.packedGroup 6 0x55474786110a2e1a1c110860500aa12041bd80351dda149c9328d431de61c1c755810f02e2576c42888570faa0f7449588291476168c3be83110c9e09a2087d2650e0e3aac2cc8cbf1986149c6a185170d0e18141758055090208cc25a837b05fe0c2c18688ed05620b1415f82b3107a01e408780b510a221bc1ee937d13e23a7c10c8213009e475a087c15d05fe49947558cbf1986015411984b503e207ec12f81af03ba3a7c0788163021e11ac5348c5710e216242c1869f08dd0ace185851722425b4405a849914d207ec234846b11720f1c4898aa10caa19c454b415582aa00c4049868705d2538c8ff861110863d4c1758707145616eca9d415580aa00c434384810a2e16e417489630c2247fca5b884b109a170c2df85bb0f421e9c3d186331256505419e92a903e2055429382b30e0e20ac4ed8a770ef246f42a185410bf50ace24b8481046637b4159415582aa6072159c2eb05650b6e11085b906f60cb4777837b0b720cb424082330a2e024c0188f4f00aa181419f82eb0c2237746f090e71fca1c1c2cc81bb30625054421884703e207ec890911d10824acc17f830b068a23b40ee82b11f4a01e4987816307ca11ac16d8a69177d0cfe2dc832d24ca437a196c7030a0e5f54bf798a50c8e0be407080192726611c9eb42c18376070c7b442218442157403293511da50886110811885670fb450f422180ca00c404986870a2e0ba44b1861123fe210c2dd90ab1146055638382eb145504669da881280f701ec0aa8119059d055603d91d100f604641d2860d0c22019485283a72155046613592f1033101ee04b82b304420b040aa8de51de20cb402a851906f6538c42188470c22448442090e9256602d4246870703e20cfc1ae90e905fe01948548deb00f63f9c2cc82e9250e0f9407881c3020a149c383848d29c621248a4884710be212c8e280310b720d943d085bf104e20ac08c87e70efa256c0ae8077283e10ac13184c706a251c460c4365814a47fc00e93f680f7149c38385b12a5a58342ff85890b0644043ef92e90d0601ec33e435d806218440f88de900aa3e9c8b58fe7037607ec0ee83458466097c0ae807907862f3a19fc51900aa538c4219121016a07c495982ff00624384128820d1fcd0cb69da90e482ab0dec00f81550636204a0aac33f0062019402a851906f60c6c0aa82e9244a210c89092b3016a0bfc0f8832d214a094419cd4411f9d0c6e19c831a867f0acc19f837b0fca0c6e2948d4306350cfe03282b306f63b4c19cc6fd0a5a4d9432d8d430b12160c0c386e9232e1fa488092e90cf90cb637f80ee85833d441bd82c086371bf418e83908583019430882c11e71088611082cf8c2640a2160cce5063a3d4a15ec6131e2d0ace9a8837b0c2640a4309824b07490a8e00f8f4e8497442432091150a124d943db83d10469025e728824b012e48349408b9d01ba1c449a782f703c25b2400c801d29ce13bc27a90850d0e145c03282b30546015416c82ff02e2215c49586d30c9e132483642b38d0e145c4ba8f2d00aa0b6417f817110a20f747e242a39e0e06e4780429bae2a132213ec59730f5092e84380970e36421c110c61328a60e9204bc0971d8d083627885010085056e177890c812f39441bd820d0442184c12590010e061204796815b3062184404b87c705463f1204bcd8b012e3f2a0adc05509021c0c17c851700ca210c423912110825d7405a861105fe07c41b182b1050a0574bbc965b121a009c00e83f720da0b146bd908923ae52e40ad919a84ab0bfc1b2424ba002421401880930d0e0ba4a7191ff1086170c2dd953b05d628ac4bf89c306ba09544fd8077134d0886032906d28a6421a106c61320024bc4ac04203a626210a0bbc2f30d2e13920b6cc8705e61a5c1b283f505ba009c136826f065e5a7c1d8839f08b21c64b8584f30f9a5e8c362416bacfa46eca42416781e201040da855110da08f48b8413b8fee042e37d8056820723d4a4540a180c2087c18d83fa810f149c1108628805700ac017805927e2083403e850522aa19243208673010e1c24050813300560164106807d27e200bc28291550c92190433980870e12413c050c02f0a0a45543208049095a157c08186490ce6021c0f280a100ca0d7c6d68d7c820707942d2927f0a5a4874b0040a180921414256855f22aa1904324802f0206364c050410380921414256855f22aa1904324824b005e040c65e80a1a59a5804050410382064fc485e410380764fc4125820327ba012428284ad0abe455432086490c5e00bc04e884b238a1abc3d0810b19be040a085d3f10496080c8aa862f0076027442591c50d521a1435787a11086448402e912529120bfc0f8810b1b824edc0218d188217012428284ad0abe45543208649005e040e96680a18e62113c1fb841f312d021e24287c92c6220943b492cc80fb0164043807d041a092c3f2408780b2092c76f807d810e01f4106813280fb021c14d93e1041a01649f880490056410c82a90511e4200ec1748495020602844258849109a47148a480a50f4a418437d807d20ae3ef42cc833c814b1abc355862f09d6493c2584087814a019402c93f104960a6c106802b05c6059c384807d010e16bc04f884b1086223c495912100ca4fc4409813b1b32365414890a8810f01f4242806527e20b8c9f0804902ee))))) (q (q (q (ReplayFast.packedGroup 6 0x1e84bae80b51a965a042ea82ff03e218c42b4856109ea48d42fd86d122fa162432782df0046207a04bc06f06f6025c0a787f90fca030c9da83a500ca066407690a68187030c0b286a300ca03f43c240c380ca42a48e785052e7a1e1406b806506260e6c8538fcf1f160ba42ce894b098607c4317939d0185059606b949704fe05920a7c09700de0dec0a7826504450af62af97948447088c6d2876525e20562159c7070493457c1244265829e0dec13282b30a56369468895030d0a566c28295ad02ae16342af8cb50c5e0ba4912884b238a49b2159d2f11de203b475b426586f6088e6d28150829f088c86d80ed25e2408a08cc84b125609942d1409780de025c0a787f902321f940cc91cf00ca0acc1d280e303025e3c38387771f150ace34380310a0a0ba48ff87a12ac5053e037809706f60624111814f045e3d2a149d21d0cb9053e1bd8189029d095e317865d2b19053e12b837b21b60acc07182b300aa146429382931a86258c42191210c2e02d43a690dd03e208fc11e8fe10e0e16c455c8af30bf656541ec814f16110ace293823305271a1c02a85190062258c174884b1086130c8ff892b224218bcbae80b505fe18c4368864f0992006401184af09ea38f212bceeb045f0dec0c4c5271a86054628285270cba1094256958d00361a84974409780de025c3fc87e508760194852815100ca079430590ab05d61c1cb7887c9239e256cb4a40fd8c16429c0c490aa812f01bc04b822f01fa3d3419b82930c163d4a07ec257045e03f415990e1057a038c8e78fa3204a0604175816105d22ad215ec23300aa00c4343848103ca473c6ed8fa305d60a4c1ac91950f7a0ba45d194150c6247fa159c2b302a318348e78f7131420bac7d995d9242a580c188815085670acc149860b21d10ace01885050d0e473c14982b331420ba48ff860b0f424a847f442b38c163ea2149c7070ab1095e747822f1dda5ac412b860b1de5095e778848d0e0e5c8c963805506f61a1c14081af04ae24cc00994988503344428285d50ba21ed46944257839e3aaa117cf4b303a3bac04980fd00aa1c1c86b90db0d0e258c17482eb108628ac8908caf114506163b6818483131f14382825727466334a6191f682c7175cbeb81cb2599025e04b93b51dde058c86c409785d64ed40c48097242a580caec845902a30544117418985d6120486c8de306b1058e8e78fe51e9e3e94c5090de82b3203486f40978ffa43aa037c06f012e393209bc687316647fc39e87a309ed025e0378133012e01bc81d409780de025c8e88136827f14ac03694f924ea4e5c108824f050104de0b697e10c9e01b42dc8293057a062409b905f05664f3417f8ebf0db64174984952f0b4504de0c485b92fc2197c32c959b0a5636941bd8137042e16242c182bf027e167a09ec42525d104de0ee804f2fc2197c32c959b1b4a320c0ac813d071247241659275059a0b5419292b925f253fc09b816309520b64384966085b31214903842e82c712bc333861100ad04fe23c816304924cb409f8ad5086d0afe02786590e12199c0b184af265a1f7c56a4189857a16e4bf0865f0cb2566c2958da506f66294bea81890a820afc2c484710c224184162c70108dd0afe2db97e2857b566c10581cd24ca320cafc42b38c0a416a140c04f19062e0c2c64269990616342d981a684430bfc0f880ee812f01bc04b82210339089e212932c844301bc3878097812e05b63098ff4812f025c0b68ebf1e4600c402a82210cb63efc0dd82810c2207c49a4906082db025c07282271e463afc0b6905d20be015401882330b7218442cf8fbf1a9e354c24298310376210c423828122425b4442081f103f602dc4c4826307864962113c6052fde006432397d5314a16e482d85272fc6131c2d685ef0bda56c41798be0812f025c11093230a6d088600f8611040b042c830409781ca025c93286051d7e41947929067039a1a1c018896305d221348ff85c30b7625d419e416d8a32081204bd8a502d901be0378097021f019472d4097812e01bc0878e7701660e9c0aac6111cf105063028e808243007c73b410f821e4d44090410f86f6384c08781218c26391a087c0b3012616e419692650c2239d471d8e790b321c1c17494e310860bac515953a81671814739407b83e606aa037c09700f601bc940809700f602cc087822100de4bc409080ed1ee23adca8c88432b5a44741a3412180de08841bd861325e216e419690268167043c110806f25e2145cae581210d0e03b47d98eb7006206ec2f48843016656b2090c22100de043c1bd92f10a5636940aa8507072a04842b18dde821f088403792f10281038632492e931364a241ff83c880df043c0379351057901be087822106f609a49a885c505ee079c9a891152212190432486050d0e01542dc818901c215c411a854323e6149c26284c70cd6199c011806f2cf2507c113847b0c060d8c3ea82ff2bb509a6284935105ee17140f3940922124454324864100aa145c2dc9027031203842b88609046a150c86f93fb0a4e107426284c70d0a193c3358667004601bcb3c8227076e180c23d87d506c60bfc0b894690db1097e13782d88427158ca1d4163809e12c4256943b0e862b52087c10f01c6058c27f82eb0c260ba4308872d15bd058e110810f0b720dec19681558c26409a087c2db0442) (q (ReplayFast.packedGroup 6 0x135400f84a30ade38bc71d8e230aae06e418484c917524564b07407185ea01c2162c2c50a4e0aac16a84d50d4634ec3818ca104090d7626a8e4685570d7415584d51c8e4a3cb5a435d85560d6626a97da85570aac090c4d502410aae38582ab06ae0aacad5850b012e1354251879f1c4605dc3958e7886af36941a8c52b096d0aae385809706620aac07284d505e639c4308835080e31a5c011807105ba502cb2d435189aa39e438082e315bd0aae15582c589aa02a2155c0972fc2566c6d2833109aa1a8c69d988d0b0616241558e710cb211c430882c51cf10d1e34b98728213142c29385a5083a1a4c1ca81e3301e283490e8108868b14ac6d2850b0d2e0bd43628d4b0d290cfe34b82f30a563694287849d0d8a352cacd87950a8e12f2196ce9f0aae3baa17cc06505b7007c85441dd8ec21d8c36b40978166025c0ee96b685530bfcbf941dd85aa025c03781dd251e514c19f41dd8166025cbed418f843e471a059c097031e043a054c0b30151063e16a809700de063c0f0936d173a0374b6492e30e22128c24995a12e8a38ec73882a91c5d063e16a809700de063c0ee832d1c250776bce926505b239c20c7c2d5012e01bc0ee870b065a0794ad582f9031e0b6a0eec2d528a60b5404b806f03ba0d1438542a98aae5b441544345862e39d20eec2d505d6025c03781dd1ce2384c71d8e2f0db616642ab870305ad077604b8e7705aa0bac037870b00de2c5c28b81dd0d460b542408233012e1c0c7388e3b193e60e42cc81bb0d1a1a3c16b85550a9e22cc30888b912aa39e423487a90f8e2f4a19fc70b09465c5cad0433783e21b0216dc2db1cf10cb625183172b410b6e381872685b31814b9f42d7aa2a21248a488c919a2171a16ac0971c990af63f186fb0dd108be06b95c8845b142c0e242058a1e0e542ad813387e6127204bc4d500df025c0378e4c8213160c120406f812e40ec1168133003e025c08491d100ca01bc31b820480df04cc084853d00dd04ce0378109012e04cc6d2822f06f61d9482e422f80ca41141bd822f1b4a344414082ff20be3afc08c94e285031414a7c927501d6084412682bd0ba109962958505095e12b4324855f04010426084822d878a01ba100cd431a221e1a084c09700de0424099837b022f1414471936500321db425692950f6d042604b8f23022e01bc04b80650212080411690490a66412c21094cd0b563decc508fba845b04241bd905d2fde191cbea8019196a15940c293d9077a4184305905a8403025c75f41099d7e141482f91cf0d0e416c7bf860d31423fd40848fbe822f025c08b806e83bf0794b43411780ca08bc822406f812e01bc82c4097822e025c72841a78a164fcc3058e350402395a0b2cc8903be34740b28e56822f025c087811700de025c1cb8e70822f0dec18d837b00de025c73881a7022e08b20d3c09706ae0dec04b806f1ce2069c116c1892d6d069e1bd91cf1c2606241168cab1d0638c4174860b27e63a240d38e3e845b1414343822d021300ec174810923fd08b60c48e7329c6210c88e8e2f27aa38ea0d3c1cf034e192414041a78a0a32d4ac68d4b095e159400d93c6822f4bc471140a98f7239ea04bc06f012e045c0d3822d0152143434e87470852078c1d2806516d108b61cb87f8834f514c08bc0972502025c0378117034e089e0329740834f1fe40328f39009a1424a309167074a089c1f080650dca3f3a08bc09700de069c08b90812eda421208bd081311e3cb4971900100a200d48438f85022e2e747e2411780aa14640d8946301e22144429891d10ba2104bfc8116834f0e5c0d34227809a14241b741a7844e52940d3422786f6149c6a18151199208b488a854d221219042938d430a123d2c7f09465044e3e82116c189034f4d44811409784ca025c0d3806f04d608b415f83a500ca135a15fc53d0ff1069e0d3826580ca41b4116d453012d069e1328065012e01bc11681a7074a1fe479c8065057e4c248e681b30fc10afe032851910864484b3192fd0c2e42940f888bd2155069e04b822d00ca3ce404b806f04ca08b43fc8065003e0dec85382e900ca366c28c8505244a210c890975d25fa0bfc0f898ab214a563c7e780e18b56073c0d3801b0202038425742238a0a088a110c5192eba088497e4265812e0994763427f8a0a16ac0eb4269ad623bb2132c7e5045b0dec18d422383ca4a54b4340c38a0a496a04bc06f06f6025c0618287210e42041118065075614ac381822c8447088c84280ed2001088e9788286838b1f1438286f4829f079424081c48187025c03780c3210e3cb40718ec7029e1c0c6ac9080829f420484280550a2e258c42190012242185c05a874d211207c411e8fc50e0e2ae49188180818701bc04b90872102053c0614165a51e1c9a0a7c703029e1c9cc3a9088829f019407ed28f20d9030e79690811d8e030c8428f850d0e019483680550a2e08cc018896305d2212c421884d098647fc49591212eba02d417f830b03e218c4368864f2b82245c48080fd2106628430585df0bc63f14844833d0b56073cae7870704d22a0a07ec5db0a4e48d430e84c90fee008ca3d82eb05ad030e02a851721023b1c032908520da258c061884321064484ac780b51f8a07c4ac840c38a4e169434381df00aa145c119803112c60ba44258843098647fc49591210c5e) (ReplayFast.packedGroup 6 0x3cb428c823f25f909cea7c82ff2c760ca47664157812e01bc004833102ae039476382b725f6212c4218847111e448442095fd08be3cb4123c51900aa30b497e41578156025c8e890868157025c037800905ca019419886c9015603ac0ab8ec304520e9497d963b056e1834425884705fe41c444788410a5e57f4063c0c7048e014c142415785ca0d8417294f905fe5f8432785a302ab24b4448920081575604004809700de0b941b0809702aa3b1c01a806d0a560024343809700de0b948ff963b0f420bfcacd80ab24ea4e5c0ab938d0ba505560048687012e01bc172806504e605546b48d651d8641bc049803125f647fc26188430c0a170c2dd8633223a41c4a9d92650026125c7e09387026e0652139c009012e01bc10ac2e506c1055604b9081012e3b1c036852b012e01bcb1d8451012e01bc15b803500120b9430886870d460cc404992fb23fe210c2e185bb01565f84a9d80570cde26fa004c06502aa002472d41558012204c10a859302a9085604b821500125024143421580120a9c00482f9012e01bc00482150f9e1f9210ac06500123ce40aa809700de002432385070fca05940d3c3a50c261fe20b2d63b05fe134a0aad581001305540048e7482c7196c0c386fb03ba015a0aac1550012058c0b2809700de0cc4c488097251e395404b869705ea1b9c3058e5682cb34ec004815502c6164c94780971c3a395404b806f1c1a183472082e30c16069c72b8e2b0e0205920b1c009015208540b142658a3238a210ac5272fde006426385830eae191c283869715dd05560048d3b1cea058c2958da52fc6055410a8162848b1a5c28382dd0d8a0074ad893fc842b14acbf198a50c8e5f54acd85412b620bccaff4163812e3942099d63b1de103fe07f90828157025c0878ec6801300240998163015634ec125809700de0cc487282150aee18040f080e8842b0b8440841638156002469d809702c642140e9c04d04c9058e004814d0267025c84280ab801234ec099809700de0cc417a80ab003e01c4287869703a607b463987d10aea10c433386450c7e0fdc265823502c5074e04b806f06620bd405594090a1e1a5c10a8b9d02ee106400e82dd07ca09148458f2f1f0e074c7e34245812e18148f14215812e01bc19882f5003e01c428786970a4e082424e81cb0b5a466c6a584bd0d8904ce0048d3b1b4a14ac24e813305a60d12099c0091a7614ac24e81332fc2566c2a3852b093a143c17a8697173a0cfc2db8667064505562d485a728da15d2004c09700de00240aa90851dde34ec10a81170f9e439210ac21521b2181486f421585c648944219121269634ec0c490e50cb61a740ee835521cd05560588331003e1a5c0aa97ef0c8e5f54283801d05e615d4362965b05ba1f3412241559d8e007c3e7908680130a8c69d81551e9e34ec0aa82731dde369469d809700de0cc408780091a2232441404009801243c430290f680135f8404b806f0cbe14ac6d28d3b06620adcb0282e32c76212c17f830706a6223c44294f924ea122c00495fd01d6085410891c904a653ec127866f0cda08cc1dc83e308ce0dfc1c488b9000a2504ab88b930582594a139cd3b2b3e055604b806f06621a5c179815505225fbc32397d50a0e006400e8d4b0aea1b140c2965b05ba1f34139824588a609149fd832e8523025c7968da50a5612dc148815585e61a5c29381550c8e141c9e48d431a96082436285ad09790a8e8e882a28523025c11bc237210109ce3a885070a56566c9e484370a8233cc2db4241812e421a0aac0971d8e3cb4087c09700de0cc4648988c812f0904032833109aa043c04b827302765a7404b852904e60554148850d0557113c2d3865b0a524d94aa7858c84e70554148850d04e6025a148c29105550af637d83cc8523025c148865b2e850a46148809709aa1a740ee84431c8d0aae04b82410662128c087813b09aa16043cf429182aa07941558155007e1c2a120c2d5012e514cba1415589aa39c40aa82d8846f18143cf4155812e5d0c32d84d50d3a05540eec52d0579025e26a80971ced05fe010844a8243184c3068f5481671434227409789aa025c05982ab19361eba059c10f012e0cc408f8236812f02cc04b84d52d6902ce059835c812f5d0c04b81210b4a0b5417b94a3003207b4286837b030a149c26384c9083a160c32c8240824302cc1ac40978e16043c04b8331023e13540908517007a0aac17386872b72212c421888f125644849548e2306120ad4a428341047e32020a0d59d03e605fa04bc06509aa043c04b8e61297e383a090c0b30242135470985b9046600f40a081dd05ce1a1cadc91ff1096210c495912123aa18c4a4241dd821e39d20a0c10f06621932090c4d51c26048408780b30662135408f8517092600f4711830903ba043c73e926502810486059810f0a2e0cc408f84d502421c2c1848517092600f415581ddab72212c42191c5111e24ac890811503ba328c14842ab821e5662090ce0b1c4e389425f8e1a821f048426a810e8243048415582c506ca611400e80190c4a07b4c2182fd0fa2143c00f8575251e35646048433069e0cbc33383b30992132c27c879286cb0d5c162c4d51ce20b6426a8e71058a184c1ae41339b4a143c293839502660cfa162c4d51ce20aac37082c505fa07848ed9677003256bcc2185270662))) (q (ReplayFast.packedGroup 6 0x46605785270156169490e809d00fe01cc04b806f00120b9c12b98b2822f01940128e5b013a0464012809700de0cc400486a31b4a045c054810f00ae14140178709026b3444b184117812e01bc039852b023202641988009042e623417f8117026a0e143de88450b621b0209ac073026606bc6d2852b004a04d48ef85a52f16540c2c18c7b2ee504d60128e70826700940dd81c32e7504660328025015e396c297807f00e6026404b806f066203ac0128da529f2471cacd818f05fe17bc2c18117035e38cc282928b2a05045e04b806f00120b9c08c809e80e701cc03280251cb5043e012860b1ce503be387819c80e701cc01280ef1c25042e0128e2281df1c3c09e40af804a5ada055c0252fb502760128e7680e75f846d2852b004a002404b806f06621a8c039809d18ea385c30580570cce181470a85051a2232d4ac6841d0aca4a2204ec10b029901ce0128e132b3614ac036804d0a122ac488491152952109411a405189223c5a012c09d004a014405580af00e61f94063d3651866045a057c009012e01bc04e8051018e02bc028809d1de1031e04e805100ca3b4c02880ab2fc214ac012809d012e01bc19880090d4601cc776860b00ae00bc333958d196a1594100407380a202740a98051004a02747764051804a025c037806500120cc4351805100e6031c83880ef0276182c83a40ef812e01bc03281330011031e0398051004a031c28681650a520aaa063c02500e60144077816480e70134b038025101d014603982270a56014428680c7019e1ca492094f92b360b44203841c818f01cc04b802501fd01ce1e28051812e0144012823680a305340634025804a02ac039809d00a2043c6608116821f0094055807300a2196c2938d43013a3bac660818703ba0c7a028c02500a2027404b806f00123bc4057cc5f1d1d01460398025013a025c0378331311a4744bf082ff0c9e025c03780091de2168c1728154804b014401280af0b4a01cc293850d083a002404b806f0d3a3cb462f908680a301cc01280af2b5e002404b806f20020b943e081ed2c0e0bc47e2804b03023e1402881b116390096057850d0b4a01cc293844f00e602bc085804d0a1a12bc317809700de0024198818906da33c41708ce3004a379a085c04d2bea074a057c10b00e6025c037800902ae04d408782e5056e062c02a85192be20bfc4719127003202ba087c07302ae04d4087418b812e3cb209ac65b012e01bc198804d0a12092c256837d06ee1cbc1ce83a90e3e00bc03f8571059613340ed81350d02093c9a4877e82af042c0ab8164815f078417896dd015d059604b806f0012085412041578e1e042c09ec09700de0cc40ce410b821601ccad7810f812e483404b9080821701ccad7807f1b4a149c0268509064212bc109813c80e702740328ed3021601cc04b806f00ca0024087813385ca08a2087c3c52b021c3c0d3410b813a0194769809700ca41b41e28227018f06340d3407380e6169429680c7253202aa063c37300e702743f2809700ca41b428483d1018e0134039852d00ca113c2d68d9b25d24422063c0652146019430888e0813b042c0998099018e043c04b806f00120b9c018809d10864484032843b269642a2099c52d013202ac1ba80c7012e01bc00482e70062027442191210132043c032843b2146062c37d8220818f031c085c09700de00241738031013a210c88e884b238a0264055810f00ca0cc4351835f00ae00bc22286fb2152366c85294512a6e58ec306971b0c5e1e8417f83a5239e1414ac696af1f1612bc2af85650f7a3f3c00e81a10b3a5ba2077c09700de0cc400486a312fa042cc0e40c78132031c08780ab00ca03bc854855d057d03be04b806f033214f410b80652c760bfc851861121561bec07740c7821e02ac04b806f00124bec17384c30c5e14bc42388411096223c19882b72c7657f417f813301d6031c1d241338a5e085c9e68165003201a42798115896246942fd410f8012025c03780ab0662043c072811502664bec423884110864484425888f02ae14a49b28d431866061c08b963b05fe607437d930282af43847a89663042240a2099c115021e02ac04b806f00124bec421912126961b24425892b111e19ec7a68ce519c6205c305860d0a0a34447a996311e2d045604b806f0662043c0728009015604542938d4325f6211c42088432242212c44782e70266196c9b291270b0658ec17f827302ae091c28c92fd00fe061c0ee86f30fd24ba49a2862d265a51c433f82b1068608fc8118611205509ce47180190a0a10a425786850f19091e97d88471082210c890884b111e055c108c2b72bfa117c12341578cb6149c6a18ce31e96061c30881dd1ea504ce7a8851925fa0adcafe823f08be091c8144115812e01bc00492fb10964714a9b884322424d2c2938d43111e338c15b963b2bfa05447a58491022a329c4ca897b0cf22662087c157021e02acacd97e123a2002404b806f0d460cc409990e105fe182c30294f924ea015c86d8667196a163410880ea82af043cbf0864f23a2002404b806f25f6212c49591c50d460cc428b868704e654dc36882ff0f421f543fd94f924ea015c075825302ad0a0634e95d684e7046497d415792ba1c22055c097050e02ac04b806f00120cc40ab80eb04e63b1c97d884b1086223c89095fd2002) (q (ReplayFast.packedGroup 6 0x9624082c701be009206cc0071dd9031e001812c81670004198810a80a3000c841400780a2184c06c80b3000e031c08f815f0001036602880b3000e5b82028c0b3000e031c08f800100560e9403385272a0a1324327811701b204642498051012a146481486870612104c4524119800202cc08c40d9800200ac81140c781b2000401580c6823300ac75b4117800200ac7fa410b805602a2059c0010166036c02286ad000e042c1d286130002036c02286ad0ff1043e2ab81668217000436680b281cb1b3400040d980064202063c003241902ce0598007001102ce04b80070002037c0018db72e4a149c196856f0c76481457d866715f9001e2d280070a5a02cc00080072a0a1f92003c0bd000d0046000806500224132061c003210d02f60868000815f34e43d740ab80ca0362054c00320010276032800320d9001e0038ef1012e047c7478ebf197e1eba003c0012ffe0004003807f0fca019c2938629039648142c185890cbe1964b0082b31d6e185c7794007800e000400180590662034406f80010006016403385270396120490d81e502ea098410c911f05865cb204bc0031d8d015e26790a2804b5d7cb9680908007000c02b806507f2009402b407d973a3f3a02bc00100ae00ac1d280038006541400040578002000ca828057074a0194001831505d6000416388ed2f1d015e00183fd0001009603280030d3a604c26b400780ca0092001c05700fa019404c8001005601fc00380030a0a1e2c854407d800600040248097096a581c03e40978002001c001804900ca581c76d407d8002015c015807f000e000c2828edb012e027202bc0570156000c00080490a0a001c0548065095a157c2a691cf25e60b1c05e80af00ce622c0c2828d02ba4ba487290291f4e538c01d884710be506c30b8fe700fa43a2057c007215102ae00180010092001c1c78ef08153000405e80070006019406f85050f3a36a429c409d8f3a3b6a003c06500024fc400180070df20002003c007013a000c000850525e618bc85394351da5027600080030a0a520c9798c69005601fc02487892c0e039a04bc78901cd009600092d91da5001e00390a7000e000c0008505004a516c769407d8f6a120c0ec82fa800f000c000850529064bcc63480df00ce061405e8007004a01f40ac40258002141401292f2800f0004001850529064bcc63480df00ce061400380bd04d201f6293865c8007000c3fc80650002027403e80970d4634ec28380030092184434b977913c636b498e409d8006157204bc0031026000c30983a5000201f406f934d0c26000c1d2800100fa019406f833109461204175809705d23b4a04bc61100ca000403a8adb08d222e446a84da80af4fc40004003812e000402b80030e81025e309800100ae000c20440578002019cc3f807c804b18bca1a40038006162a003c0db0d49000e001800721b5000e02b8007012e000c174809c8007000403f800301ce009204ec07f20461a1c00080670a4e131c2c49205030a185c86e803b23fe197c38387a10491025e003800100fe000c7754007800e184c308800100ce149c26385830b12481403f902b0906197c32c870708dd01be25482090469001e003816c80bf01cc64c40578002035400380572dc23fda02bc00101aa05b2003c05f000e0cc4000805701ce0e6202bc00706621a8c02b8001222a442403381470cce4824895973080bf001c351833100be015e2c3805680bf0004bf0959b00ce19bc33382752411001e0008049066201fc001802501ce001c28b806700de017a039c225064a49d2037c517059d009600080490a4e01fc03384c70b1248140c29381262e60ec8e5817b04b619bcae38b05020a44345868123025e10d439b826f15d24cb41e0878107ee0e1c41a8aec800f0b94000852700fe000c0338009000e408c00080670a4e012403f80030012001c902864f0bb6017c01281bd2c4e02847d040258d0e185c04f98b31096471449596db0da21b4c39e84470f0655acb1f40078002184c1678007014216c410f863d1ee20bfc0958384800f1a1c69e8d3901263eccb1393470b32210ca9d93112626001c24c8497026d002627f8eea8007019c29384c70b0648140c28509221244543138755084a1cc2000c001012e00947284001804a019472d80010a32009404e8e22800301940128e5b0002000c06380c3000702ac03980250152000c0998e7080070094738809700de002403982e7013e210c88e80010a52350c1d1810f0216009405480ab01320cc407286c90c22327473c87e3264638ec00181f10bfa2b542c4847904c2098c0578e2f102a4c3c41286f1084e2b92057c04f025212b2055c0010a5202bc1ba80aa8187030c000410f80ca009472d809da3a2000601281170002145c132400180ca009472d811900e6025c0378331022e0024351809d029a1414000810f00ae00bc384810b06b6248c158862f081a04d2000c505022e025c037807300120b9c01285270b4a000490e81af013e62cc09e862f095631dc32e414d80120094054810b0a4e538c09ec09700de0c240048843108a448434894850b2a0cda08cc117012e01bc039806500120b9c012809d015e02ac00081af013e046442588431916323c1f38e1e80031694282868705ce49fc2e887a10ace54dc8ff891b000200e4890913d1c31) (ReplayFast.packedGroup 6 0x164309800700ca1a8c69d90a31ba6149c10287010c2e437202fc03f00b2186202dc00302210166022803f00ca001c02c805b00fe017c82d98a32f3a3efa03fd60505c6212c421888f2242025a02fc007251e411202dc0070002188402d8465007d016e05e8007251e36dc02c4045807e016c30980650466428c6e9861721ba162c00082c700ce027400382ef0e0601fc022405baeda001a02cc03f00ca08cc003800301fa03fa022c001058e019c00386a31a76149c31484c90b12160c32c915f076e1df434180a3028900fe01f8045000e007c0288059205200041d280b10132039c01e806700be3fd4b3982390562210c423808b011e448442f9023008e057489e96df00b63dc202fc3a5000e3fd4171830904721a5c9478843204a448439593eb20563ecc38087c50b560de202cc04500a200fc02c8001058e001c38183a500ce06143518d3b00060bbc02f80471272612c0b9809d2ef20eda04ec26d022d01fe23b831106c5017e81196df1ee215bc60c93ff04f630a202cc03f000e1c0c003850b074a4a3c0e287272055014601f80a8808b011401f858b008a00fc0289025000e1a5c17a86e70c1640aa028c03f1d6d011600386a31a76000402280670a4e072c31484c90b0619640288eb70a1e0e5439880070d4634ec287839523361f341a340518a4e000403384c90cbe072c00386a31a76000c02c80df058e1c0c048847506220da2022c3a5007f001c001800100235aac02c40078002001c01f95291e9e01fc022805f000e000400880512a0a5814171884b108618344479121012e43da03fc007008a184c86c804500020044198802b007e017c04c838d000e34ec02880670a4e072c31492050b1201fc02381eb010e4c54337977b158501fe022800100220cc4015803f00be02641c6800700fe472c0a0801b2c063f9203fc007054a000202fc007008a10040038001021a3bba028c007102501160008011066200ac0039026804b07cca0a4011800e41740008045004a001c03a82070802001c01f800100a23e9403290a700ce378c69d8cfb1fca628c86f86170022439a028c2eb000e00fc000952900ca429c163851900ce378c01e82331a7647340de8843108e185c890885f21ce23b417f831102e202e400581f103e6049c7f2801107ea16c4add9357033d0116003905d000e000c00095851dde019c163804501b6022a012c007204e001c02880011a76378c0124051800e00040158ffa807f001c00190848023149c2649385098d001e0008007002200fca9480512a0a52fc7a84051807e0004a9480112e0100fe0018001013a5414843809d000e004401f810b00025f84327852b0c5202cc001806507560cc4015807f00a203fc7c280578b12017a028c6870a2e0194173800100ea00e48e691ff1096185c306892b09b6168c36888d1060e639201fc0030022000408580d5207500460588007002200040288c0f1096210c447892b2242015ca8280af0156184c40b81eb007d02be00080572a0a001c00882e700a2303c425888f1086448405780971bca185c3098847118647146f48fa70c765acca4587670d121a2c39f8553107502be00080572a0a004402880ab80020cc401580af2051015e003801100a2303c42191210662000401583a50aba185c3068056812f0c246fb948480af019400180ab214a071c02b82bd2e95014600380110002000c04e96052a0a06da008c097000e000402880c32a0a52fc00840c38002014404b80070006541482083cb28690146000809701a2001c28c80512a0a030ca5f94e30c76210c890911d0c2e031ca5f85f8818f541403381850a4e43a426384c90b06162432f8659018e436c8f793ff1fce021c7d340c7a2be1c1c2ee82b28187000404b800700a2541418b94bf2051014604b800701b2031c000950500ca146403a94e31096471449580510c16030c34394352db6181426d86390c662344469890f120a1eac3c186d125ba0a6432a40d98002025c03380d1000e000c29381cb018e0364a8286290992162432f908700761a1c8ff87a10c2e0acc84440d9812e000403385270396034400180252001031e1748006812f01948228097000e027418b83a5297e5d2c032974731460ce204bc007012e0e9404e94bf0c2e5d2c1d391dc812f0194001831720d9001e00380970002031c01580d902460464072952902410396000802b0232019430680e4823300041d287ad1e2d042e0018f2c81cb000c0008f310f5a41c206cc0c701b2048c306800100560e94a82810b01ca181481840e58a32000c30280e52005042e000802b0c0a3fda072c09502d6177ca4740d9800e031c04b800102160464a8280d902461d4c000802b0c260392091c0bd012d04660038097018e042c000804500ca367c82487af216604ecb0390b50c2242b2085c0010056000c80280bd0f2d039614e8df50f5d0366000802b1ff235143d79032818f025c003800101b6011435680d9018e000406d80450d5a5d1a063c00101b6011435680c701b303943ed40c78002036c02286ad018d025e00380030002025ca9480d90056042c745860d0541042e003809701b2042c08c860d000200ac7588cb10f5d042e032800119963b0476b95050f5e3bf206cc10b0c1a036208cc0011b6e541477841178cbe0c3c157410b9d6e0004662833101a2)))) (q (q (ReplayFast.packedGroup 6 0xc74c0f403f8232005c0088609000d005e00b80bc805301f418b93db018d005e0208017005200fc08c82e731421bdc0f884d100ca05fc9698164807f010400b8029066204ec01b95b91096223c1738075007e048409196a102960bfc89385290cb6043a01fc037005256e4421912105ce1bdc9e282ff007d00a60148317001100a602a8007052e046200bc041017a134400181190a1a00dc2498055012a0194294841702ca03c4ac794990336214434283e5002e099c014410f8d3a0b7c086c1e30de5010602f80ff008202f203ec2e902790106020807d026e0004b19407d808200f4108807d005604dc0048065000e0b9ca0b829502ca0bfc34e810c807f1a7401f810d8b56084a03ec041007a084409b8065062e001c8e694171086059489082a9224901060ea8003021a04dc05e802b0422010403e80a30c76155c2a888bf118a44744309149173a046c7d9407d8432019c31d810f00f9086602e851f00821a741788b9d043249540b2421980ba147c03f80f1036207cca5e937310a2099c437944505b9085604a859903e613b2086c10d0005084e0ec83f5079107561098003026e02f4008863b03a9084ebff80028423541402f41cf83b2059201fc1cf007d07562a888bf118a447443086cd03aa001c0d08164841f12ec22742098a1a10a2103c3fd0055081634e81dc84071c74b9741d3936a1414a6c81d30d321102100c03901e24a1c443882c83c706a48c241d38b5610720e8c85f283503ee07d81d12a4634541fa81d32cb21c84137926308b2078a0bdc17b0efa0b241c4847f07c507ae074818103162ada0f1d2df07f5074e07d81d107ea34549de83b507625e620e7c1f32c59072e17583f52a2207442808d1505ba007417580fb2a225d245ac81d107ea14042d983112f32596416e83b5295d071e0de8186838b0f7442894bc823706e408d4143828608ea0dbc03b3029018ebec80628353007c09d41a7875e0d3207cc37d01f106862ab86b2833f1694149419d886e1f4a0ccc1bb0406602a0b6c5b503510536be1850109e104262498525012a1a1c084405b8c9615ac993405980b601640b682310299045e109819915aa1f7c97481168333013c25684af0412621208bc04f1a964cb42584109ac32522a031c69705de596c9f6933e807f018c0904033807e000c0868033006b2e740b2403380be015404a823303e61d34428885310820424437885d00be00d40c580bd050a03c40d8803326ea09c42738016822700d402a82b7109d04268ad9467237d01c605e86e502c900fe00880070006044c02892d92812283c0f194010a1a1b2401f80092696215c495815f02a63474084809d0232303417a94030d2e01c4327801d0992132cbb887d1055a13e431f82350bad044e96c81992b42014408992e318be0022089d2d9022e4b64971805b0926149404a868703c6143417281130a9a53720ccc05103c64b648b3860105c2017c61a80088003000421f418b80021ec20c4c0011ac5061e0008ad2830b0004315417180025baa0b6c001192505ae0008dba82cf0004772416580023f5a0afc0011b6105660008eb482af0004754415580023ba20a9c0011b6905360008e6c828f000486541458002407209ec0011f3504de00090bc826b000426e413380023b82097c001218904b60008db88257000486441298002430a093c0011dc5048e00090ce8243000480d4119800242ea08bc0011c9d0446000907c8217000483c40ff800241da07ec0011f31039e0008f9c81cb00047cb40db80023a7206cc0011f3d031e0008f6e818700047be40bd80023e52059c001217d02be0008e6e8157000486340a98002414a053c0012041028e0009018813b00048604097800236ba048c0011b65022e0008f6280ff00047ec407380023f7a033c00121310196000909680bf0004733405b8002392a02cc001192d01460008f3e808b16940e795cf041e097201fc00125b2399a008c00121710026000904e800f000480b40039dbe00060048613007e000400197e10cbe566c03081850022001c3518d3b0c2e529486e85890b0601cc38092cb076e1df4341919b0f661732004c009008a00fc00080032fc2197cacd8061030a004406a802b000e1a8c69d858b012e162403990230c223dc496583b720564ffc3be87012cd10116008805b00a100fe00880010006035401581a6802300440018357000d0046008806509ae001c23980028023000c00080d500560e9429580a7007e2f5425b80068007016401f8491007e0004001807f00020114033803f000e0b1c177809d1e2e000416380070e06019c0c286a31a76037c1b580908007001c000803f00060044788405980b2183402c8001007e01fc2ed80070a1600fc38181c50e4e3d4a02cc007007e022c9478f4c808b00fcb604009808a016402f8001008a03540158008812f00042958629000e1a8c69d805680bf0004022800717ba000402280d5005609a40038473008b00fc022849100bd011600380010c420112045c065007e3ce202fc03f0002017c03fc02b1e2d017e01f8007000251cc747402d85ba4e240164059800e2f7400040459d1e00fe02c8045007e001c00f921080b30164022803f000e007c2fc4059808a001c947806505b6001a022c045007e016402f861300fe416202fc059007e08cc2c5805f007e) (q (ReplayFast.packedGroup 6 0x17c97d884b238a514431782b722a60bfc34388430d46047c07f8119002a4c1c05e80790a364bfc22a8064802b046400482e70056017c97d884b238a514431c8633056e223c1a1915306060c1c17f88471082210c88e88850d0e00ec8ff86a3023e03fc04c8093012e024400885970f46597c90b8065002a003c24b852b2b36122c14182850e2a04fc0b285f3077657dc453402d826e00b4283803f0a5e0e5423997e30b5a16c403893f1000e00440b281bb013203ac05a81ef0302062c55740718a5e5f8c2d8816508e600442d6815302be524c2ca800905c6141c1ca80b5017a4a1c03883e50046091416693cc816b057c0a98dde807f00b409b8593007e02a63af8006807f00b409b8593007d01e6b7c8164807f04dc016803f00f21c4c0b24079817a00240088071003a5fba038d6051086447498783e50d2e2ce201fc02d314a04da016c137007e01c400480ff2c0a210c423911d10be01e401684730022001c07f80bd034205942d8821f0e3100b600382e301fe5814425847300220704030854b013a1a5c421911d110a057c0a98047014205942cc82f3069205ec666802d01f2099c023817b1a020edc317817307a501e60038473002207040049605108e217c421911d1096223c171809902be054c02f80eb09a20adca4b8065311a471c0c782ff257207c40b2833b0c2a231c2cc819708be027405e83e505e61f1c1c4842a80e300fc0038119026e01c43af4073af3a0592038c50b0c1e01160bb809c807f03fc09b802b00be00fc0a984d106a2019201fc0b3007e00ac02f800901fe581400881190926024c421921711e61344032852b00da165c290959b0af258ec17f86cb2e26032a01fc00901fe00ac02f821709a20adc032895f24e900de022803b00e6030c00495b91086448403880450076030c00495b9108e2104054802b00be015415b807910864484425888f238a1a7401f8073302600441748097012202543d29359006e0d0c91184e909d60bfc18080b5028649941008164818701cc296914b0c9e00fc022869d302602a4103805f00aa258c42188cb02be0c6c032851f0982125437e88471082212c4428011062a08cc2ed82e9007602542de82eb09024994133836302ca0ac42cc8201050615f403c40a98d3a00fc03998130022011400394e310864484054861500e102a6003869d007e01cc03ed81300220e9c30a809c80e70114174869d0232148c039805f00aa258c509884305fe4484a0c958f289a001c211816480e7046401f8073040e001a039c04529c607e4421912129125414032404580e600fc058800301de00fc9a8804480e7054c01f80730a5a057c00185090af6113a039c03f00e60cc4001802b000e1d7c37c803e80e70024a2e800280e314b404e87e3013a057c0a9869d0d4600fc0b186fb082a0192022c05f000e00fc05885c5008a01c2025cac3084e2c3a01bc2e7006e284a022c50903ce03a48b04041836a022a01fc0ff000b001400bc01f026d001601f803d0082005c02283170056002402f82e72b72212c42191c5110a448432d869d00960594ac7811903ba027415b863b1a2e58cc002936f02ba15341bf95890021012e020865b0056017c294801722d6046437b93c503e20bfc08681c8808b00fc01e8007008a0024adc884b1086223c890869d0082541432d805f2cc604640ee809d08c657f2022d453008100fe01f80450662010400b815f000600ac02581db00be015432d869d00e607a40ee8011013a0b9415b863b26de247c420888311860a14a45815d24ad01ce020865b02be054c29480170746449c224810f064e4be201fc0450662010400b80b1000601cc074915b007e004432d869d03ba152c04e4073aa0a0102022c04128a60022020c01f01fe04dc020804500060c5c0159742808b010403280ff002e1ad401588648083007c09b80ff00ca005c0038041008a000c01e941702ca01cc0048c0f1086113489097610a2101ce00380ff000600f4a0b8165002e02c40e540458082176c003806500ba147c00f813701fe124c04b8017173a0594c15885110a6247446088cf008a004408e942d038a18543c780f50d0a1a2404e948b0cc64c6c0ee40458a5a057c0a9801f026e082428685a50d0a1a6c6af91e88083001c032805d003e04dc07f81190082000c17493da8083005c01fc0072bda1d7a00bc01f01fe005c09b403789c64d6200bc0bd008200fc04c801700ea01cc18b984902a6002426880650cb6069c01b8011000200a4102809c806f00dc18b80092b72210c88e912100aa01d402287bd02ca03c427081f103ca0972039c041007e00dc02a8075000e05c426891cd2e82211c420807928a60adc004403f807e005c02080730006134403283730022000432d88e30042081404e87a50d6e05942cc81b9020501ce03a80b10006001c1b980010ade07aa01fd6bf008100a61738084802f005c020803700aa01cc01f80fd01ca148c014834b04a2030c063808b05ce1bdc26f8a12807f01cc00b803f062e01f409480a90aae0b9c09d8085024501f6a89801080e701cc06d80fd002e039403e813b0c0e036203ec6090e36031a039c119002e010403e807500220cc409d8121173a052c294865b224e043c17f95490c0e01ca0a5c60722510486303815480fb0bb400b80410012054c03a84d12e82) (ReplayFast.packedGroup 6 0xf4292800500ea003405e9725000e505c0d9959d03e604d4a0a884311a2002c890911d1152065405c81930b420c341f4404582ca003405e800501625c940e54005801a01142518005017a02cc0af8153005600240038309028205941719605066a210c0329121010e529c08c404580c60024015800d017a024404b80ff000e4fc409b892305ce0ad4317960b260e0042013c05f00c61b24013804100b2013c8e78055210648944219121008a4edc0f892311f89013e02c804f00c6010409b81190a4a284c17f80550062343402e974900110166027805785d204da027c02701fe018c0208507009e00c402a85250232057c0a991cf1b9212bc008805d0ac651bc0418ddf000e0ffcb3a40278082018c292805700120464013805900bb00c4008984f02c9016602c815307e1016601380630a4a02c40e580b12c3e589c9bc40278232018c292802700af0c241718a12804f009c0f881ff008248c40b24041801a02f2013c00d017a1bdc0138007314633ec0b2402785c2054c0048317026e1c0c329400d806e010401c8007012e024405981bd0a4a473442588431256448402b81370262002402c82ff001a01bca0a816503e20532006c03701660104003802701fe4734425892b1086448402b813700b20c2c186852503ee2214006805500ba024404b8039026a234444e82e90c760e041454059806e02cc3438525016e4494a53805300ca0464293829a80af01040038057002201ec0b291cd0c1204642d88843224200dc059852500b2140c05c40598082001c02b801100f609540b240578082001c01380ff037a00dc059805900ca015cbb6800880b34a3c08c98a300e5009e013805927e2017a037c1bd0072009202cc05900ea00dc0208105000e02cc0c58113001101669da8027826e00dc0598059008214943438007012e02448e6920f0262210c0b28009224209f408c80710b62054c0af852505d60fd403782ff017207c40d6802702020b7494484f50c924bca037c3f502be0534be1926303e213ec27a948900ca520c979806f0c5101c60208007239a210c89081c300be4de495981f105fe053202cc137006e010408280990162001c04b80910166473415a800905d20164071818103160bac55a4059826e0104003803701660ba400885050d0e06f4979862f1299010602c80630a4a010402a82330072025c04880710022070ca8c93791096210c423884d03e24714890884126964acc00482ff06164ed409b82e92e6a027424682eb041a05940fd859900f2287c19e407988d60f0c990407180b2018c0208055007201c40048d0d0b2604da038c15302be016403185250082015404a93b5026e01c4174884b1086211c50991c522420bfc97e81f100f20594c5080f1023202340a88064811b0ba4343850500721254b7385951062099c0469293095502362b2855f251238f203cc50501c101660208059011a002403c9580811b016407f80630082015401c913d1a1a214409b88450306545203cc0ff062e04dc381822d251e1c9c04e405981fe124c03185250082015401c80950022070ca8c93ff26f2210c423862f03e2448488e934b2566002417f8317026e1c0c34b82ef00b2536c38c816480e3258c0204063816600de01b801680b303c4987926f1061010e1fa92270085011697e944d0a4a4382020c05f0082011407f802b0092054c198837b2ef24c72020c04500720164364804101fe017c0a9833106f60a3a02cc137006e02ca022c05f008a00aa02bcb35242501161638153062e04dc06f808f30b605f40ba8062808300ac02c80ae807f06fc020403b80a202cc00a803f007604dc02b8045000d015e9718003062e03fc34382e900ae019424a92e30006053c08c848101ae0c4c1cd82eb2e4e05941b386750b364c1c05e4057a5c6000c0a7811901ae057c9759883238e05940f892ff017a0e240bc85672b1100ee01f8015016600ecbe4835700c9011694080ec807f00549408015002202cc001803f026e03b400380d705d21a1c049831325e208bc03281192cbe246cb9a8319013900fe00a80b300765f2403280d500be004400394d1108644740e08d572b5a0f940f8932f2f7e059201dc0150e0603ca016c3c501fd005600a8003005a00ec08f80ff0b82001c004813705ca1424026805f056e62b4178818103162d345a18675095d00ee08f818d01fd00b600a8003005a59ac0038bdd0d2e0bd423991bf023202f40c0818b11262e740f6814902ca02fc0d881f5163100b600a8003313e0044287854b0089005601686a3023e03fc00482e70166057c0a980152c0a212c8e294510c5e00fc01d8011024a563201dc52f0012001cb02884b05ce4714a28862f10924524423885f10864474447803b0d46047c07f86870126057c0a981c100e201d403080490af6571c2a68057017a046c0b2821f043a0fd404685d90359015e297815f02a602840b285992dce019402b959a80e3001c0e0852f00125814421809900be03ac15b915305fe53e4064806503e2087c28e931102c900fe00480072c0a210c88e8099023202a4282930725e602f40c0818b01d606f4a3e81cf155d005601686a3023e03fc00482e701660264049802b00be4bec15b884b1086454c8e282ff28a218bc00a852f042e62349e68065003201a4b7385950229005600482e70056))) (q (ReplayFast.packedGroup 6 0x82c013407d8176009a03dc0bf004d01e6060802680e703340134071abca009a034c04507420eb42474059804e00bc2e58c070dba0ed41d8822a80af009cc1980ca80ab4abc0134045800a009c1358007000a009c06a804501fe015408c80050d3a01f202ac05500b21674034807100ae03fc00381f512a202f430491cf002101c6037806480d301a4002406f800a01b68e8802680b301640b2406984d6009a031c1890252167403f405d81b203f430380e480b7016c404880518b5016e62e880b18cd0166a20800480ab01540014057af8e009a02ad281004d014e013806904360312028c005009f075c0134049804e14c41404047841610e201bc32923ca00dc064802300d25444a1e403fa55e104498c403b8e9e12ca00bc027000a5c0c9f0805f23da085c034806d002e16b42c794bb007d005e02492f523da008c95793e100be0b840278053003224d4008803b002e000c0238008809f007c97a811f01fd012697a83eb023e03fc8ef91ed00d201b428291a503bd011e91288492292211c420884b111e471415b95fd050a117c0ae80a5035e346a01fd6f725ea00ac5078153002e000c004815f05d20adc97d91531096212417f91c522924f3401080192cee059401f8223002100fe00b803b0376029201dc09d0f4a005a012c0251012200c610403786524794064802300d255b40d1822a805700dc01540398a5e009a01bc0d5004d009660b87fb182900563a8819c8003017c0138025006e005400f952901fe000413f801100021824013987702310006000854d02a600ec00880bd02ca54640d58039007d00ee013801f2a5203fc024818500024a5405e80170232059417397d2802b005402f4037800a017c01b8002804b017c0138025000a007ca9480ff1a9a000a019c61502a9009602f802700c2011c21e800100660b8401d85630ad6001419492a507ee5b4c012403b8076009a019c05f004e00cc01dc03b01fd00ce02f802700c2011c21e80010a9a159c2b1856b000a00443af81530382582c30a95cb24ee210c424809d02ca44748a485990b8e1e8401981f1032e0f94182932d0cae0772024c02701aa0022022d1d12e8500fe423823d03a100060138005003e54a400080fe80770034a944037aa1a009a005c1c3030d00060008027001600dc02484ad096213bc27a800327e2009c06a802b0076001419494230082152c830403b80025814171884b238a00ec317802701aa00ac19494230082011430a803e808b029c9b7814480831f8c09d403f8c1202743f18118806f00dc008403d87ea01fa01bc5052905005601380d5002900d601a81590f7a031a01ac03502ae06c406d40358f7a06cc0454033804e03549588014804f00040284013802e0012007c02326310036000801f0075002e066806123ca00ea002c03b0003000400880370166000400280b100650006002800300020034388800a800304dc007800d00160374b6480130946018c2dc81190002165c0844013801600349a7801b01ba5b2400784a300c616e435b800102ca1664084400f801a002c06e934d01fd002e003800f173a002c0318525007e004c01a859901e207cc0ca887310aa4bf402f4013973a003c00680630a4a51cca2e81370d0e004c10a81648027124c07f400f817a002ec218007173a018c09b81650016003c2928013001500365ce8027308604dc01398ad02ca002403185990a4a1a1c184800d000e00ac01e400b8b321a1c29281c5067a002c43a977e804f01040038027026e00ac0f08b9d001200dc2dc80b105fa1b84300801d011202f402f856f02ca0adc00081b9171d01060318009017a2e740b280f103e65dfc88d9484804f002403185250d0e010405e8007004e00d2020c06318be00ac02f403d80be1dbc07f400d801a003c009c0132859009e10a800f24a90096944825f0e6100360f983dd0c3500160318005004e003405e805f00620094004934b10a2211401e980b29a205948b58006807b001400680bd007a009c008928f299a283a012c04102ca001402f8055001a02f401e80630a4a009c02280112b56001c01291cf01fd01160208165000a017c0188055007a018c292980b0b3206eca0a884b1086211c0f981fd03f62214890911d10824acc17f830b2782056c13383e503324e1c347868d01ee0bbc34b8031012e02449c1870301fe0b5c2aa84a511ce1c5441b88a705720a140b782888083001400680bd004e02c48b581ca807b04dc020803d008a018c29280050162017c0048055239e03fc18b8007009e00960d98024807b018c2928005001a0c2402b82e7142638bc02b8063124618bc022930700c6149418482e714260cc40028e51007a303a02bc0051cea1f3c031404580c60014013800d026e004405e8687008a001c907977702c901160318091012e001402f80310462002400680bd02a6057c2928027012a45ac18b816501fe06ec2cc980b26f2210c0f896e700ca06dc08b809c807b018c0028c9b193e0ad4726400580c6001400680bd2e4a011407f803d27e2015a01ec007008a03fc0a9800d017a001419880d1007a04dc343805900ca473c008920f02ca1824043811880b3001c00680bd000a02c4083804f8396059201ec007008a03fc00680bd0a4a02c402d91cf0022582c4219121223a47bc07d8164804b00f40124045808a) (q (ReplayFast.packedGroup 6 0x1b401580190a9a01c4001800f011e00c400b87f70041006600880010012002c23180130cea00ac00b87f7014219bc07084b1003a01c4371804880271fdc008809901c2002400584630002003c02d83df0cee19c40158017011e00a425884ab0102006c00c84ef09e613d414f80b900260394012803c805300041ef87f730110086010918500ba00a40978607028d00a6001809901d6026c421911d00c6024c004802900ce01fcb7393b9015607c4058402b80060264070800f00ea028c0a2806f0066017c87e80848023000400886770cea016a008c00f00560042005c0010562003c01686750056002c008c01101e5002e00180c10012002c09780db2a32212c44795fa8017002c017402ba2120382005c00900560b9c1a1888d108a027c912808f001500be0018009017a042c884813305ce00da016c003005a002400082b100b619dc8848c5d18b200bc02287a50d4e02f4aa68342808b000c09786150c0e051c00b8144806f453c1c2402d8006030406f92c3021500961d6829f01ca1fca008c003001e023400b81270c0e04ca000c0030fee004400040218106005c0e680dd230a1fb43f881a50042034a009c003035e03540754001804e00ac06580250002004c0488b4b1692201c5a34025804a009c007803700ea00340708601080a0152013c027001d00960078025004f01cc02940258fee03641ec83cf00020094009800f00f6009c5b88b550ffe2dbc5ba80ad16a20ccc0044027801e1fec4028b6d16e62d6c0568279169d00963fb80d907b200040098b4b100a2d22000c00f0fee0114000825300590006001800f008a0004047824f011a093404180eb004a01dc2508b8c804b2cc44048b2480030034007804500f200243fb80e10002014c0398509004e0adc012400181c2003c022807b00fa001400080750a12013c34e85f100ae19b40714001800607c40008073014601bc02380332ba202ba022c7f7008a01448c2805581620012029c00f00ea012a028c045002e001400f80e100a21fac284804f01860334a69877b0e45014604b80c48097003c04780f4808b0014020c0b50cda01c201ac003011a00d201ec7f701422f9c3fd8be8806f003c1788074805b0f6c06c4027805a1d22007c00f000a015401180be801f0104007800d22ca0382007c03d00822b0c1708037007a0114c168843223a0bcc01387f70142029405f8097001e008c04583e503e24cbc30a80470806104402491850cda05a2022c2f3005e00f402087f7008a003c2088ac6808b0284561403d8006009c02080eb007a021c0df815901060fd4243804a807b000c075802705e600dc17081c3244a036c42587a5238a5b6c06383f5001d009e0068003008200ac3fb80c1021645940998027014202ac56180eb01de02cc051812901ba1f5c3f68b10804f000c02080c102164594099816b025a00ac05280b7007a03ac0778053014611c4013403d8006029401b8041017a00243fb803d002e028c2318161157a0254557403d80060304085916502660b840948003017a003c022803c80830bcc020840f001f003c05f40418fee06bc050841b0081012e05d808309f20222020caf31012012a01ac0cf01d500be00181330f4a059a016c139230a02c2001c00300c2003401580c1012203fc2828013005a01d40178aaf006a16ac028402f805a01840018075002600ac0488009005e0adc559402f80c200b40018075002600ac048800d018203fc55c802f03b2141433a84ab01e20164002402d801a0304016401381ce001a001c00d0182002400b80ff0192004c00280650232054c001804105ce01140b2406181ea023c01bc061006d03d6000800681e701d4057c00102b101d603a80ae812301d40c0408180ea024202fc08100bd023e047805e80e701cc02f406180c2017a02ec02b00b9015e27c805681e300e40cf400b8b72002a077c233038d00ce019800881db025c2a24035805600d2021c083008503ae01586da81cf00ac0b840e5814a1bb2071c0a50de501c6052807081bb020c0b640db805604f2063c02b01cd02f601580e4810f00ac06d406f8056031a032c02b0179011e00b80871f65010605281d2805701bc0154037817e0012015c02b00c900ce17181588057038cc5680050056001c0008075015e029401b8041008e04cc0158007012e15140194047a39e038a020c0090056001c00082b705c600340028013008e010404e402b8056473c06e402b8056090a074c0d70009038e002801f01c3030407f40df8182044206ec013000a1a8c00b80dd0023004400b809d0c0e0462065c2b70011010602086fb0169025606583d90129011e24492fa804f011c0134037806e009a007c00f004d01162f08026807f00fc0134041808a010206ec04502750366022919881af01140d440d5a3c2009a069c277004d03465948026819f0aec01340cd86e2009a065c191004d032696a8026818b009c0228d2a8187361401340c1804e011408f40bfa3ca009a05dd685004d02e69cb8026816f0cac01340b59216009a059c903004d02c687f8026815f011407540a9a216009a053c0cb004d01ae0358026814b14c40134009808a0022050c0450e11025e1948026812b01142474091808a0b2a030c061004d023e0698026811b033c013408b8192009a044c0c5004d021e10f80268107) (ReplayFast.packedGroup 3 0x800701d100060018001000e0014095860921c5001e0008009013900160008007002e001406b809c801303b40024001800a012c0048003001e002c04680a500021fdc01f80970046034402180a7017203ac289804117a1002e00180010fee007c10180a500a603845ce8509041d002600180170072000400787f700ea00340708509009a067400a803a8003003c3fb800100120f5c0058017011e094c12c800d010201ac14f80a7015213e4b7180350079002e3fb800900d200041eb8081004d002600687f70022002400584630002004c050866f0cea)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40494 : (runProg 6 (evenMask 217) (s40494,get4 s40494 0) p40494).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1.H3 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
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
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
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
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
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
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [4, 32] 0 1 (by decide))
  have Z3906 := (m.poolC true [14] [4, 32] 0 1 (by decide))
  have Z3914 := (m.poolC true [21] [4, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [25] [4, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [28] [4, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [4, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [4, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [4, 32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 22] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4279 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4635 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 50, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [24, 58] 1 0 (by decide))
  have Z5922 := (m.poolC false [39] [24, 58] 0 1 (by decide))
  have Z5923 := (m.poolC false [39] [24, 58] 1 0 (by decide))
  have Z5926 := (m.poolC false [43] [24, 58] 0 1 (by decide))
  have Z5927 := (m.poolC false [43] [24, 58] 1 0 (by decide))
  have Z5930 := (m.poolC false [45] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [24] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [58] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [58] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6141 := (m.poolC false [6, 43] [24] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [58] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6169 := (m.poolC false [9, 12] [24] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6205 := (m.poolC false [9, 43] [24] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6259 := (m.poolC false [12, 34] [58] 0 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6265 := (m.poolC false [12, 43] [24] 0 0 (by decide))
  have Z6266 := (m.poolC false [12, 43] [24] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6273 := (m.poolC false [12, 46] [24] 0 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [24] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [58] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6465 := (m.poolC false [23, 43] [24] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6467 := (m.poolC false [23, 43] [58] 0 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [24] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [58] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6565 := (m.poolC false [33, 63] [24] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [24] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [58] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6581 := (m.poolC false [34, 46] [24] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [24] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [58] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6629 := (m.poolC false [43, 45] [24] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6631 := (m.poolC false [43, 45] [58] 0 0 (by decide))
  have Z6632 := (m.poolC false [43, 45] [58] 0 1 (by decide))
  have Z6633 := (m.poolC false [43, 46] [24] 0 0 (by decide))
  have Z6634 := (m.poolC false [43, 46] [24] 1 0 (by decide))
  have Z6635 := (m.poolC false [43, 46] [58] 0 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6641 := (m.poolC false [43, 53] [24] 0 0 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6643 := (m.poolC false [43, 53] [58] 0 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 54] [24] 0 0 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6647 := (m.poolC false [43, 54] [58] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [24] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [24] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [58] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [58] 0 1 (by decide))
  have Z6653 := (m.poolC false [45, 46] [24] 0 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6655 := (m.poolC false [45, 46] [58] 0 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6671 := (m.poolC false [45, 63] [58] 0 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6685 := (m.poolC false [46, 63] [24] 0 0 (by decide))
  have Z6687 := (m.poolC false [46, 63] [58] 0 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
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
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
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
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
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
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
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
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h8 h18 h36 h38 h44 h48 h56 h82 h85 h94 h104 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u112 := (R u48 Z2435 48)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s40494 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3271,(R (R Z7446 u44 44) u108 108),(R u1 Z3 1)⟩,⟨Z742,Z4268,Z742,Z742⟩,⟨(R u94 Z1527 94),Z5340,(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨(R Z2433 u112 112),Z6678,(R Z2433 u112 112),(R Z2433 u112 112)⟩⟩,⟨⟨Z179,Z3489,(R (R Z7748 u44 44) u108 108),Z179⟩,⟨(R u18 Z901 18),Z4628,(R u18 Z901 18),(R u18 Z901 18)⟩,⟨(R u94 Z1646 94),Z5969,(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨(R u116 (R Z2698 u100 100) 116),Z6875,(R u116 (R Z2698 u100 100) 116),(R u116 (R Z2698 u100 100) 116)⟩⟩,⟨⟨(R u65 Z450 65),Z3762,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1154,(R (R Z4879 u8 8) u56 56),Z1154,Z1154⟩,⟨(R u101 Z1901 101),(R (R Z6206 u44 44) u108 108),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u116 Z2896 116),Z7043,(R u116 Z2896 116),(R u116 Z2896 116)⟩⟩,⟨⟨(R Z613 u108 108),(R Z3992 u8 8),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u18 Z1321 18),Z5070,(R u18 Z1321 18),(R u18 Z1321 18)⟩,⟨(R Z2195 u44 44),Z6549,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨Z3105,Z7232,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z3311 u112 112),(R Z7467 u104 104),(R u65 Z25 65)⟩,⟨Z766,Z4328,Z766,Z766⟩,⟨(R u94 Z1543 94),Z5417,(R u94 Z1543 94),(R u94 Z1543 94)⟩,⟨(R u57 Z2490 57),(R Z6740 u104 104),(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨(R Z272 u38 38),Z3575,(R Z7775 u104 104),(R Z272 u38 38)⟩,⟨(R u91 Z970 91),(R Z4711 u56 56),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z6004 u44 44) u108 108),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u101 (R u85 Z2746 85) 101),Z6911,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨Z488,Z3816,Z488,Z488⟩,⟨(R u85 Z1186 85),Z4908,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u37 Z1972 37),Z6269,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 Z2936 121),(R Z7110 u104 104),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z656,Z4051,Z656,Z656⟩,⟨(R u91 Z1380 91),Z5100,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u37 Z2296 37),Z6582,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨Z3158,(R (R Z7272 u44 44) u108 108),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3353,Z7650,(R u1 Z44 1)⟩,⟨Z789,Z4424,Z789,Z789⟩,⟨(R u27 Z1565 27),Z5590,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u116 Z2570 116),Z6783,(R u116 Z2570 116),(R u116 Z2570 116)⟩⟩,⟨⟨Z335,Z3633,(R (R (R Z7802 u44 44) u104 104) u108 108),Z335⟩,⟨(R u116 Z1025 116),(R Z4762 u8 8),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1791,(R (R Z6074 u44 44) u108 108),Z1791,Z1791⟩,⟨Z2802,Z6977,Z2802,Z2802⟩⟩,⟨⟨Z512,Z3860,Z512,Z512⟩,⟨(R (R Z1225 u8 8) u56 56),Z4934,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u121 Z2093 121),Z6325,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2953 57),(R Z7146 u104 104),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z686,Z4128,Z686,Z686⟩,⟨(R u27 Z1398 27),Z5124,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u48 Z2342 48),(R Z6612 u104 104),(R u48 Z2342 48),(R u48 Z2342 48)⟩,⟨Z3196,Z7353,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3417,(R (R Z7672 u44 44) u108 108),(R u65 Z115 65)⟩,⟨(R Z827 u112 112),Z4520,(R Z827 u112 112),(R Z827 u112 112)⟩,⟨Z1615,Z5829,Z1615,Z1615⟩,⟨Z2632,Z6853,Z2632,Z2632⟩⟩,⟨⟨Z400,Z3666,(R (R Z7825 u44 44) u108 108),Z400⟩,⟨Z1095,(R Z4810 u8 8),Z1095,Z1095⟩,⟨(R u37 Z1879 37),(R (R Z6141 u44 44) u108 108),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2840,(R Z7010 u104 104),Z2840,Z2840⟩⟩,⟨⟨Z576,Z3883,Z576,Z576⟩,⟨Z1248,Z4996,Z1248,Z1248⟩,⟨Z2150,Z6486,Z2150,Z2150⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7179,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u94 Z711 94),Z4184,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R u91 Z1430 91),Z5181,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u48 Z2388 48),(R (R Z6643 u44 44) u108 108),(R u48 Z2388 48),(R u48 Z2388 48)⟩,⟨Z3241,(R (R Z7377 u44 44) u108 108),Z3241,Z3241⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u48 Z3280 48),Z7451,(R u1 Z8 1)⟩,⟨Z751,Z4279,Z751,Z751⟩,⟨(R u94 Z1531 94),Z5351,(R u94 Z1531 94),(R u94 Z1531 94)⟩,⟨(R u48 Z2439 48),Z6688,(R u48 Z2439 48),(R u48 Z2439 48)⟩⟩,⟨⟨(R Z189 u100 100),Z3515,(R (R Z7753 u44 44) u108 108),(R Z189 u100 100)⟩,⟨(R u18 Z907 18),Z4644,(R u18 Z907 18),(R u18 Z907 18)⟩,⟨Z1650,Z5992,Z1650,Z1650⟩,⟨(R u37 Z2706 37),Z6883,(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨Z463,Z3774,Z463,Z463⟩,⟨Z1158,(R Z4892 u8 8),Z1158,Z1158⟩,⟨(R u101 Z1938 101),Z6245,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R Z2909 u104 104),Z7059,(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨(R Z617 u108 108),(R Z4007 u8 8),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u94 Z1345 94),Z5075,(R u94 Z1345 94),(R u94 Z1345 94)⟩,⟨Z2214,Z6565,Z2214,Z2214⟩,⟨(R u57 Z3112 57),(R Z7257 u104 104),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3315 u112 112),(R (R Z7472 u44 44) u108 108),(R u65 Z32 65)⟩,⟨Z772,Z4352,Z772,Z772⟩,⟨(R u94 Z1547 94),(R Z5477 u56 56),(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨(R u121 Z2519 121),Z6746,(R u121 Z2519 121),(R u121 Z2519 121)⟩⟩,⟨⟨(R Z295 u69 69),Z3589,(R (R Z7780 u44 44) u108 108),(R Z295 u69 69)⟩,⟨(R u91 Z979 91),Z4724,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1755,Z6022,Z1755,Z1755⟩,⟨(R (R Z2776 u38 38) u56 56),(R Z6924 u104 104),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨Z498,Z3823,Z498,Z498⟩,⟨(R u85 Z1190 85),Z4913,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u101 Z1996 101),Z6276,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u121 Z2941 121),Z7128,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z668 u69 69),Z4064,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1384 91),Z5106,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u101 Z2310 101),Z6596,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R Z3180 u30 30),(R (R Z7277 u44 44) u108 108),(R Z3180 u30 30),(R Z3180 u30 30)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3376,Z7655,(R u65 Z65 65)⟩,⟨(R Z798 u8 8),(R Z4456 u56 56),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u27 Z1572 27),Z5602,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u116 Z2581 116),Z6787,(R u116 Z2581 116),(R u116 Z2581 116)⟩⟩,⟨⟨(R Z350 u69 69),Z3641,(R Z7807 u104 104),(R Z350 u69 69)⟩,⟨(R u116 Z1035 116),(R Z4769 u8 8),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R Z1814 u100 100),Z6080,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2806,Z6995,Z2806,Z2806⟩⟩,⟨⟨(R u91 Z541 91),Z3864,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1234,Z4949,Z1234,Z1234⟩,⟨(R u121 Z2106 121),Z6457,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2974 121),(R Z7151 u104 104),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z698,Z4135,Z698,Z698⟩,⟨(R u27 Z1402 27),Z5133,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2361,(R Z6626 u104 104),Z2361,Z2361⟩,⟨(R u94 Z3200 94),Z7357,(R u94 Z3200 94),(R u94 Z3200 94)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3437,Z7686,(R u65 Z125 65)⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z4539 u56 56),(R u18 (R u1 Z833 1) 18),(R u18 (R u1 Z833 1) 18)⟩,⟨(R Z1630 u30 30),Z5907,(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨(R u116 Z2675 116),(R Z6857 u104 104),(R u116 Z2675 116),(R u116 Z2675 116)⟩⟩,⟨⟨(R Z404 u104 104),Z3708,(R (R Z7832 u44 44) u108 108),(R Z404 u104 104)⟩,⟨(R u18 Z1114 18),(R (R Z4834 u8 8) u56 56),(R u18 Z1114 18),(R u18 Z1114 18)⟩,⟨(R u37 Z1883 37),Z6146,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2853,(R Z7015 u104 104),Z2853,Z2853⟩⟩,⟨⟨(R Z588 u44 44),Z3914,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1252,(R Z5008 u56 56),Z1252,Z1252⟩,⟨Z2162,Z6535,Z2162,Z2162⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7185,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z715,Z4212,Z715,Z715⟩,⟨(R (R Z1469 u21 21) u30 30),(R Z5189 u56 56),(R (R Z1469 u21 21) u30 30),(R (R Z1469 u21 21) u30 30)⟩,⟨Z2401,(R (R Z6647 u44 44) u108 108),Z2401,Z2401⟩,⟨Z3251,(R (R Z7382 u44 44) u108 108),Z3251,Z3251⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3294,Z7455,(R u1 Z15 1)⟩,⟨Z755,(R Z4300 u56 56),Z755,Z755⟩,⟨(R u94 Z1535 94),Z5362,(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨(R u48 Z2449 48),(R Z6723 u104 104),(R u48 Z2449 48),(R u48 Z2449 48)⟩⟩,⟨⟨(R Z193 u100 100),Z3551,Z7762,(R Z193 u100 100)⟩,⟨(R u27 Z945 27),Z4684,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1659,Z5996,Z1659,Z1659⟩,⟨(R u101 Z2729 101),Z6895,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z473,Z3786,Z473,Z473⟩,⟨(R u85 Z1176 85),(R (R Z4900 u8 8) u56 56),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R Z1957 u104 104),Z6258,(R Z1957 u104 104),(R Z1957 u104 104)⟩,⟨(R u57 Z2924 57),Z7072,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z630,(R Z4032 u8 8),Z630,Z630⟩,⟨(R u27 Z1363 27),(R Z5084 u56 56),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R Z2221 u108 108),(R Z6571 u104 104),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z3132 121),Z7263,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3321,Z7477,(R u1 Z36 1)⟩,⟨Z776,Z4364,Z776,Z776⟩,⟨(R u94 Z1551 94),(R Z5504 u56 56),(R u94 Z1551 94),(R u94 Z1551 94)⟩,⟨Z2547,Z6762,Z2547,Z2547⟩⟩,⟨⟨Z300,Z3596,Z7786,Z300⟩,⟨Z989,(R Z4734 u8 8),Z989,Z989⟩,⟨(R Z1762 u100 100),Z6041,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2781,Z6934,Z2781,Z2781⟩⟩,⟨⟨Z504,Z3833,Z504,Z504⟩,⟨Z1201,Z4919,Z1201,Z1201⟩,⟨(R u101 Z2000 101),Z6316,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u121 Z2945 121),Z7132,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z672,Z4088,Z672,Z672⟩,⟨(R u91 Z1389 91),Z5112,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u101 Z2317 101),(R (R (R Z6602 u44 44) u104 104) u108 108),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R Z3184 u30 30),Z7297,(R Z3184 u30 30),(R Z3184 u30 30)⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3384,(R Z7661 u104 104),(R Z87 u82 82)⟩,⟨Z809,Z4472,Z809,Z809⟩,⟨(R u91 Z1586 91),Z5684,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2615 u52 52),(R (R Z6841 u44 44) u108 108),(R Z2615 u52 52),(R Z2615 u52 52)⟩⟩,⟨⟨Z382,Z3652,(R Z7815 u104 104),Z382⟩,⟨(R u85 Z1072 85),(R Z4781 u8 8),(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R u36 Z1822 36),Z6105,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R Z2827 u56 56),(R Z7001 u104 104),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R u91 Z550 91),Z3874,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1239,Z4964,Z1239,Z1239⟩,⟨Z2124,(R (R Z6466 u44 44) u108 108),Z2124,Z2124⟩,⟨(R u121 Z2978 121),(R (R Z7156 u44 44) u108 108),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u94 Z703 94),Z4148,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u91 Z1422 91),Z5145,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2377 u112 112),(R (R Z6631 u44 44) u108 108),(R Z2377 u112 112),(R Z2377 u112 112)⟩,⟨(R u94 Z3204 94),Z7364,(R u94 Z3204 94),(R u94 Z3204 94)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3445,Z7736,(R u65 Z130 65)⟩,⟨(R u18 Z885 18),Z4552,(R u18 Z885 18),(R u18 Z885 18)⟩,⟨(R u94 Z1635 94),(R (R Z5927 u44 44) u108 108),(R u94 Z1635 94),(R u94 Z1635 94)⟩,⟨(R u116 Z2682 116),(R (R Z6863 u44 44) u108 108),(R u116 Z2682 116),(R u116 Z2682 116)⟩⟩,⟨⟨(R u1 Z411 1),Z3722,Z7840,(R u1 Z411 1)⟩,⟨(R u94 (R u85 Z1129 85) 94),(R Z4847 u8 8),(R u94 (R u85 Z1129 85) 94),(R u94 (R u85 Z1129 85) 94)⟩,⟨(R u101 Z1890 101),Z6170,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2857,(R (R Z7020 u44 44) u108 108),Z2857,Z2857⟩⟩,⟨⟨Z592,Z3950,Z592,Z592⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5054,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2166 u108 108),(R Z6539 u104 104),(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R (R Z3073 u44 44) u52 52),(R (R Z7195 u44 44) u108 108),(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩,⟨⟨Z724,(R Z4239 u56 56),Z724,Z724⟩,⟨(R u94 Z1476 94),(R Z5231 u56 56),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2424,(R (R Z6651 u44 44) u108 108),Z2424,Z2424⟩,⟨Z3260,Z7425,Z3260,Z3260⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3301,(R Z7462 u104 104),(R u65 Z19 65)⟩,⟨Z760,Z4308,Z760,Z760⟩,⟨(R u94 Z1539 94),(R Z5386 u56 56),(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨(R u48 (R Z2456 u44 44) 48),Z6731,(R u48 (R Z2456 u44 44) 48),(R u48 (R Z2456 u44 44) 48)⟩⟩,⟨⟨Z247,Z3569,(R Z7770 u104 104),Z247⟩,⟨(R u27 Z954 27),(R Z4696 u56 56),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z6000 u104 104),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u101 Z2738 101),Z6907,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z481,Z3792,Z481,Z481⟩,⟨Z1181,Z4904,Z1181,Z1181⟩,⟨(R u37 Z1962 37),(R Z6264 u104 104),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u121 Z2931 121),Z7076,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z643,(R Z4039 u8 8),Z643,Z643⟩,⟨(R u27 Z1374 27),Z5093,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u37 Z2285 37),(R (R Z6575 u44 44) u108 108),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z3142 121),(R Z7267 u104 104),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3339,(R Z7644 u104 104),(R u1 Z40 1)⟩,⟨(R u48 Z781 48),Z4400,(R u48 Z781 48),(R u48 Z781 48)⟩,⟨(R u27 Z1558 27),Z5523,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u18 Z2559 18),(R Z6771 u104 104),(R u18 Z2559 18),(R u18 Z2559 18)⟩⟩,⟨⟨(R Z324 u8 8),Z3616,(R (R (R Z7797 u44 44) u104 104) u108 108),(R Z324 u8 8)⟩,⟨(R u18 Z1003 18),(R (R Z4747 u8 8) u56 56),(R u18 Z1003 18),(R u18 Z1003 18)⟩,⟨(R u36 Z1773 36),Z6068,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2795,Z6940,Z2795,Z2795⟩⟩,⟨⟨Z508,Z3841,Z508,Z508⟩,⟨Z1212,Z4924,Z1212,Z1212⟩,⟨(R u57 Z2067 57),(R (R Z6321 u44 44) u108 108),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 Z2949 57),(R (R Z7138 u44 44) u108 108),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z678,Z4112,Z678,Z678⟩,⟨Z1394,Z5119,Z1394,Z1394⟩,⟨Z2329,(R Z6606 u104 104),Z2329,Z2329⟩,⟨Z3192,Z7333,Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3390,(R (R Z7667 u44 44) u108 108),(R u1 Z99 1)⟩,⟨Z817,Z4496,Z817,Z817⟩,⟨(R u91 Z1596 91),(R Z5739 u56 56),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u116 Z2623 116),(R Z6848 u104 104),(R u116 Z2623 116),(R u116 Z2623 116)⟩⟩,⟨⟨Z390,Z3660,(R (R Z7820 u44 44) u108 108),Z390⟩,⟨(R u85 (R Z1091 u69 69) 85),(R Z4801 u8 8),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R (R u36 Z1840 36) u44 44),Z6134,(R (R u36 Z1840 36) u44 44),(R (R u36 Z1840 36) u44 44)⟩,⟨Z2832,Z7006,Z2832,Z2832⟩⟩,⟨⟨(R u91 Z558 91),Z3879,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1244,(R Z4987 u56 56),Z1244,Z1244⟩,⟨Z2137,Z6470,Z2137,Z2137⟩,⟨(R u121 Z2982 121),Z7165,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u94 Z707 94),Z4172,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u91 Z1426 91),Z5162,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2381 u112 112),(R (R Z6635 u44 44) u108 108),(R Z2381 u112 112),(R Z2381 u112 112)⟩,⟨Z3233,(R Z7371 u104 104),Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3460,(R Z7742 u104 104),(R Z162 u8 8)⟩,⟨(R u18 Z894 18),(R Z4608 u56 56),(R u18 Z894 18),(R u18 Z894 18)⟩,⟨Z1642,Z5961,Z1642,Z1642⟩,⟨(R u116 Z2691 116),(R (R Z6868 u44 44) u108 108),(R u116 Z2691 116),(R u116 Z2691 116)⟩⟩,⟨⟨(R u65 Z434 65),Z3754,Z7847,(R u65 Z434 65)⟩,⟨(R u94 Z1136 94),(R Z4858 u8 8),(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨(R u101 Z1895 101),Z6198,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2889,Z7025,Z2889,Z2889⟩⟩,⟨⟨Z603,(R Z3984 u8 8),Z603,Z603⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5060,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2170,(R (R Z6543 u44 44) u108 108),Z2170,Z2170⟩,⟨(R u116 Z3089 116),Z7228,(R u116 Z3089 116),(R u116 Z3089 116)⟩⟩,⟨⟨Z733,Z4252,Z733,Z733⟩,⟨(R u94 Z1483 94),Z5255,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R Z2429 u112 112),Z6655,(R Z2429 u112 112),(R Z2429 u112 112)⟩,⟨Z3265,Z7429,Z3265,Z3265⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u48 Z3274 48),Z7447,(R u1 Z5 1)⟩,⟨Z744,Z4269,Z744,Z744⟩,⟨(R u94 Z1528 94),Z5341,(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨Z2434,Z6680,Z2434,Z2434⟩⟩,⟨⟨Z181,Z3491,(R (R Z7749 u44 44) u108 108),Z181⟩,⟨(R u18 Z904 18),(R Z4635 u56 56),(R u18 Z904 18),(R u18 Z904 18)⟩,⟨(R u94 Z1647 94),Z5981,(R u94 Z1647 94),(R u94 Z1647 94)⟩,⟨(R u116 (R Z2699 u100 100) 116),Z6876,(R u116 (R Z2699 u100 100) 116),(R u116 (R Z2699 u100 100) 116)⟩⟩,⟨⟨Z455,Z3763,Z455,Z455⟩,⟨Z1155,(R Z4882 u8 8),Z1155,Z1155⟩,⟨(R u101 (R Z1904 u69 69) 101),Z6210,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨(R u116 Z2898 116),(R Z7045 u104 104),(R u116 Z2898 116),(R u116 Z2898 116)⟩⟩,⟨⟨(R Z614 u108 108),(R Z3996 u8 8),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u18 Z1322 18),Z5072,(R u18 Z1322 18),(R u18 Z1322 18)⟩,⟨Z2207,Z6550,Z2207,Z2207⟩,⟨(R u57 Z3106 57),(R Z7249 u104 104),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3312,(R (R Z7468 u44 44) u108 108),(R u65 Z26 65)⟩,⟨Z768,Z4336,Z768,Z768⟩,⟨(R u94 Z1544 94),(R Z5427 u56 56),(R u94 Z1544 94),(R u94 Z1544 94)⟩,⟨(R u57 Z2499 57),(R (R Z6741 u44 44) u108 108),(R u57 Z2499 57),(R u57 Z2499 57)⟩⟩,⟨⟨Z287,Z3577,(R (R Z7776 u44 44) u108 108),Z287⟩,⟨(R u91 Z971 91),(R Z4712 u56 56),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1712,Z6005,Z1712,Z1712⟩,⟨Z2753,Z6917,Z2753,Z2753⟩⟩,⟨⟨Z489,Z3817,Z489,Z489⟩,⟨(R u85 Z1187 85),Z4909,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u37 Z1973 37),Z6270,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 Z2937 121),(R (R Z7111 u44 44) u108 108),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z660,Z4052,Z660,Z660⟩,⟨(R u91 Z1381 91),Z5101,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2299,Z6584,Z2299,Z2299⟩,⟨Z3166,(R (R Z7273 u44 44) u108 108),Z3166,Z3166⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3372,(R Z7652 u104 104),(R u18 (R u1 Z45 1) 18)⟩,⟨(R u48 Z790 48),Z4428,(R u48 Z790 48),(R u48 Z790 48)⟩,⟨(R u27 Z1566 27),Z5593,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2573,Z6784,Z2573,Z2573⟩⟩,⟨⟨(R Z347 u69 69),Z3635,(R Z7803 u104 104),(R Z347 u69 69)⟩,⟨Z1032,(R (R Z4764 u8 8) u56 56),Z1032,Z1032⟩,⟨Z1811,(R (R Z6075 u44 44) u108 108),Z1811,Z1811⟩,⟨Z2803,Z6992,Z2803,Z2803⟩⟩,⟨⟨(R u27 Z518 27),Z3861,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R (R Z1227 u8 8) u56 56),Z4937,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u121 Z2096 121),Z6328,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 Z2955 57),(R Z7147 u104 104),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z689,Z4131,Z689,Z689⟩,⟨(R u27 Z1399 27),Z5125,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u48 Z2345 48),(R Z6620 u104 104),(R u48 Z2345 48),(R u48 Z2345 48)⟩,⟨(R u94 Z3197 94),(R Z7354 u104 104),(R u94 Z3197 94),(R u94 Z3197 94)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3432,Z7673,(R u65 Z116 65)⟩,⟨(R Z828 u112 112),Z4524,(R Z828 u112 112),(R Z828 u112 112)⟩,⟨Z1626,(R Z5834 u56 56),Z1626,Z1626⟩,⟨Z2639,Z6854,Z2639,Z2639⟩⟩,⟨⟨(R Z401 u104 104),Z3668,(R (R Z7826 u44 44) u108 108),(R Z401 u104 104)⟩,⟨(R u18 Z1107 18),(R Z4811 u8 8),(R u18 Z1107 18),(R u18 Z1107 18)⟩,⟨(R u37 Z1880 37),(R (R Z6142 u44 44) u108 108),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2841,(R Z7011 u104 104),Z2841,Z2841⟩⟩,⟨⟨Z579,Z3886,Z579,Z579⟩,⟨Z1249,Z4997,Z1249,Z1249⟩,⟨Z2152,Z6489,Z2152,Z2152⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7180 u104 104),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z712,Z4188,Z712,Z712⟩,⟨Z1446,Z5184,Z1446,Z1446⟩,⟨(R u48 Z2389 48),(R (R Z6644 u44 44) u108 108),(R u48 Z2389 48),(R u48 Z2389 48)⟩,⟨Z3245,(R (R Z7378 u44 44) u108 108),Z3245,Z3245⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u48 Z3283 48),Z7452,(R u1 Z9 1)⟩,⟨Z752,Z4280,Z752,Z752⟩,⟨(R u94 Z1532 94),Z5352,(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨(R u48 Z2443 48),Z6713,(R u48 Z2443 48),(R u48 Z2443 48)⟩⟩,⟨⟨(R Z190 u100 100),Z3545,Z7754,(R Z190 u100 100)⟩,⟨(R u18 Z908 18),Z4648,(R u18 Z908 18),(R u18 Z908 18)⟩,⟨Z1651,Z5993,Z1651,Z1651⟩,⟨(R u37 Z2708 37),Z6886,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z469,Z3776,Z469,Z469⟩,⟨Z1167,(R (R Z4894 u8 8) u56 56),Z1167,Z1167⟩,⟨(R u101 Z1939 101),Z6246,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u57 Z2915 57),(R Z7060 u104 104),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z618,(R Z4008 u8 8),Z618,Z618⟩,⟨(R u94 Z1346 94),Z5076,(R u94 Z1346 94),(R u94 Z1346 94)⟩,⟨(R Z2217 u108 108),Z6568,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u57 Z3117 57),(R (R Z7258 u44 44) u108 108),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3316 u112 112),(R (R Z7473 u44 44) u108 108),(R u65 Z33 65)⟩,⟨Z773,(R Z4355 u56 56),Z773,Z773⟩,⟨(R u94 Z1548 94),Z5478,(R u94 Z1548 94),(R u94 Z1548 94)⟩,⟨(R u121 Z2523 121),Z6754,(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨(R Z296 u69 69),Z3591,(R (R Z7781 u44 44) u108 108),(R Z296 u69 69)⟩,⟨(R u91 Z980 91),Z4728,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z1759 u100 100),Z6024,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R (R Z2777 u38 38) u56 56),(R (R Z6925 u44 44) u108 108),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨Z499,Z3824,Z499,Z499⟩,⟨Z1193,Z4916,Z1193,Z1193⟩,⟨(R u101 Z1997 101),Z6282,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u121 Z2942 121),(R Z7129 u104 104),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z669 u69 69),Z4072,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1385 91),Z5107,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u101 Z2311 101),Z6598,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R Z3181 u30 30),Z7280,(R Z3181 u30 30),(R Z3181 u30 30)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3378,Z7657,(R u65 Z66 65)⟩,⟨Z804,Z4460,Z804,Z804⟩,⟨(R u91 Z1580 91),Z5650,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2584,(R Z6821 u104 104),Z2584,Z2584⟩⟩,⟨⟨(R Z352 u69 69),Z3642,(R Z7809 u104 104),(R Z352 u69 69)⟩,⟨(R Z1036 u82 82),(R Z4776 u8 8),(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R Z1815 u100 100),Z6081,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2821,Z6996,Z2821,Z2821⟩⟩,⟨⟨(R u91 Z544 91),Z3866,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1235,Z4950,Z1235,Z1235⟩,⟨Z2112,(R Z6461 u104 104),Z2112,Z2112⟩,⟨(R u121 Z2975 121),(R (R Z7152 u44 44) u108 108),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z699,Z4136,Z699,Z699⟩,⟨(R u27 Z1403 27),Z5135,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2362,(R Z6628 u104 104),Z2362,Z2362⟩,⟨Z3201,Z7361,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3439,(R Z7733 u104 104),(R u65 Z126 65)⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z4540 u56 56),(R u18 (R u1 Z840 1) 18),(R u18 (R u1 Z840 1) 18)⟩,⟨Z1631,(R Z5922 u104 104),Z1631,Z1631⟩,⟨(R u116 Z2677 116),(R Z6858 u104 104),(R u116 Z2677 116),(R u116 Z2677 116)⟩⟩,⟨⟨(R Z405 u104 104),Z3713,Z7834,(R Z405 u104 104)⟩,⟨(R u94 (R u85 Z1123 85) 94),(R Z4843 u8 8),(R u94 (R u85 Z1123 85) 94),(R u94 (R u85 Z1123 85) 94)⟩,⟨(R u37 Z1885 37),Z6150,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2854,(R (R Z7016 u44 44) u108 108),Z2854,Z2854⟩⟩,⟨⟨(R Z589 u44 44),Z3922,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1253,Z5049,Z1253,Z1253⟩,⟨Z2163,Z6536,Z2163,Z2163⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7190,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u94 Z716 94),Z4220,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R Z1470 u30 30),Z5191,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2408,(R (R Z6648 u44 44) u108 108),Z2408,Z2408⟩,⟨Z3257,Z7383,Z3257,Z3257⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3295,Z7459,(R u1 Z16 1)⟩,⟨Z757,Z4301,Z757,Z757⟩,⟨(R u94 Z1536 94),Z5370,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u48 Z2450 48),(R (R Z6724 u44 44) u108 108),(R u48 Z2450 48),(R u48 Z2450 48)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3563,Z7766,(R u37 (R u1 Z201 1) 37)⟩,⟨(R u27 Z947 27),Z4688,(R u27 Z947 27),(R u27 Z947 27)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5997 u104 104),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u101 Z2732 101),Z6896,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z475,Z3787,Z475,Z475⟩,⟨(R u85 Z1177 85),(R Z4901 u8 8),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u37 Z1959 37),Z6259,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u57 Z2925 57),Z7073,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z639,(R (R Z4033 u8 8) u56 56),Z639,Z639⟩,⟨(R u27 Z1364 27),Z5085,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2222,(R Z6572 u104 104),Z2222,Z2222⟩,⟨(R u121 Z3136 121),Z7264,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3327,Z7481,(R u1 Z37 1)⟩,⟨Z777,Z4368,Z777,Z777⟩,⟨(R u94 Z1552 94),(R Z5505 u56 56),(R u94 Z1552 94),(R u94 Z1552 94)⟩,⟨(R u18 Z2548 18),Z6764,(R u18 Z2548 18),(R u18 Z2548 18)⟩⟩,⟨⟨(R Z321 u8 8),Z3613,Z7789,(R Z321 u8 8)⟩,⟨(R u18 Z990 18),(R Z4735 u8 8),(R u18 Z990 18),(R u18 Z990 18)⟩,⟨Z1763,Z6054,Z1763,Z1763⟩,⟨Z2790,Z6936,Z2790,Z2790⟩⟩,⟨⟨Z505,Z3835,Z505,Z505⟩,⟨Z1202,Z4921,Z1202,Z1202⟩,⟨(R Z2009 u104 104),(R Z6317 u104 104),(R Z2009 u104 104),(R Z2009 u104 104)⟩,⟨Z2946,Z7134,Z2946,Z2946⟩⟩,⟨⟨Z673,Z4100,Z673,Z673⟩,⟨(R u91 Z1390 91),Z5113,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u101 Z2320 101),(R (R (R Z6603 u44 44) u104 104) u108 108),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3186,(R (R Z7300 u44 44) u108 108),Z3186,Z3186⟩⟩⟩,⟨⟨⟨Z88,Z3385,(R Z7662 u104 104),Z88⟩,⟨Z811,Z4480,Z811,Z811⟩,⟨(R u91 Z1590 91),Z5699,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2616 u52 52),Z6842,(R Z2616 u52 52),(R Z2616 u52 52)⟩⟩,⟨⟨Z384,Z3653,(R Z7816 u104 104),Z384⟩,⟨(R u85 Z1073 85),(R Z4782 u8 8),(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u36 Z1825 36),Z6112,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R Z2829 u56 56),(R (R Z7002 u44 44) u108 108),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R u91 Z554 91),Z3875,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1241,Z4967,Z1241,Z1241⟩,⟨Z2126,(R (R Z6467 u44 44) u108 108),Z2126,Z2126⟩,⟨(R u121 Z2979 121),(R (R Z7157 u44 44) u108 108),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z704,Z4156,Z704,Z704⟩,⟨(R u91 Z1423 91),Z5146,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2378 u112 112),(R (R Z6632 u44 44) u108 108),(R Z2378 u112 112),(R Z2378 u112 112)⟩,⟨Z3205,Z7367,Z3205,Z3205⟩⟩⟩,⟨⟨⟨Z139,Z3446,Z7739,Z139⟩,⟨(R u18 Z887 18),Z4592,(R u18 Z887 18),(R u18 Z887 18)⟩,⟨(R u94 Z1636 94),Z5930,(R u94 Z1636 94),(R u94 Z1636 94)⟩,⟨(R u116 Z2684 116),(R (R Z6864 u44 44) u108 108),(R u116 Z2684 116),(R u116 Z2684 116)⟩⟩,⟨⟨(R u1 Z415 1),Z3739,Z7841,(R u1 Z415 1)⟩,⟨(R u94 (R u85 Z1130 85) 94),(R (R Z4855 u8 8) u56 56),(R u94 (R u85 Z1130 85) 94),(R u94 (R u85 Z1130 85) 94)⟩,⟨(R u101 Z1891 101),Z6185,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2858,(R (R Z7021 u44 44) u108 108),Z2858,Z2858⟩⟩,⟨⟨Z593,(R Z3958 u56 56),Z593,Z593⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5055,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R Z2167 u108 108),(R Z6540 u104 104),(R Z2167 u108 108),(R Z2167 u108 108)⟩,⟨(R Z3074 u52 52),Z7196,(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z726,(R Z4240 u56 56),Z726,Z726⟩,⟨(R u94 Z1477 94),Z5235,(R u94 Z1477 94),(R u94 Z1477 94)⟩,⟨Z2425,(R (R Z6652 u44 44) u108 108),Z2425,Z2425⟩,⟨Z3262,(R Z7426 u104 104),Z3262,Z3262⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3303,(R Z7463 u104 104),(R u65 Z21 65)⟩,⟨Z761,Z4312,Z761,Z761⟩,⟨(R u94 Z1540 94),Z5388,(R u94 Z1540 94),(R u94 Z1540 94)⟩,⟨(R u48 (R Z2457 u44 44) 48),Z6732,(R u48 (R Z2457 u44 44) 48),(R u48 (R Z2457 u44 44) 48)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3570,(R Z7771 u104 104),(R (R Z269 u8 8) u38 38)⟩,⟨(R u27 Z956 27),Z4700,(R u27 Z956 27),(R u27 Z956 27)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z6001 u44 44) u108 108),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u101 Z2740 101),Z6908,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z484,Z3810,Z484,Z484⟩,⟨Z1182,Z4905,Z1182,Z1182⟩,⟨(R u37 Z1969 37),(R (R Z6265 u44 44) u108 108),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u121 Z2932 121),Z7079,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z644,(R Z4040 u8 8),Z644,Z644⟩,⟨(R u27 Z1377 27),Z5094,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u37 Z2287 37),(R (R Z6576 u44 44) u108 108),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u121 Z3143 121),(R Z7269 u104 104),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3341,(R (R Z7645 u44 44) u108 108),(R u18 (R u1 Z41 1) 18)⟩,⟨Z783,(R Z4407 u56 56),Z783,Z783⟩,⟨(R u27 Z1559 27),Z5526,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u18 Z2560 18),(R (R Z6772 u44 44) u108 108),(R u18 Z2560 18),(R u18 Z2560 18)⟩⟩,⟨⟨Z331,Z3619,(R (R (R Z7798 u44 44) u104 104) u108 108),Z331⟩,⟨(R Z1014 u52 52),(R Z4751 u8 8),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u36 Z1774 36),(R Z6070 u104 104),(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨Z2797,Z6972,Z2797,Z2797⟩⟩,⟨⟨Z509,Z3854,Z509,Z509⟩,⟨(R Z1222 u8 8),Z4925,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u57 Z2070 57),(R (R Z6322 u44 44) u108 108),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u57 Z2950 57),Z7139,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z680,Z4116,Z680,Z680⟩,⟨(R u27 Z1395 27),Z5121,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u48 Z2332 48),(R Z6608 u104 104),(R u48 Z2332 48),(R u48 Z2332 48)⟩,⟨(R u94 Z3193 94),Z7334,(R u94 Z3193 94),(R u94 Z3193 94)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3412,(R (R Z7668 u44 44) u108 108),(R u1 Z100 1)⟩,⟨Z820,(R Z4500 u56 56),Z820,Z820⟩,⟨(R u91 Z1597 91),(R Z5747 u56 56),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u116 Z2626 116),(R (R Z6849 u44 44) u108 108),(R u116 Z2626 116),(R u116 Z2626 116)⟩⟩,⟨⟨Z391,Z3661,(R (R Z7821 u44 44) u108 108),Z391⟩,⟨(R u85 (R Z1092 u69 69) 85),(R Z4802 u8 8),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R (R (R u36 Z1842 36) u44 44) u52 52),(R Z6138 u104 104),(R (R (R u36 Z1842 36) u44 44) u52 52),(R (R (R u36 Z1842 36) u44 44) u52 52)⟩,⟨Z2834,Z7007,Z2834,Z2834⟩⟩,⟨⟨Z560,Z3880,Z560,Z560⟩,⟨Z1245,Z4988,Z1245,Z1245⟩,⟨(R Z2138 u44 44),Z6473,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨Z2998,Z7166,Z2998,Z2998⟩⟩,⟨⟨Z708,(R Z4175 u56 56),Z708,Z708⟩,⟨(R u91 Z1427 91),Z5167,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2382,(R (R Z6636 u44 44) u108 108),Z2382,Z2382⟩,⟨Z3234,(R Z7372 u104 104),Z3234,Z3234⟩⟩⟩,⟨⟨⟨Z172,Z3463,(R Z7743 u104 104),Z172⟩,⟨(R u18 Z896 18),Z4612,(R u18 Z896 18),(R u18 Z896 18)⟩,⟨(R u94 Z1643 94),Z5962,(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨(R u116 (R Z2694 u100 100) 116),Z6869,(R u116 (R Z2694 u100 100) 116),(R u116 (R Z2694 u100 100) 116)⟩⟩,⟨⟨(R u65 Z437 65),Z3756,Z7848,(R u65 Z437 65)⟩,⟨Z1137,(R Z4870 u8 8),Z1137,Z1137⟩,⟨(R u101 Z1896 101),(R Z6201 u104 104),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u116 Z2890 116),Z7026,(R u116 Z2890 116),(R u116 Z2890 116)⟩⟩,⟨⟨Z605,(R Z3987 u8 8),Z605,Z605⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5061,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2181,(R (R Z6544 u44 44) u108 108),Z2181,Z2181⟩,⟨(R u116 Z3093 116),Z7229,(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨Z735,Z4255,Z735,Z735⟩,⟨(R u85 Z1487 85),Z5256,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R Z2430 u112 112),Z6664,(R Z2430 u112 112),(R Z2430 u112 112)⟩,⟨(R u48 Z3267 48),Z7431,(R u48 Z3267 48),(R u48 Z3267 48)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u48 Z3276 48),Z7448,(R u1 Z6 1)⟩,⟨Z747,Z4271,Z747,Z747⟩,⟨(R u94 Z1529 94),Z5349,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u48 Z2437 48),Z6685,(R u48 Z2437 48),(R u48 Z2437 48)⟩⟩,⟨⟨Z184,Z3495,(R (R Z7751 u44 44) u108 108),Z184⟩,⟨(R u18 Z905 18),(R Z4636 u56 56),(R u18 Z905 18),(R u18 Z905 18)⟩,⟨(R u94 Z1648 94),Z5982,(R u94 Z1648 94),(R u94 Z1648 94)⟩,⟨Z2700,Z6877,Z2700,Z2700⟩⟩,⟨⟨Z459,Z3765,Z459,Z459⟩,⟨Z1156,(R (R Z4890 u8 8) u56 56),Z1156,Z1156⟩,⟨(R u101 Z1936 101),Z6226,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2900,(R (R Z7046 u44 44) u108 108),Z2900,Z2900⟩⟩,⟨⟨(R Z615 u108 108),(R Z4000 u8 8),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u18 Z1327 18),Z5073,(R u18 Z1327 18),(R u18 Z1327 18)⟩,⟨Z2209,Z6558,Z2209,Z2209⟩,⟨(R u57 Z3110 57),(R (R Z7250 u44 44) u108 108),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z3313 u112 112),(R (R Z7469 u44 44) u108 108),(R u65 Z27 65)⟩,⟨Z770,Z4340,Z770,Z770⟩,⟨(R u94 Z1545 94),Z5455,(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨Z2511,Z6742,Z2511,Z2511⟩⟩,⟨⟨Z289,Z3578,(R (R Z7777 u44 44) u108 108),Z289⟩,⟨(R u91 Z973 91),(R Z4716 u56 56),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u36 Z1726 36),Z6006,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2758,Z6922,Z2758,Z2758⟩⟩,⟨⟨Z496,Z3818,Z496,Z496⟩,⟨(R u85 Z1188 85),Z4910,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u37 Z1974 37),Z6272,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2939 121),Z7113,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z665 u69 69),Z4056,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1382 91),Z5102,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u101 Z2304 101),Z6590,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3172,(R (R Z7275 u44 44) u108 108),Z3172,Z3172⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3373,(R (R Z7653 u44 44) u108 108),(R u65 Z62 65)⟩,⟨(R u48 Z793 48),Z4436,(R u48 Z793 48),(R u48 Z793 48)⟩,⟨(R u27 Z1570 27),Z5595,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u116 Z2578 116),(R Z6785 u104 104),(R u116 Z2578 116),(R u116 Z2578 116)⟩⟩,⟨⟨(R Z348 u69 69),Z3637,(R Z7805 u104 104),(R Z348 u69 69)⟩,⟨(R u116 Z1033 116),(R Z4765 u8 8),(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R Z1812 u100 100),(R (R Z6076 u44 44) u108 108),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2804,(R Z6993 u104 104),Z2804,Z2804⟩⟩,⟨⟨(R u27 Z522 27),Z3862,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1230,Z4940,Z1230,Z1230⟩,⟨(R u121 Z2100 121),Z6329,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 Z2956 57),(R Z7149 u104 104),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R Z694 u30 30),Z4132,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u27 Z1400 27),Z5129,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2348,(R Z6622 u104 104),Z2348,Z2348⟩,⟨Z3198,(R (R Z7355 u44 44) u108 108),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3433,Z7679,(R u65 Z117 65)⟩,⟨(R Z829 u112 112),Z4532,(R Z829 u112 112),(R Z829 u112 112)⟩,⟨(R Z1628 u30 30),(R Z5865 u56 56),(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨Z2646,Z6855,Z2646,Z2646⟩⟩,⟨⟨(R Z402 u104 104),Z3670,(R (R Z7830 u44 44) u108 108),(R Z402 u104 104)⟩,⟨(R u18 Z1108 18),(R Z4812 u8 8),(R u18 Z1108 18),(R u18 Z1108 18)⟩,⟨(R u37 Z1881 37),(R (R Z6144 u44 44) u108 108),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2842,(R Z7013 u104 104),Z2842,Z2842⟩⟩,⟨⟨Z586,Z3902,Z586,Z586⟩,⟨Z1250,Z4999,Z1250,Z1250⟩,⟨Z2160,Z6533,Z2160,Z2160⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7181 u44 44) u108 108),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u94 Z713 94),Z4196,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨Z1447,Z5185,Z1447,Z1447⟩,⟨(R u48 Z2392 48),(R (R Z6645 u44 44) u108 108),(R u48 Z2392 48),(R u48 Z2392 48)⟩,⟨Z3246,(R (R Z7380 u44 44) u108 108),Z3246,Z3246⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3291,(R Z7453 u104 104),(R u1 Z10 1)⟩,⟨Z753,Z4292,Z753,Z753⟩,⟨(R u94 Z1533 94),Z5360,(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R u48 Z2444 48),Z6721,(R u48 Z2444 48),(R u48 Z2444 48)⟩⟩,⟨⟨(R Z191 u100 100),Z3546,Z7756,(R Z191 u100 100)⟩,⟨(R u18 Z909 18),Z4676,(R u18 Z909 18),(R u18 Z909 18)⟩,⟨Z1652,Z5994,Z1652,Z1652⟩,⟨(R u37 Z2712 37),(R Z6893 u104 104),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨Z471,Z3780,Z471,Z471⟩,⟨Z1168,(R (R Z4898 u8 8) u56 56),Z1168,Z1168⟩,⟨(R u101 Z1940 101),Z6254,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u57 Z2917 57),(R (R Z7061 u44 44) u108 108),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z621,(R Z4020 u8 8),Z621,Z621⟩,⟨(R u94 Z1352 94),Z5077,(R u94 Z1352 94),(R u94 Z1352 94)⟩,⟨(R Z2219 u108 108),(R Z6569 u104 104),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u57 Z3118 57),Z7259,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3317,Z7474,(R (R u65 Z34 65) u69 69)⟩,⟨Z774,(R Z4356 u56 56),Z774,Z774⟩,⟨(R u94 Z1549 94),Z5479,(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨Z2537,(R Z6756 u104 104),Z2537,Z2537⟩⟩,⟨⟨(R Z297 u69 69),Z3593,Z7782,(R Z297 u69 69)⟩,⟨(R u91 Z982 91),Z4732,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R Z1760 u100 100),Z6025,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R Z2778 u38 38),Z6926,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z500,Z3825,Z500,Z500⟩,⟨Z1194,(R Z4917 u56 56),Z1194,Z1194⟩,⟨(R u101 Z1998 101),Z6285,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u121 Z2943 121),(R (R Z7130 u44 44) u108 108),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z670 u69 69),Z4076,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1387 91),Z5110,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u101 Z2313 101),Z6600,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R Z3182 u30 30),Z7281,(R Z3182 u30 30),(R Z3182 u30 30)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3380,Z7658,(R u65 Z68 65)⟩,⟨Z805,Z4464,Z805,Z805⟩,⟨(R u91 Z1584 91),Z5674,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2592 u82 82),(R (R Z6822 u44 44) u108 108),(R Z2592 u82 82),(R Z2592 u82 82)⟩⟩,⟨⟨Z380,Z3644,(R Z7810 u104 104),Z380⟩,⟨(R u85 Z1069 85),(R Z4778 u8 8),(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨Z1817,Z6094,Z1817,Z1817⟩,⟨Z2824,Z6999,Z2824,Z2824⟩⟩,⟨⟨(R u91 Z546 91),Z3868,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1236,(R Z4962 u56 56),Z1236,Z1236⟩,⟨Z2117,(R Z6462 u104 104),Z2117,Z2117⟩,⟨(R u121 Z2976 121),(R (R Z7153 u44 44) u108 108),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u94 Z700 94),Z4140,(R u94 Z700 94),(R u94 Z700 94)⟩,⟨(R u27 Z1404 27),Z5136,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2374,(R (R Z6629 u44 44) u108 108),Z2374,Z2374⟩,⟨(R u94 Z3202 94),(R Z7362 u104 104),(R u94 Z3202 94),(R u94 Z3202 94)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3441,(R (R Z7734 u44 44) u108 108),(R u65 Z127 65)⟩,⟨(R u85 (R u65 Z868 65) 85),Z4544,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R Z1632 u30 30),(R Z5923 u104 104),(R Z1632 u30 30),(R Z1632 u30 30)⟩,⟨(R u116 Z2678 116),(R Z6860 u104 104),(R u116 Z2678 116),(R u116 Z2678 116)⟩⟩,⟨⟨Z406,Z3716,Z7835,Z406⟩,⟨(R u85 Z1124 85),(R (R Z4845 u8 8) u56 56),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R (R u37 Z1888 37) u38 38),Z6166,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2855,(R (R Z7017 u44 44) u108 108),Z2855,Z2855⟩⟩,⟨⟨(R Z590 u44 44),Z3926,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1254,(R Z5051 u56 56),Z1254,Z1254⟩,⟨(R Z2164 u108 108),(R Z6537 u104 104),(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7192,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u94 Z717 94),Z4224,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R (R Z1472 u21 21) u30 30),(R Z5204 u56 56),(R (R Z1472 u21 21) u30 30),(R (R Z1472 u21 21) u30 30)⟩,⟨Z2420,(R (R Z6649 u44 44) u108 108),Z2420,Z2420⟩,⟨Z3258,Z7385,Z3258,Z3258⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3297,Z7460,(R u1 Z17 1)⟩,⟨Z758,Z4303,Z758,Z758⟩,⟨(R u94 Z1537 94),Z5371,(R u94 Z1537 94),(R u94 Z1537 94)⟩,⟨(R u48 Z2451 48),Z6725,(R u48 Z2451 48),(R u48 Z2451 48)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3564,Z7768,(R u37 (R u1 Z207 1) 37)⟩,⟨(R u27 Z951 27),Z4692,(R u27 Z951 27),(R u27 Z951 27)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5998 u104 104),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u101 Z2734 101),Z6901,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z478,Z3789,Z478,Z478⟩,⟨(R u85 Z1178 85),(R Z4902 u8 8),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u37 Z1960 37),(R Z6261 u104 104),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u57 Z2929 57),(R Z7074 u104 104),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z640,(R (R Z4035 u8 8) u56 56),Z640,Z640⟩,⟨(R u27 Z1365 27),Z5086,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2276,(R (R Z6573 u44 44) u108 108),Z2276,Z2276⟩,⟨(R u121 Z3137 121),(R (R (R Z7265 u44 44) u104 104) u108 108),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3333,Z7482,(R u18 (R u1 Z38 1) 18)⟩,⟨Z778,Z4372,Z778,Z778⟩,⟨Z1553,Z5507,Z1553,Z1553⟩,⟨(R u18 Z2551 18),Z6769,(R u18 Z2551 18),(R u18 Z2551 18)⟩⟩,⟨⟨(R Z322 u8 8),Z3614,Z7790,(R Z322 u8 8)⟩,⟨(R u18 Z1000 18),(R Z4736 u8 8),(R u18 Z1000 18),(R u18 Z1000 18)⟩,⟨Z1765,Z6062,Z1765,Z1765⟩,⟨Z2792,(R Z6938 u104 104),Z2792,Z2792⟩⟩,⟨⟨Z506,Z3837,Z506,Z506⟩,⟨Z1203,Z4922,Z1203,Z1203⟩,⟨(R u48 (R u36 Z2016 36) 48),(R Z6318 u104 104),(R u48 (R u36 Z2016 36) 48),(R u48 (R u36 Z2016 36) 48)⟩,⟨(R u57 Z2947 57),Z7136,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z675,(R Z4107 u56 56),Z675,Z675⟩,⟨(R u91 Z1392 91),Z5115,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u101 Z2322 101),(R (R (R Z6604 u44 44) u104 104) u108 108),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3187,Z7301,Z3187,Z3187⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3386,(R Z7664 u104 104),(R u1 Z89 1)⟩,⟨Z814,Z4484,Z814,Z814⟩,⟨(R u91 Z1591 91),Z5705,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2618 u52 52),Z6843,(R Z2618 u52 52),(R Z2618 u52 52)⟩⟩,⟨⟨Z385,Z3654,(R Z7817 u104 104),Z385⟩,⟨(R u85 Z1079 85),(R Z4783 u8 8),(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨(R u36 Z1831 36),Z6122,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R Z2830 u56 56),Z7003,(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R u91 Z555 91),Z3876,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1242,Z4977,Z1242,Z1242⟩,⟨Z2134,(R (R Z6468 u44 44) u108 108),Z2134,Z2134⟩,⟨(R u121 Z2980 121),Z7158,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u94 Z705 94),Z4160,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u91 Z1424 91),Z5147,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2379 u112 112),(R (R Z6633 u44 44) u108 108),(R Z2379 u112 112),(R Z2379 u112 112)⟩,⟨Z3211,Z7368,Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z141,Z3449,Z7740,Z141⟩,⟨(R u18 Z888 18),Z4600,(R u18 Z888 18),(R u18 Z888 18)⟩,⟨Z1640,Z5954,Z1640,Z1640⟩,⟨(R u116 Z2686 116),(R (R Z6866 u44 44) u108 108),(R u116 Z2686 116),(R u116 Z2686 116)⟩⟩,⟨⟨(R u1 Z417 1),Z3746,Z7842,(R u1 Z417 1)⟩,⟨(R u85 Z1131 85),(R Z4856 u8 8),(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u101 Z1892 101),Z6186,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u116 Z2886 116),Z7022,(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨Z596,(R Z3979 u8 8),Z596,Z596⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5056,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2168,(R (R Z6541 u44 44) u108 108),Z2168,Z2168⟩,⟨(R (R Z3076 u44 44) u52 52),Z7199,(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨Z728,Z4244,Z728,Z728⟩,⟨(R u94 (R u85 Z1481 85) 94),Z5244,(R u94 (R u85 Z1481 85) 94),(R u94 (R u85 Z1481 85) 94)⟩,⟨Z2427,Z6653,Z2427,Z2427⟩,⟨Z3263,(R (R Z7427 u44 44) u108 108),Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3305,(R Z7465 u104 104),(R u65 Z22 65)⟩,⟨Z764,Z4320,Z764,Z764⟩,⟨(R u94 Z1541 94),Z5415,(R u94 Z1541 94),(R u94 Z1541 94)⟩,⟨(R u48 (R Z2458 u44 44) 48),Z6738,(R u48 (R Z2458 u44 44) 48),(R u48 (R Z2458 u44 44) 48)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3572,(R Z7773 u104 104),(R (R Z270 u8 8) u38 38)⟩,⟨(R u91 Z964 91),Z4704,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z6002 u44 44) u108 108),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u101 (R u85 Z2742 85) 101),(R Z6909 u104 104),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨Z485,Z3811,Z485,Z485⟩,⟨Z1183,Z4906,Z1183,Z1183⟩,⟨(R u37 Z1970 37),(R (R Z6266 u44 44) u108 108),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u121 Z2933 121),Z7080,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z647,(R Z4044 u8 8),Z647,Z647⟩,⟨(R u91 Z1378 91),Z5096,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u37 Z2291 37),Z6577,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z3144 121),(R Z7270 u104 104),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3351,Z7646,(R u1 Z42 1)⟩,⟨(R u48 Z784 48),Z4412,(R u48 Z784 48),(R u48 Z784 48)⟩,⟨(R u27 Z1560 27),Z5529,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2562 u52 52),Z6773,(R Z2562 u52 52),(R Z2562 u52 52)⟩⟩,⟨⟨Z332,Z3620,(R (R (R Z7800 u44 44) u104 104) u108 108),Z332⟩,⟨Z1021,(R Z4757 u8 8),Z1021,Z1021⟩,⟨(R u36 Z1775 36),(R Z6072 u104 104),(R u36 Z1775 36),(R u36 Z1775 36)⟩,⟨Z2800,(R Z6974 u104 104),Z2800,Z2800⟩⟩,⟨⟨Z510,Z3858,Z510,Z510⟩,⟨(R Z1223 u56 56),Z4932,(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R u57 Z2083 57),(R (R Z6323 u44 44) u108 108),(R u57 Z2083 57),(R u57 Z2083 57)⟩,⟨(R u57 Z2951 57),Z7142,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z682,Z4124,Z682,Z682⟩,⟨(R u27 Z1396 27),Z5122,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2335,(R Z6609 u104 104),Z2335,Z2335⟩,⟨(R u94 Z3194 94),(R Z7335 u104 104),(R u94 Z3194 94),(R u94 Z3194 94)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3413,(R (R Z7670 u44 44) u108 108),(R u1 Z101 1)⟩,⟨(R Z825 u112 112),Z4504,(R Z825 u112 112),(R Z825 u112 112)⟩,⟨(R u91 Z1598 91),(R Z5748 u56 56),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u116 Z2627 116),Z6850,(R u116 Z2627 116),(R u116 Z2627 116)⟩⟩,⟨⟨Z393,Z3663,(R (R Z7822 u44 44) u108 108),Z393⟩,⟨(R u85 (R Z1093 u69 69) 85),(R Z4807 u8 8),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R (R (R u36 Z1843 36) u44 44) u52 52),(R Z6139 u104 104),(R (R (R u36 Z1843 36) u44 44) u52 52),(R (R (R u36 Z1843 36) u44 44) u52 52)⟩,⟨Z2836,Z7008,Z2836,Z2836⟩⟩,⟨⟨Z565,Z3881,Z565,Z565⟩,⟨Z1246,Z4989,Z1246,Z1246⟩,⟨(R Z2140 u44 44),Z6474,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨Z2999,Z7173,Z2999,Z2999⟩⟩,⟨⟨(R u94 Z709 94),(R Z4176 u56 56),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R u91 Z1428 91),Z5171,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u48 Z2385 48),(R (R Z6641 u44 44) u108 108),(R u48 Z2385 48),(R u48 Z2385 48)⟩,⟨Z3239,(R Z7375 u104 104),Z3239,Z3239⟩⟩⟩,⟨⟨⟨Z175,Z3465,(R Z7745 u104 104),Z175⟩,⟨(R u18 Z898 18),Z4616,(R u18 Z898 18),(R u18 Z898 18)⟩,⟨(R u94 Z1644 94),Z5965,(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R u116 (R Z2696 u100 100) 116),Z6871,(R u116 (R Z2696 u100 100) 116),(R u116 (R Z2696 u100 100) 116)⟩⟩,⟨⟨(R u65 Z441 65),Z3758,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u94 Z1141 94),(R (R Z4872 u8 8) u56 56),(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨(R u101 Z1898 101),(R Z6202 u104 104),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u116 Z2892 116),Z7029,(R u116 Z2892 116),(R u116 Z2892 116)⟩⟩,⟨⟨Z608,(R Z3988 u8 8),Z608,Z608⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5065,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2193 u44 44),Z6546,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u116 Z3096 116),(R Z7230 u104 104),(R u116 Z3096 116),(R u116 Z3096 116)⟩⟩,⟨⟨Z738,Z4256,Z738,Z738⟩,⟨(R u85 Z1488 85),(R Z5264 u56 56),(R u85 Z1488 85),(R u85 Z1488 85)⟩,⟨(R Z2431 u112 112),Z6671,(R Z2431 u112 112),(R Z2431 u112 112)⟩,⟨Z3268,Z7432,Z3268,Z3268⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3277,Z7450,(R u1 Z7 1)⟩,⟨Z749,Z4272,Z749,Z749⟩,⟨(R u94 Z1530 94),Z5350,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u48 Z2438 48),Z6687,(R u48 Z2438 48),(R u48 Z2438 48)⟩⟩,⟨⟨Z188,Z3496,(R (R Z7752 u44 44) u108 108),Z188⟩,⟨(R u18 Z906 18),Z4640,(R u18 Z906 18),(R u18 Z906 18)⟩,⟨Z1649,Z5990,Z1649,Z1649⟩,⟨(R u37 Z2703 37),Z6881,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z462,Z3773,Z462,Z462⟩,⟨Z1157,(R Z4891 u8 8),Z1157,Z1157⟩,⟨(R u101 Z1937 101),Z6233,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u116 Z2903 116),Z7058,(R u116 Z2903 116),(R u116 Z2903 116)⟩⟩,⟨⟨(R Z616 u108 108),(R Z4004 u8 8),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R Z1330 u30 30),Z5074,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨Z2211,Z6562,Z2211,Z2211⟩,⟨(R u57 Z3111 57),Z7251,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3314 u112 112),(R (R Z7471 u44 44) u108 108),(R u65 Z31 65)⟩,⟨Z771,Z4348,Z771,Z771⟩,⟨(R u94 Z1546 94),(R Z5460 u56 56),(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨(R u121 Z2516 121),Z6745,(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨(R Z294 u69 69),Z3579,(R (R Z7779 u44 44) u108 108),(R Z294 u69 69)⟩,⟨(R u91 Z977 91),(R Z4720 u56 56),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R Z1737 u38 38),Z6010,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2771,Z6923,Z2771,Z2771⟩⟩,⟨⟨Z497,Z3820,Z497,Z497⟩,⟨(R u85 Z1189 85),Z4912,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u101 Z1995 101),Z6273,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u121 Z2940 121),Z7116,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z666 u69 69),Z4063,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1383 91),Z5103,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u101 Z2307 101),Z6594,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3175,(R (R Z7276 u44 44) u108 108),Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3375,Z7654,(R u65 Z63 65)⟩,⟨(R u48 Z796 48),Z4448,(R u48 Z796 48),(R u48 Z796 48)⟩,⟨(R u27 Z1571 27),Z5596,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u116 Z2579 116),(R (R Z6786 u44 44) u108 108),(R u116 Z2579 116),(R u116 Z2579 116)⟩⟩,⟨⟨(R Z349 u69 69),Z3639,(R Z7806 u104 104),(R Z349 u69 69)⟩,⟨(R u116 Z1034 116),(R Z4766 u8 8),(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R Z1813 u100 100),Z6077,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2805,(R (R Z6994 u44 44) u108 108),Z2805,Z2805⟩⟩,⟨⟨(R u27 Z531 27),Z3863,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1233,Z4941,Z1233,Z1233⟩,⟨(R u121 Z2102 121),Z6454,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2973 121),(R Z7150 u104 104),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z695 u30 30),Z4133,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u27 Z1401 27),Z5130,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R Z2354 u38 38),(R Z6624 u104 104),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u94 Z3199 94),Z7356,(R u94 Z3199 94),(R u94 Z3199 94)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3434,Z7680,(R u65 Z118 65)⟩,⟨Z830,Z4536,Z830,Z830⟩,⟨(R Z1629 u30 30),(R Z5869 u56 56),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u116 Z2674 116),(R (R (R Z6856 u44 44) u104 104) u108 108),(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨(R Z403 u104 104),Z3706,(R (R Z7831 u44 44) u108 108),(R Z403 u104 104)⟩,⟨Z1111,(R (R Z4822 u8 8) u56 56),Z1111,Z1111⟩,⟨(R u37 Z1882 37),Z6145,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2850,(R Z7014 u104 104),Z2850,Z2850⟩⟩,⟨⟨(R Z587 u44 44),Z3906,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1251,Z5000,Z1251,Z1251⟩,⟨Z2161,Z6534,Z2161,Z2161⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7182,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u94 Z714 94),Z4204,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R (R Z1468 u21 21) u30 30),(R Z5188 u56 56),(R (R Z1468 u21 21) u30 30),(R (R Z1468 u21 21) u30 30)⟩,⟨Z2398,(R (R Z6646 u44 44) u108 108),Z2398,Z2398⟩,⟨Z3247,(R (R Z7381 u44 44) u108 108),Z3247,Z3247⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3292,(R (R Z7454 u44 44) u108 108),(R u1 Z11 1)⟩,⟨Z754,Z4296,Z754,Z754⟩,⟨(R u94 Z1534 94),Z5361,(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨(R u48 Z2445 48),Z6722,(R u48 Z2445 48),(R u48 Z2445 48)⟩⟩,⟨⟨(R Z192 u100 100),Z3550,Z7761,(R Z192 u100 100)⟩,⟨(R u27 Z941 27),(R Z4680 u56 56),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1657,Z5995,Z1657,Z1657⟩,⟨(R u37 Z2714 37),(R (R Z6894 u44 44) u108 108),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z472,Z3784,Z472,Z472⟩,⟨(R u85 Z1175 85),(R (R Z4899 u8 8) u56 56),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u101 Z1941 101),Z6257,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u57 Z2923 57),Z7070,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z628,(R Z4028 u8 8),Z628,Z628⟩,⟨(R Z1357 u82 82),Z5079,(R Z1357 u82 82),(R Z1357 u82 82)⟩,⟨(R Z2220 u108 108),(R Z6570 u104 104),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u57 Z3123 57),Z7262,(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩⟩,⟨⟨⟨Z35,Z3319,Z7476,Z35⟩,⟨Z775,Z4360,Z775,Z775⟩,⟨(R u94 Z1550 94),(R Z5503 u56 56),(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨Z2541,(R (R Z6757 u44 44) u108 108),Z2541,Z2541⟩⟩,⟨⟨(R Z298 u69 69),Z3595,Z7785,(R Z298 u69 69)⟩,⟨Z985,(R Z4733 u8 8),Z985,Z985⟩,⟨(R Z1761 u100 100),Z6030,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R (R Z2779 u38 38) u56 56),Z6931,(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨Z501,Z3830,Z501,Z501⟩,⟨Z1199,Z4918,Z1199,Z1199⟩,⟨(R u101 Z1999 101),Z6310,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u121 Z2944 121),Z7131,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z671,Z4080,Z671,Z671⟩,⟨(R u91 Z1388 91),(R Z5111 u56 56),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u101 Z2316 101),(R (R (R Z6601 u44 44) u104 104) u108 108),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R Z3183 u30 30),Z7286,(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3382,(R (R (R Z7660 u44 44) u104 104) u108 108),(R u65 Z70 65)⟩,⟨Z808,Z4468,Z808,Z808⟩,⟨(R u91 Z1585 91),Z5675,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2594,(R Z6840 u104 104),Z2594,Z2594⟩⟩,⟨⟨Z381,Z3645,(R Z7811 u104 104),Z381⟩,⟨(R u85 Z1070 85),(R (R Z4780 u8 8) u56 56),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u36 Z1819 36),Z6101,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2825,Z7000,Z2825,Z2825⟩⟩,⟨⟨(R u91 Z548 91),Z3873,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1237,Z4963,Z1237,Z1237⟩,⟨Z2122,(R (R Z6465 u44 44) u108 108),Z2122,Z2122⟩,⟨(R u121 Z2977 121),(R (R Z7155 u44 44) u108 108),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z701,Z4144,Z701,Z701⟩,⟨(R u91 Z1421 91),(R Z5144 u56 56),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2376 u112 112),(R (R Z6630 u44 44) u108 108),(R Z2376 u112 112),(R Z2376 u112 112)⟩,⟨(R u94 Z3203 94),(R (R Z7363 u44 44) u108 108),(R u94 Z3203 94),(R u94 Z3203 94)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3443,Z7735,(R u65 Z129 65)⟩,⟨(R u85 (R u65 Z875 65) 85),Z4548,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u94 Z1634 94),(R (R Z5926 u44 44) u108 108),(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨(R u116 Z2680 116),(R Z6861 u104 104),(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨(R u1 Z408 1),Z3718,Z7836,(R u1 Z408 1)⟩,⟨(R u85 Z1125 85),(R Z4846 u8 8),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u101 Z1889 101),Z6169,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2856,(R (R Z7019 u44 44) u108 108),Z2856,Z2856⟩⟩,⟨⟨(R Z591 u44 44),Z3930,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5052 u56 56),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2165 u108 108),(R Z6538 u104 104),(R Z2165 u108 108),(R Z2165 u108 108)⟩,⟨Z3052,(R Z7194 u104 104),Z3052,Z3052⟩⟩,⟨⟨Z719,Z4232,Z719,Z719⟩,⟨(R u94 (R u85 Z1475 85) 94),(R Z5218 u56 56),(R u94 (R u85 Z1475 85) 94),(R u94 (R u85 Z1475 85) 94)⟩,⟨Z2421,(R (R Z6650 u44 44) u108 108),Z2421,Z2421⟩,⟨Z3259,Z7424,Z3259,Z3259⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3299,(R (R (R Z7461 u44 44) u104 104) u108 108),(R u1 Z18 1)⟩,⟨Z759,Z4304,Z759,Z759⟩,⟨(R u94 Z1538 94),Z5372,(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨(R u48 Z2455 48),Z6726,(R u48 Z2455 48),(R u48 Z2455 48)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3566,(R (R (R Z7769 u44 44) u104 104) u108 108),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u27 Z953 27),(R Z4695 u56 56),(R u27 Z953 27),(R u27 Z953 27)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z5999 u104 104),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u101 (R u85 Z2736 85) 101),Z6902,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨Z480,Z3791,Z480,Z480⟩,⟨Z1180,(R Z4903 u8 8),Z1180,Z1180⟩,⟨(R u37 Z1961 37),(R Z6262 u104 104),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u121 Z2930 121),(R (R Z7075 u44 44) u108 108),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z642,(R (R Z4036 u8 8) u56 56),Z642,Z642⟩,⟨(R u27 Z1371 27),Z5090,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u37 Z2278 37),(R (R Z6574 u44 44) u108 108),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z3138 121),(R Z7266 u104 104),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3337,Z7486,(R u1 Z39 1)⟩,⟨Z780,Z4380,Z780,Z780⟩,⟨(R u27 Z1554 27),Z5509,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2558,Z6770,Z2558,Z2558⟩⟩,⟨⟨(R Z323 u8 8),Z3615,Z7795,(R Z323 u8 8)⟩,⟨(R u18 Z1001 18),(R Z4742 u8 8),(R u18 Z1001 18),(R u18 Z1001 18)⟩,⟨(R u36 Z1771 36),Z6066,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨Z2794,(R (R Z6939 u44 44) u108 108),Z2794,Z2794⟩⟩,⟨⟨Z507,Z3840,Z507,Z507⟩,⟨Z1206,Z4923,Z1206,Z1206⟩,⟨Z2064,(R Z6319 u104 104),Z2064,Z2064⟩,⟨(R u57 Z2948 57),(R Z7137 u104 104),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z676,(R Z4108 u56 56),Z676,Z676⟩,⟨(R u91 Z1393 91),Z5118,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2325,(R Z6605 u104 104),Z2325,Z2325⟩,⟨(R u94 Z3188 94),Z7304,(R u94 Z3188 94),(R u94 Z3188 94)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3388,(R Z7665 u104 104),(R u1 Z92 1)⟩,⟨Z815,Z4492,Z815,Z815⟩,⟨(R u91 Z1592 91),(R Z5728 u56 56),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u116 Z2621 116),Z6847,(R u116 Z2621 116),(R u116 Z2621 116)⟩⟩,⟨⟨Z387,Z3658,(R (R Z7818 u44 44) u108 108),Z387⟩,⟨(R u85 (R Z1089 u69 69) 85),(R (R Z4795 u8 8) u56 56),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R (R (R u36 Z1839 36) u44 44) u52 52),Z6130,(R (R (R u36 Z1839 36) u44 44) u52 52),(R (R (R u36 Z1839 36) u44 44) u52 52)⟩,⟨(R Z2831 u56 56),Z7004,(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R u91 Z557 91),Z3877,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1243,Z4979,Z1243,Z1243⟩,⟨Z2135,Z6469,Z2135,Z2135⟩,⟨(R u121 Z2981 121),Z7162,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z706,Z4168,Z706,Z706⟩,⟨(R u91 Z1425 91),Z5159,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2380,(R (R Z6634 u44 44) u108 108),Z2380,Z2380⟩,⟨Z3219,(R (R (R Z7370 u44 44) u104 104) u108 108),Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3456,(R (R (R Z7741 u44 44) u104 104) u108 108),(R u36 Z161 36)⟩,⟨(R u18 Z892 18),(R Z4607 u56 56),(R u18 Z892 18),(R u18 Z892 18)⟩,⟨Z1641,Z5958,Z1641,Z1641⟩,⟨(R u116 Z2688 116),(R (R Z6867 u44 44) u108 108),(R u116 Z2688 116),(R u116 Z2688 116)⟩⟩,⟨⟨(R u1 Z424 1),Z3750,Z7846,(R u1 Z424 1)⟩,⟨(R u94 Z1135 94),(R Z4857 u8 8),(R u94 Z1135 94),(R u94 Z1135 94)⟩,⟨(R u101 Z1894 101),Z6194,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2887,Z7024,Z2887,Z2887⟩⟩,⟨⟨Z602,(R Z3980 u8 8),Z602,Z602⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5059,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2169 u108 108),(R (R Z6542 u44 44) u108 108),(R Z2169 u108 108),(R Z2169 u108 108)⟩,⟨(R (R Z3077 u44 44) u52 52),Z7200,(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩,⟨⟨Z729,Z4248,Z729,Z729⟩,⟨(R u94 (R u85 Z1482 85) 94),Z5253,(R u94 (R u85 Z1482 85) 94),(R u94 (R u85 Z1482 85) 94)⟩,⟨Z2428,Z6654,Z2428,Z2428⟩,⟨Z3264,Z7428,Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3308,(R Z7466 u104 104),(R u65 Z23 65)⟩,⟨Z765,Z4327,Z765,Z765⟩,⟨(R u94 Z1542 94),Z5416,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u48 (R Z2461 u44 44) 48),Z6739,(R u48 (R Z2461 u44 44) 48),(R u48 (R Z2461 u44 44) 48)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3574,(R Z7774 u104 104),(R (R Z271 u8 8) u38 38)⟩,⟨(R u91 Z967 91),Z4708,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z6003 u44 44) u108 108),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u101 (R u85 Z2745 85) 101),(R (R Z6910 u44 44) u108 108),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨Z486,Z3813,Z486,Z486⟩,⟨Z1184,Z4907,Z1184,Z1184⟩,⟨(R u37 Z1971 37),(R (R Z6268 u44 44) u108 108),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u121 Z2934 121),Z7108,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z648,(R Z4048 u8 8),Z648,Z648⟩,⟨(R u91 Z1379 91),(R Z5098 u56 56),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u37 Z2294 37),Z6581,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨Z3155,(R Z7271 u104 104),Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3352,Z7647,(R u18 (R u1 Z43 1) 18)⟩,⟨(R u48 Z787 48),Z4416,(R u48 Z787 48),(R u48 Z787 48)⟩,⟨(R u27 Z1564 27),Z5589,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u116 Z2568 116),Z6777,(R u116 Z2568 116),(R u116 Z2568 116)⟩⟩,⟨⟨Z334,Z3632,(R (R (R Z7801 u44 44) u104 104) u108 108),Z334⟩,⟨(R u116 Z1022 116),(R Z4759 u8 8),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1784,(R (R Z6073 u44 44) u108 108),Z1784,Z1784⟩,⟨Z2801,(R (R Z6975 u44 44) u108 108),Z2801,Z2801⟩⟩,⟨⟨Z511,Z3859,Z511,Z511⟩,⟨(R (R Z1224 u8 8) u56 56),(R Z4933 u56 56),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨Z2086,(R (R Z6324 u44 44) u108 108),Z2086,Z2086⟩,⟨(R u57 Z2952 57),(R (R (R Z7145 u44 44) u104 104) u108 108),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z684,Z4127,Z684,Z684⟩,⟨(R u27 Z1397 27),(R Z5123 u56 56),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u48 Z2341 48),(R Z6610 u104 104),(R u48 Z2341 48),(R u48 Z2341 48)⟩,⟨Z3195,(R (R Z7336 u44 44) u108 108),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3415,(R (R Z7671 u44 44) u108 108),(R u1 Z104 1)⟩,⟨(R Z826 u112 112),Z4508,(R Z826 u112 112),(R Z826 u112 112)⟩,⟨Z1606,Z5805,Z1606,Z1606⟩,⟨(R u116 Z2630 116),Z6851,(R u116 Z2630 116),(R u116 Z2630 116)⟩⟩,⟨⟨Z396,Z3665,(R (R Z7824 u44 44) u108 108),Z396⟩,⟨(R u85 (R Z1094 u69 69) 85),(R (R Z4809 u8 8) u56 56),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R (R (R u36 Z1844 36) u44 44) u52 52),(R Z6140 u104 104),(R (R (R u36 Z1844 36) u44 44) u52 52),(R (R (R u36 Z1844 36) u44 44) u52 52)⟩,⟨Z2837,(R (R (R Z7009 u44 44) u104 104) u108 108),Z2837,Z2837⟩⟩,⟨⟨Z567,Z3882,Z567,Z567⟩,⟨Z1247,Z4993,Z1247,Z1247⟩,⟨Z2148,Z6482,Z2148,Z2148⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7178,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z710,Z4180,Z710,Z710⟩,⟨(R u91 Z1429 91),Z5180,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u48 Z2386 48),(R (R Z6642 u44 44) u108 108),(R u48 Z2386 48),(R u48 Z2386 48)⟩,⟨Z3240,(R Z7376 u104 104),Z3240,Z3240⟩⟩⟩,⟨⟨⟨Z178,Z3472,(R Z7746 u104 104),Z178⟩,⟨(R u18 Z899 18),Z4620,(R u18 Z899 18),(R u18 Z899 18)⟩,⟨(R u94 Z1645 94),Z5966,(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R u116 (R Z2697 u100 100) 116),Z6873,(R u116 (R Z2697 u100 100) 116),(R u116 (R Z2697 u100 100) 116)⟩⟩,⟨⟨(R u65 Z443 65),Z3760,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1148,(R Z4874 u8 8),Z1148,Z1148⟩,⟨(R u101 Z1899 101),(R (R Z6205 u44 44) u108 108),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2894,Z7030,Z2894,Z2894⟩⟩,⟨⟨Z612,(R Z3991 u8 8),Z612,Z612⟩,⟨Z1307,Z5068,Z1307,Z1307⟩,⟨(R Z2194 u44 44),Z6548,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R Z3101 u108 108),(R (R Z7231 u44 44) u108 108),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z739,Z4264,Z739,Z739⟩,⟨(R u85 Z1493 85),Z5321,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R Z2432 u112 112),Z6672,(R Z2432 u112 112),(R Z2432 u112 112)⟩,⟨(R u48 Z3270 48),(R Z7445 u104 104),(R u48 Z3270 48),(R u48 Z3270 48)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40494 ok40494)
