import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H4_R1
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
private def s39140 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3326241) (lf 9445804950002544263272) (lf 155655)) (node (lf 33538124898341) (lf 774706007527227422) (lf 33538124898341) (lf 33538124898341)) (node (lf 5302181903) (lf 936847139790258212) (lf 5302181903) (lf 5302181903)) (node (lf 1049465172316979368) (lf 7231970441589584003104) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1204243) (lf 3277149) (lf 1204243) (lf 1204243)) (node (lf 1564851) (lf 6641539521041959993372) (lf 1564851) (lf 1564851)) (node (lf 8120967253) (lf 1112516665268830288) (lf 8120967253) (lf 8120967253)) (node (lf 13577380159482921549904) (lf 8117450188125295378468) (lf 13577380159482921549904) (lf 13577380159482921549904))) (node (node (lf 14832607389) (lf 109964250284060) (lf 14832607389) (lf 14832607389)) (node (lf 106115557138605) (lf 900825489865179176) (lf 106115557138605) (lf 106115557138605)) (node (lf 140202699579551) (lf 8191201123528620867598) (lf 140202699579551) (lf 140202699579551)) (node (lf 16980599003) (lf 1044956066809085994) (lf 16980599003) (lf 16980599003))) (node (node (lf 1017911383462019235) (lf 1035935129162006586) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 125908377215173) (lf 9372081002112122585152) (lf 125908377215173) (lf 125908377215173)) (node (lf 107598678076773038304034852) (lf 1071941381091835930) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 8658083937) (lf 8560280149878373056580) (lf 8658083937) (lf 8658083937)))) (node (node (node (lf 873787397950718084) (lf 3309873) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 7449468971) (lf 1116985076766146600) (lf 7449468971) (lf 7449468971)) (node (lf 184724396580942) (lf 127555362160682) (lf 184724396580942) (lf 184724396580942)) (node (lf 8389501029) (lf 7674737335355692335136) (lf 8389501029) (lf 8389501029))) (node (node (lf 5838725143) (lf 3195245) (lf 5838725143) (lf 5838725143)) (node (lf 12416622761) (lf 6862963500321660567580) (lf 12416622761) (lf 12416622761)) (node (lf 14698569883) (lf 693632410759413774) (lf 14698569883) (lf 14698569883)) (node (lf 1728691) (lf 8707800041680603316260) (lf 1728691) (lf 1728691))) (node (node (lf 122606352326799) (lf 878296496611885096) (lf 122606352326799) (lf 122606352326799)) (node (lf 4362592287) (lf 8265105207707556298792) (lf 4362592287) (lf 4362592287)) (node (lf 53332689952801) (lf 8560181040999756775438) (lf 53332689952801) (lf 53332689952801)) (node (lf 114852675792889672658419772) (lf 8117450201319434911804) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 125905692598437) (lf 136352865214584) (lf 125905692598437) (lf 125905692598437)) (node (lf 8486430125394151096454) (lf 936847138313863182) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 134705543946405) (lf 9445615755937240875034) (lf 134705543946405) (lf 134705543946405)) (node (lf 141304358969569) (lf 8707800060372300988486) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 17717067782) (lf 3547567) (lf 17717067782) (lf 17717067782)) (node (lf 532527) (lf 109963243618356) (lf 532527) (lf 532527)) (node (lf 5704933445) (lf 1062952878165819452) (lf 5704933445) (lf 5704933445)) (node (lf 1957999) (lf 8781641058972081029152) (lf 1957999) (lf 1957999))) (node (node (lf 1269787) (lf 3391869) (lf 1269787) (lf 1269787)) (node (lf 138001394393243) (lf 963880281889751068) (lf 138001394393243) (lf 138001394393243)) (node (lf 139103053766869) (lf 7674566188674247294990) (lf 139103053766869) (lf 139103053766869)) (node (lf 16980549861) (lf 9445804912619148918820) (lf 16980549861) (lf 16980549861))) (node (node (lf 53330676293663) (lf 878304193461829676) (lf 53330676293663) (lf 53330676293663)) (node (lf 17114325151) (lf 8264952087519248678956) (lf 17114325151) (lf 17114325151)) (node (lf 141302345490593) (lf 8707863079980758712334) (lf 141302345490593) (lf 141302345490593)) (node (lf 139104664395965) (lf 8707800054874742849596) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 15503515811) (lf 1144031966183538774) (lf 15503515811) (lf 15503515811)) (node (lf 745539) (lf 98416625795098) (lf 745539) (lf 745539)) (node (lf 131407277777063) (lf 8707854079378573721626) (lf 131407277777063) (lf 131407277777063)) (node (lf 3318163) (lf 9445804931310846591046) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9961448981879698046982) (lf 3293515) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 3825639461) (lf 138551888117884) (lf 3825639461) (lf 3825639461)) (node (lf 134155184283844) (lf 1071964475467087940) (lf 134155184283844) (lf 134155184283844)) (node (lf 8657952877) (lf 990882084149346340) (lf 8657952877) (lf 8657952877))) (node (node (lf 4093878299) (lf 102264782479418) (lf 4093878299) (lf 4093878299)) (node (lf 35738221977645) (lf 8264916056523206393896) (lf 35738221977645) (lf 35738221977645)) (node (lf 69825498701911) (lf 8781388847497343172622) (lf 69825498701911) (lf 69825498701911)) (node (lf 8658034793) (lf 1071964470836232234) (lf 8658034793) (lf 8658034793))) (node (node (lf 12953329821) (lf 1144021519413788718) (lf 12953329821) (lf 12953329821)) (node (lf 9445602264933595545760) (lf 900822192135553076) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15772475619) (lf 8191075029336124031002) (lf 15772475619) (lf 15772475619)) (node (lf 141304358887647) (lf 9445795918614033694780) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1044936279962468516) (lf 711654513232298012) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 14832771277) (lf 1112497970349654048) (lf 14832771277) (lf 14832771277)) (node (lf 7047258153) (lf 8117306070738196004896) (lf 7047258153) (lf 7047258153)) (node (lf 3195157) (lf 8560289170271767347292) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 548899) (lf 3260709) (lf 548899) (lf 548899)) (node (lf 7315234853) (lf 1008893188150919198) (lf 7315234853) (lf 7315234853)) (node (lf 14027448519) (lf 1112516662316040228) (lf 14027448519) (lf 14027448519)) (node (lf 7449976939) (lf 8560136014899087638560) (lf 7449976939) (lf 7449976939))) (node (node (lf 10403111059) (lf 3318163) (lf 10403111059) (lf 10403111059)) (node (lf 1564823) (lf 6346436651858344083484) (lf 1564823) (lf 1564823)) (node (lf 6376104027) (lf 1112519963803762768) (lf 6376104027) (lf 6376104027)) (node (lf 2023669) (lf 8781532974780047196196) (lf 2023669) (lf 2023669))) (node (node (lf 52229017165851) (lf 1116999920441557020) (lf 52229017165851) (lf 52229017165851)) (node (lf 139101174472877) (lf 9150449844055423057960) (lf 139101174472877) (lf 139101174472877)) (node (lf 9371954918371161129118) (lf 9445579720543152078862) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 17114816699) (lf 1044957166320730154) (lf 17114816699) (lf 17114816699))) (node (node (lf 55528894308389) (lf 963877535526600768) (lf 55528894308389) (lf 55528894308389)) (node (lf 8412634141899923931268) (lf 9372063005305799114848) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 130307497681093) (lf 7674692296060883664922) (lf 130307497681093) (lf 130307497681093)) (node (lf 70926889590881) (lf 8560289157077627813956) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 1105927) (lf 3408183) (lf 1105927) (lf 1105927)) (node (lf 131403384938639) (lf 864785696656195628) (lf 131403384938639) (lf 131403384938639)) (node (lf 1008921229322191048) (lf 882808893070671932) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 139104127639781) (lf 8707755003485306273824) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 14429659287) (lf 3457393) (lf 14429659287) (lf 14429659287)) (node (lf 12953526425) (lf 8264916049926136627228) (lf 12953526425) (lf 12953526425)) (node (lf 68725987057749) (lf 7674539167076483022862) (lf 68725987057749) (lf 68725987057749)) (node (lf 8121131109) (lf 8560280132286187012132) (lf 8121131109) (lf 8121131109))) (node (node (lf 122606218076303) (lf 878307491728326696) (lf 122606218076303) (lf 122606218076303)) (node (lf 4228243487) (lf 9298167911833444024360) (lf 4228243487) (lf 4228243487)) (node (lf 6510321697) (lf 8117504219226196017166) (lf 6510321697) (lf 6510321697)) (node (lf 141304224768189) (lf 8781532987974186729532) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 6641602578041397330052) (lf 1008922877850550356) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 128107132035271) (lf 1112511163281424398) (lf 128107132035271) (lf 128107132035271)) (node (lf 9003056068993060733092) (lf 8560181047596826542106) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 141304224751809) (lf 8560280150977884684358) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 17717067782) (lf 3260741) (lf 17717067782) (lf 17717067782)) (node (lf 532521) (lf 1116991673835913268) (lf 532521) (lf 532521)) (node (lf 761941) (lf 1153057306910392380) (lf 761941) (lf 761941)) (node (lf 69826438291503) (lf 8781650066171335786528) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 85232590957989897477251082) (lf 3359103) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1126003273486450842) (lf 6862963501421172195358) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 139103322218709) (lf 8707583856803861233678) (lf 139103322218709) (lf 139103322218709)) (node (lf 16443547829) (lf 990895278289027114) (lf 16443547829) (lf 16443547829))) (node (node (lf 10625756967207516225564) (lf 1008913530458210348) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 8657575997) (lf 8264979109117012951084) (lf 8657575997) (lf 8657575997)) (node (lf 141302345375905) (lf 8781695092272004923406) (lf 141302345375905) (lf 141302345375905)) (node (lf 9445872513900345000124) (lf 8560280145480326545468) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 8486285992611741450374) (lf 1135030264486920288) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1695949) (lf 936847139119169562) (lf 1695949) (lf 1695949)) (node (lf 131407143297191) (lf 8707863086577828479002) (lf 131407143297191) (lf 131407143297191)) (node (lf 3211529) (lf 8781641085360360095824) (lf 3211529) (lf 3211529)))) (node (node (node (lf 81605370723245044522893318) (lf 3244369) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 846777897163571364) (lf 1117009266021957716) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 5839052823) (lf 999907976914124870) (lf 5839052823) (lf 5839052823)) (node (lf 8657952849) (lf 1071946878649974820) (lf 8657952849) (lf 8657952849))) (node (node (lf 6241394717) (lf 116561320018004) (lf 6241394717) (lf 6241394717)) (node (lf 68723839311901) (lf 6641611585233067819048) (lf 68723839311901) (lf 68723839311901)) (node (lf 69825364418591) (lf 891790796242894862) (lf 69825364418591) (lf 69825364418591)) (node (lf 141303956185273) (lf 999907975236206634) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 15100813465) (lf 109964250480692) (lf 15100813465) (lf 15100813465)) (node (lf 1597507) (lf 9371810779537410097204) (lf 1597507) (lf 1597507)) (node (lf 1876069) (lf 9445453626350655242266) (lf 1876069) (lf 1876069)) (node (lf 9445881521099734106334) (lf 8191246189211708604484) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 32438747504683) (lf 810733705034629148) (lf 32438747504683) (lf 32438747504683)) (node (lf 15906480325) (lf 1044933530578911264) (lf 15906480325) (lf 15906480325)) (node (lf 136904835916005) (lf 8781388857392947822624) (lf 136904835916005) (lf 136904835916005)) (node (lf 3326229) (lf 8707908158857985982556) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1335429) (lf 3162411) (lf 1335429) (lf 1335429)) (node (lf 130304812884133) (lf 810740302104395816) (lf 130304812884133) (lf 130304812884133)) (node (lf 16040714439) (lf 1153057305299779620) (lf 16040714439) (lf 16040714439)) (node (lf 16040960235) (lf 7305793446681575456800) (lf 16040960235) (lf 16040960235))) (node (node (lf 5704687635) (lf 3457381) (lf 5704687635) (lf 5704687635)) (node (lf 2023575) (lf 7084306414808068325404) (lf 2023575) (lf 2023575)) (node (lf 6376087579) (lf 1071977669606621276) (lf 6376087579) (lf 6376087579)) (node (lf 2007219) (lf 8191246171619522560036) (lf 2007219) (lf 2007219))) (node (node (lf 17044242358287) (lf 878297595452440606) (lf 17044242358287) (lf 17044242358287)) (node (lf 139100905971869) (lf 1026930677478359080) (lf 139100905971869) (lf 139100905971869)) (node (lf 6510338141) (lf 8191237152325639897102) (lf 6510338141) (lf 6510338141)) (node (lf 2072701) (lf 1062977062656868394) (lf 2072701) (lf 2072701))) (node (node (lf 10773348927599102173218) (lf 1116999922857476160) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 12027736546106338197510) (lf 1112473779885522958) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 130307766132933) (lf 8781496940485470027802) (lf 130307766132933) (lf 130307766132933)) (node (lf 70926889394241) (lf 8781695121958818873412) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 581639) (lf 3391803) (lf 581639) (lf 581639)) (node (lf 130853629116558) (lf 1026915283241828396) (lf 130853629116558) (lf 130853629116558)) (node (lf 14698586323) (lf 936852081955274803) (lf 14698586323) (lf 14698586323)) (node (lf 139104127590573) (lf 8191291205416773091360) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 14429708439) (lf 3252619) (lf 14429708439) (lf 14429708439)) (node (lf 16711622809) (lf 900818891990007836) (lf 16711622809) (lf 16711622809)) (node (lf 12839492374438441861204) (lf 8707556835206096961550) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 8389566549) (lf 8560289139485441769508) (lf 8389566549) (lf 8389566549))) (node (node (lf 8191075032088930599054) (lf 1008913530189774888) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12953575599) (lf 9150620980841263448104) (lf 12953575599) (lf 12953575599)) (node (lf 8657838161) (lf 8781587005880947834894) (lf 8657838161) (lf 8657838161)) (node (lf 141304224719085) (lf 8191246184813662093372) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 8412526040113556504708) (lf 1135023667417153620) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1044949476249747652) (lf 1071955127135223822) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 61029942616135) (lf 8117504225823265783834) (lf 61029942616135) (lf 61029942616135)) (node (lf 1157564759124410560) (lf 8560289158177139441734) (lf 1157564759124410560) (lf 1157564759124410560)))) (node (node (node (lf 352267) (lf 3211591) (lf 352267) (lf 352267)) (node (lf 417827) (lf 954868684320047168) (lf 417827) (lf 417827)) (node (lf 7852433477) (lf 1112503470323793988) (lf 7852433477) (lf 7852433477)) (node (lf 140203773452463) (lf 9445777888822361391136) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 981871590655615122) (lf 3539327) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 35738222026797) (lf 7084360459103108497438) (lf 35738222026797) (lf 35738222026797)) (node (lf 139103053717661) (lf 6936714440123032567822) (lf 139103053717661) (lf 139103053717661)) (node (lf 974951) (lf 1071960072789655594) (lf 974951) (lf 974951))) (node (node (lf 10805829789) (lf 1135014320024813612) (lf 10805829789) (lf 10805829789)) (node (lf 96718788228421268288241696) (lf 9150449846254446313516) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 9445746397716005126304) (lf 9445804900524521013262) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 2089087) (lf 8560289152679581302844) (lf 2089087) (lf 2089087))) (node (node (lf 335909) (lf 1135032463510175844) (lf 335909) (lf 335909)) (node (lf 1695939) (lf 1112519960179884058) (lf 1695939) (lf 1695939)) (node (lf 9076870068535266164902) (lf 9445777885523826507802) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3326217) (lf 8781650092559614853200) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11745353871) (lf 3408215) (lf 11745353871) (lf 11745353871)) (node (lf 1098981675319574692) (lf 1117015863091724384) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1108007568553951430) (lf 1112519963132674118) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 893033) (lf 8117414159328276348964) (lf 893033) (lf 893033))) (node (node (lf 103914654638235) (lf 126456924668006) (lf 103914654638235) (lf 103914654638235)) (node (lf 95509714830349899516968988) (lf 6862999535715749363752) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 140202833862875) (lf 1044913185855193102) (lf 140202833862875) (lf 140202833862875)) (node (lf 1121531563521933496) (lf 1153030364848504874) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 2617548835) (lf 1035935128759353396) (lf 2617548835) (lf 2617548835)) (node (lf 1630403) (lf 1035937877941076026) (lf 1630403) (lf 1630403)) (node (lf 57731139018789) (lf 7674584209669826576410) (lf 57731139018789) (lf 57731139018789)) (node (lf 9408965512754617893054) (lf 9445624786226239815748) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 90067113590792198824411146) (lf 954848893110747164) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1941709) (lf 1112519960582537248) (lf 1941709) (lf 1941709)) (node (lf 136904835915945) (lf 891800691847544864) (lf 136904835915945) (lf 136904835915945)) (node (lf 3277083) (lf 9445795936206219739228) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 1597575) (lf 3309867) (lf 1597575) (lf 1597575)) (node (lf 1433647) (lf 954855490180513832) (lf 1433647) (lf 1433647)) (node (lf 16040714383) (lf 108863664209962) (lf 16040714383) (lf 16040714383)) (node (lf 16846282987) (lf 8560172043696106668064) (lf 16846282987) (lf 16846282987))) (node (node (lf 151738242203666) (lf 3424615) (lf 151738242203666) (lf 151738242203666)) (node (lf 8120639541) (lf 8412471988117571960860) (lf 8120639541) (lf 8120639541)) (node (lf 14832853147) (lf 1112519965682810988) (lf 14832853147) (lf 14832853147)) (node (lf 2056403) (lf 9445624768634053771300) (lf 2056403) (lf 2056403))) (node (node (lf 86441664369572064459407374) (lf 963877533244899358) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 9298023808194401632412) (lf 1144024267790204968) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 6510338129) (lf 9445615749340171108366) (lf 6510338129) (lf 6510338129)) (node (lf 70926889361469) (lf 1153051255569743914) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 125905424130211) (lf 117661167542358) (lf 125905424130211) (lf 125905424130211)) (node (lf 127007083520135) (lf 135799215833102) (lf 127007083520135) (lf 127007083520135)) (node (lf 128108474179749) (lf 8191237158922709663770) (lf 128108474179749) (lf 128108474179749)) (node (lf 8657838145) (lf 9445804930211334963268) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 13355835527) (lf 3326269) (lf 13355835527) (lf 13355835527)) (node (lf 4362461229) (lf 109962840965166) (lf 4362461229) (lf 4362461229)) (node (lf 14698569875) (lf 990895284127760444) (lf 14698569875) (lf 14698569875)) (node (lf 1067481769849749676) (lf 9445669802431304302624) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 101165808427158) (lf 3473785) (lf 101165808427158) (lf 101165808427158)) (node (lf 67623924883483) (lf 900825489059872796) (lf 67623924883483) (lf 67623924883483)) (node (lf 12839492372788973043740) (lf 720654008523685902) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 16980582645) (lf 8781695104366632828964) (lf 16980582645) (lf 16980582645))) (node (node (lf 8191210140077751713934) (lf 1135014319756378152) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12819325087) (lf 900815594528817196) (lf 12819325087) (lf 12819325087)) (node (lf 123710025212113) (lf 8707854072781503954958) (lf 123710025212113) (lf 123710025212113)) (node (lf 141304224653501) (lf 9445624781828193304636) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 88859811084653856798556166) (lf 1026938375871692886) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 647235) (lf 720660606197432346) (lf 647235) (lf 647235)) (node (lf 108203214782563847118798886) (lf 8781587012478017601562) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3162371) (lf 8781695123058330501190) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1679533) (lf 3162443) (lf 1679533) (lf 1679533)) (node (lf 1466531) (lf 116561655562324) (lf 1466531) (lf 1466531)) (node (lf 120960574963908) (lf 1044942877702815812) (lf 120960574963908) (lf 120960574963908)) (node (lf 1076488969238724782) (lf 846766893926006820) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1286173) (lf 107213659242536) (lf 1286173) (lf 1286173)) (node (lf 33539064504349) (lf 6641602578033813061672) (lf 33539064504349) (lf 33539064504349)) (node (lf 9298167940976811278492) (lf 8117306060842591354894) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 2023655) (lf 990899676335603754) (lf 2023655) (lf 2023655))) (node (node (lf 12953329823) (lf 109964250431534) (lf 12953329823) (lf 12953329823)) (node (lf 141300197728417) (lf 9371954890327439704108) (lf 141300197728417) (lf 141300197728417)) (node (lf 7181492323) (lf 7231844337501482516506) (lf 7181492323) (lf 7181492323)) (node (lf 115457138711704186634616894) (lf 8707908141265799938108) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 860201) (lf 1144040762276560998) (lf 860201) (lf 860201)) (node (lf 1925315) (lf 846775146974248992) (lf 1925315) (lf 1925315)) (node (lf 57731273498665) (lf 738678302637850656) (lf 57731273498665) (lf 57731273498665)) (node (lf 3260687) (lf 9445777915210640457808) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1712271) (lf 3277145) (lf 1712271) (lf 1712271)) (node (lf 1564857) (lf 1135043455740772472) (lf 1564857) (lf 1564857)) (node (lf 9076798001593970114710) (lf 999913478498795600) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8657903697) (lf 8781496945983028166692) (lf 8657903697) (lf 8657903697))) (node (node (lf 121508719730843) (lf 878297595318222876) (lf 121508719730843) (lf 121508719730843)) (node (lf 139101174472891) (lf 7084387486198430908456) (lf 139101174472891) (lf 139101174472891)) (node (lf 140202833862815) (lf 7231970431693979353102) (lf 140202833862815) (lf 140202833862815)) (node (lf 8389615675) (lf 1062963868517138474) (lf 8389615675) (lf 8389615675))) (node (node (lf 6644129827) (lf 878307492936286266) (lf 6644129827) (lf 6644129827)) (node (lf 178126521409602) (lf 9298167925027583557696) (lf 178126521409602) (lf 178126521409602)) (node (lf 107598678076773038304280644) (lf 936833390257455130) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 70927023841345) (lf 8707800059272789360708) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 1417261) (lf 1116978479696379932) (lf 1417261) (lf 1417261)) (node (lf 7449747535) (lf 882803944261713956) (lf 7449747535) (lf 7449747535)) (node (lf 128108474212521) (lf 1044923081459843104) (lf 128108474212521) (lf 128108474212521)) (node (lf 3178785) (lf 9445795937305731367006) (lf 3178785) (lf 3178785)))))) (node (node (node (node (node (lf 286727) (lf 3178789) (lf 9445804952201567518828) (lf 286727)) (node (lf 59926403964965) (lf 864778000074801182) (lf 59926403964965) (lf 59926403964965)) (node (lf 7449862223) (lf 1112503468176310308) (lf 7449862223) (lf 7449862223)) (node (lf 1117020816129196200) (lf 7305757417884556427296) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 188435) (lf 3293533) (lf 188435) (lf 188435)) (node (lf 1466535) (lf 7084261378811794538524) (lf 1466535) (lf 1466535)) (node (lf 189122443133012) (lf 1062963873282097232) (lf 189122443133012) (lf 189122443133012)) (node (lf 958563) (lf 8191237164420267802660) (lf 958563) (lf 958563))) (node (node (lf 990895282853224602) (lf 954870333855924252) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 106115557138589) (lf 7822284270745919422504) (lf 106115557138589) (lf 106115557138589)) (node (lf 9371954918371161194702) (lf 8560136005003482988558) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 16980598971) (lf 1062970465587003434) (lf 16980598971) (lf 16980598971))) (node (node (lf 1351717) (lf 1144021520219095098) (lf 1351717) (lf 1351717)) (node (lf 125907571875973) (lf 1117018065336205412) (lf 125907571875973) (lf 125907571875973)) (node (lf 130307766132963) (lf 1153006175592464410) (lf 130307766132963) (lf 130307766132963)) (node (lf 8658083905) (lf 8707854102468317904964) (lf 8658083905) (lf 8658083905)))) (node (node (node (lf 1351813) (lf 3391797) (lf 1351813) (lf 1351813)) (node (lf 7449468967) (lf 783720903363379244) (lf 7449468967) (lf 7449468967)) (node (lf 14027448521) (lf 129754385449002) (lf 14027448521) (lf 14027448521)) (node (lf 7315693613) (lf 8117459193125526880288) (lf 7315693613) (lf 7315693613))) (node (node (lf 10268893331) (lf 3244397) (lf 10268893331) (lf 10268893331)) (node (lf 12416622745) (lf 7084324429206577840156) (lf 12416622745) (lf 12416622745)) (node (lf 16846119067) (lf 6936669404126758780942) (lf 16846119067) (lf 16846119067)) (node (lf 9224480056518695862450) (lf 8781587017975575740452) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 122608365609119) (lf 878297596123529256) (lf 122608365609119) (lf 122608365609119)) (node (lf 8523358271) (lf 9150548923247225389096) (lf 8523358271) (lf 8523358271)) (node (lf 70925010329633) (lf 8707754993589701623822) (lf 70925010329633) (lf 70925010329633)) (node (lf 114852675792889672658288700) (lf 8191237177614407335996) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 125906229469349) (lf 138551888470140) (lf 125906229469349) (lf 125906229469349)) (node (lf 8486466157489704943750) (lf 1112503466699915278) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9003074085041039229124) (lf 7674737332057157451802) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 141304358969537) (lf 8781587036667273412678) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 2162694) (lf 3178821) (lf 2162694) (lf 2162694)) (node (lf 4362444841) (lf 954862087250280500) (lf 4362444841) (lf 4362444841)) (node (lf 51132995625029) (lf 1112518862949941308) (lf 51132995625029) (lf 51132995625029)) (node (lf 8523735143) (lf 9445723845626832846880) (lf 8523735143) (lf 8523735143))) (node (node (lf 32437673631771) (lf 3416479) (lf 32437673631771) (lf 32437673631771)) (node (lf 855787295844221082) (lf 1117002669220626460) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 121510733455517) (lf 8117288046444081840142) (lf 121510733455517) (lf 121510733455517)) (node (lf 16980549845) (lf 882808885621522474) (lf 16980549845) (lf 16980549845))) (node (node (lf 53330676293661) (lf 878307491996762156) (lf 53330676293661) (lf 53330676293661)) (node (lf 1581121) (lf 9297969755648862617644) (lf 1581121) (lf 1581121)) (node (lf 141302345474257) (lf 8781650056275731136526) (lf 141302345474257) (lf 141302345474257)) (node (lf 139104127525053) (lf 8781587031169715273788) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 11745419399) (lf 1026943873429831776) (lf 11745419399) (lf 11745419399)) (node (lf 876611) (lf 846775146571595802) (lf 876611) (lf 876611)) (node (lf 128108608413863) (lf 8781641055673546145818) (lf 128108608413863) (lf 128108608413863)) (node (lf 3326211) (lf 8191345275000580702288) (lf 3326211) (lf 3326211)))) (node (node (node (lf 9961593097067773902854) (lf 3342667) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 4094074917) (lf 139651399745662) (lf 4094074917) (lf 4094074917)) (node (lf 1761367) (lf 1112519962998456388) (lf 1761367) (lf 1761367)) (node (lf 909421) (lf 999889283538305060) (lf 909421) (lf 909421))) (node (node (lf 6241361947) (lf 107214867202106) (lf 6241361947) (lf 6241361947)) (node (lf 35738221977629) (lf 8486276985408123666472) (lf 35738221977629) (lf 35738221977629)) (node (lf 53332690001951) (lf 9445471634152094990350) (lf 53332690001951) (lf 53332690001951)) (node (lf 113643749955258445950943288) (lf 1153029265336860714) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 15100813469) (lf 837768491234181172) (lf 15100813469) (lf 15100813469)) (node (lf 1153027620231151776) (lf 9297996781644673400884) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 15504007331) (lf 8560009910810986151962) (lf 15504007331) (lf 15504007331)) (node (lf 141304358887615) (lf 9445804925813288452156) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 127554691580068) (lf 756690509506084892) (lf 127554691580068) (lf 127554691580068)) (node (lf 15906513101) (lf 936847139521822752) (lf 15906513101) (lf 15906513101)) (node (lf 66527500738601) (lf 8191093047033168429088) (lf 66527500738601) (lf 66527500738601)) (node (lf 3227925) (lf 8707863122861712195676) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 9518817198302440800262) (lf 3309861) (lf 9518817198302440800262) (lf 9518817198302440800262)) (node (lf 7315365933) (lf 1134993977717522462) (lf 7315365933) (lf 7315365933)) (node (lf 14966989007) (lf 1062947929356861476) (lf 14966989007) (lf 14966989007)) (node (lf 7315742763) (lf 8707709967489032486944) (lf 7315742763) (lf 7315742763))) (node (node (lf 14161240211) (lf 3375461) (lf 14161240211) (lf 14161240211)) (node (lf 2023615) (lf 6420223628153316507676) (lf 2023615) (lf 2023615)) (node (lf 6241869907) (lf 1153035865829670992) (lf 6241869907) (lf 6241869907)) (node (lf 2056437) (lf 9445615761434799013924) (lf 2056437) (lf 2056437))) (node (node (lf 18144022421519) (lf 1135014318951071772) (lf 18144022421519) (lf 18144022421519)) (node (lf 139101174472861) (lf 954873083440300072) (lf 139101174472861) (lf 139101174472861)) (node (lf 9371954918370892693662) (lf 7305793436785970806798) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 16846250171) (lf 1062971565098647594) (lf 16846250171) (lf 16846250171))) (node (node (lf 55528894341157) (lf 1008913531800387648) (lf 55528894341157) (lf 55528894341157)) (node (lf 8412670172895966150788) (lf 9150621013826612281444) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 130307497681061) (lf 8191201130125690634266) (lf 130307497681061) (lf 130307497681061)) (node (lf 70926889590849) (lf 8707863109667572662340) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 122887) (lf 3424567) (lf 122887) (lf 122887)) (node (lf 131404458745999) (lf 109962706747436) (lf 131404458745999) (lf 131404458745999)) (node (lf 5839167571) (lf 1112496872717058108) (lf 5839167571) (lf 5839167571)) (node (lf 130307900350637) (lf 8781541979780278698016) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 10671546515) (lf 3482023) (lf 10671546515) (lf 10671546515)) (node (lf 16711688377) (lf 6641611578635998052380) (lf 16711688377) (lf 16711688377)) (node (lf 53332555767837) (lf 8117261024846317568014) (lf 53332555767837) (lf 53332555767837)) (node (lf 8121131093) (lf 8707854084876131860516) (lf 8121131093) (lf 8121131093))) (node (node (lf 122606218043535) (lf 109964250382376) (lf 122606218043535) (lf 122606218043535)) (node (lf 8523341871) (lf 9371954888128416448552) (lf 8523341871) (lf 8523341871)) (node (lf 70925010313297) (lf 8191291195521168441358) (lf 70925010313297) (lf 70925010313297)) (node (lf 139105067180253) (lf 9445615774628938547260) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 8412526040113757855906) (lf 1026937276360065108) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 128107132035269) (lf 1044933529370951694) (lf 128107132035269) (lf 128107132035269)) (node (lf 9003074083391570215076) (lf 8707755000186771390490) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 141304224555201) (lf 8707854103567829532742) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 2162728) (lf 3293509) (lf 2162728) (lf 2162728)) (node (lf 1369129474180087848) (lf 864793393237590074) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 7852433477) (lf 891820490371940420) (lf 7852433477) (lf 7852433477)) (node (lf 140203773485287) (lf 9445732852826087604256) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 85232590957988797898440714) (lf 3383707) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1126004372998078618) (lf 7084324430306089467934) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 123709890928797) (lf 8781370833098833657870) (lf 123709890928797) (lf 123709890928797)) (node (lf 16443416757) (lf 999902477677985834) (lf 16443416757) (lf 16443416757))) (node (node (lf 10625756967207516225564) (lf 1026927928967725100) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 70922862567457) (lf 9297996777246626889772) (lf 70922862567457) (lf 70922862567457)) (node (lf 1153045214564942032) (lf 9445777878926756741134) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 9445872513899808129212) (lf 8707854098070271393852) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1384489) (lf 1144037463741677664) (lf 1384489) (lf 1384489)) (node (lf 1679555) (lf 1112503467505221658) (lf 1679555) (lf 1679555)) (node (lf 9076870068535266394310) (lf 8781650062872800903194) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3227913) (lf 9445723872015111913552) (lf 3227913) (lf 3227913)))) (node (node (node (lf 10671480967) (lf 3260753) (lf 10671480967) (lf 10671480967)) (node (lf 9002857885867424759972) (lf 1008923974476496982) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 103367511432038389123694614) (lf 1044943977214443590) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1056879) (lf 7231970443788607258660) (lf 1056879) (lf 1056879))) (node (node (lf 51131384602653) (lf 117660831645782) (lf 51131384602653) (lf 51131384602653)) (node (lf 68723570810925) (lf 6862972514117985091624) (lf 68723570810925) (lf 68723570810925)) (node (lf 105784551419033653416149022) (lf 936826793187688462) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 1153058410315284712) (lf 1044943972181000234) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 123708011454617) (lf 963877534721294388) (lf 123708011454617) (lf 123708011454617)) (node (lf 565315) (lf 1035937877538422836) (lf 565315) (lf 565315)) (node (lf 55531981545509) (lf 738675004102967322) (lf 55531981545509) (lf 55531981545509)) (node (lf 9445881521099734106302) (lf 8560181070686570725444) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 32438613270563) (lf 837755302798901276) (lf 32438613270563) (lf 32438613270563)) (node (lf 1679557) (lf 1062947929088426016) (lf 1679557) (lf 1679557)) (node (lf 128108608659657) (lf 9445471644047699640352) (lf 128108608659657) (lf 128108608659657)) (node (lf 3162395) (lf 8781695135152958406748) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 1597573) (lf 3195179) (lf 1597573) (lf 1597573)) (node (lf 15906218149) (lf 837761899868667944) (lf 15906218149) (lf 15906218149)) (node (lf 13893165199) (lf 103366105989162) (lf 13893165199) (lf 13893165199)) (node (lf 15906726115) (lf 7674728328156437577760) (lf 15906726115) (lf 15906726115))) (node (node (lf 5704687645) (lf 3539301) (lf 5704687645) (lf 5704687645)) (node (lf 9076653869361316282518) (lf 900812294920142876) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14967087323) (lf 1062971569863491678) (lf 14967087323) (lf 14967087323)) (node (lf 2056439) (lf 8560181053094384680996) (lf 2056439) (lf 2056439))) (node (node (lf 34636696870927) (lf 878300893987373086) (lf 34636696870927) (lf 34636696870927)) (node (lf 139100905906333) (lf 1035937876733116456) (lf 139100905906333) (lf 139100905906333)) (node (lf 53332690051153) (lf 8560172033800502018062) (lf 53332690051153) (lf 53332690051153)) (node (lf 68727732019293) (lf 1071984262045827114) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 10773348927599370608674) (lf 1135014321366990912) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 12027736550504384708614) (lf 806232303759261710) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 130307766132901) (lf 7305793443383040573466) (lf 130307766132901) (lf 130307766132901)) (node (lf 8658034785) (lf 9445777908613570691140) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 4764852231) (lf 3178813) (lf 4764852231) (lf 4764852231)) (node (lf 130854635823246) (lf 1116987275789402156) (lf 130854635823246) (lf 130854635823246)) (node (lf 14295916691) (lf 936852088599216188) (lf 14295916691) (lf 14295916691)) (node (lf 130307497500845) (lf 8560226086891635212320) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 14429642887) (lf 3375481) (lf 14429642887) (lf 14429642887)) (node (lf 1531963) (lf 7084387479601361141788) (lf 1531963) (lf 1531963)) (node (lf 12839366271999406669852) (lf 8781343811501069385742) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 8389566517) (lf 8707863092075386617892) (lf 8389566517) (lf 8389566517))) (node (node (lf 8191210140627843104918) (lf 1026927928699289640) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12953575583) (lf 6641611587432091074604) (lf 12953575583) (lf 12953575583)) (node (lf 6510223393) (lf 9445669792535699652622) (lf 6510223393) (lf 6510223393)) (node (lf 141304224719069) (lf 8560181066288524214332) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 8412526040113757855876) (lf 1144030866671910996) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 127556839325892) (lf 1112519959374577678) (lf 127556839325892) (lf 127556839325892)) (node (lf 61029942616103) (lf 8191291202118238208026) (lf 61029942616103) (lf 61029942616103)) (node (lf 1157564759124213952) (lf 8707863110767084290118) (lf 1157564759124213952) (lf 1157564759124213952)))) (node (node (node (lf 1286277) (lf 3227975) (lf 1286277) (lf 1286277)) (node (lf 417811) (lf 1008911879848591424) (lf 417811) (lf 417811)) (node (lf 121510330785989) (lf 990899682174271556) (lf 121510330785989) (lf 121510330785989)) (node (lf 140203773255855) (lf 8781713116566119088160) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 981886983952629915) (lf 107212853936156) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 35738222026781) (lf 7084387480700872769566) (lf 35738222026781) (lf 35738222026781)) (node (lf 9298167940976811344076) (lf 7231862345302922264590) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 974935) (lf 1153024867290284074) (lf 974935) (lf 974935))) (node (node (lf 106113677910173) (lf 1144021519279570988) (lf 106113677910173) (lf 106113677910173)) (node (lf 106115691421857) (lf 9298023798844391161900) (lf 106115691421857) (lf 106115691421857)) (node (lf 1153045214564843680) (lf 6051252716781923729434) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 70927023726687) (lf 8707863105269526151228) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 7046766629) (lf 1144039662764933220) (lf 7046766629) (lf 7046766629)) (node (lf 1794255) (lf 806234503990509600) (lf 1794255) (lf 1794255)) (node (lf 9076870067985174806694) (lf 8781713113267584204826) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3162383) (lf 9445732879214366670928) (lf 3162383) (lf 3162383)))) (node (node (node (lf 13892837519) (lf 3539287) (lf 13892837519) (lf 13892837519)) (node (lf 417831) (lf 1135030261601239136) (lf 417831) (lf 417831)) (node (lf 1108007568553951382) (lf 990906279244038224) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8657936465) (lf 8191201135623248773156) (lf 8657936465) (lf 8657936465))) (node (node (lf 121506840682651) (lf 136352529318008) (lf 121506840682651) (lf 121506840682651)) (node (lf 106115557187765) (lf 7084360464600666636328) (lf 106115557187765) (lf 106115557187765)) (node (lf 140202833862871) (lf 1062927584633110542) (lf 140202833862871) (lf 140202833862871)) (node (lf 1153058410315186360) (lf 990906273405468714) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 2885984291) (lf 1116999922052169780) (lf 2885984291) (lf 2885984291)) (node (lf 1728707) (lf 1135017069743407162) (lf 1728707) (lf 1728707)) (node (lf 64328745918501) (lf 8560027925209495666714) (lf 64328745918501) (lf 64328745918501)) (node (lf 2105473) (lf 8117504248913009967172) (lf 2105473) (lf 2105473))) (node (node (lf 90068884478223274941366282) (lf 963856092365504540) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1695823) (lf 1153019921635999776) (lf 1695823) (lf 1695823)) (node (lf 128108608430249) (lf 936836688792338464) (lf 128108608430249) (lf 128108608430249)) (node (lf 3293467) (lf 9445804943405474496604) (lf 3293467) (lf 3293467))))) (node (node (node (node (lf 1335443) (lf 3326251) (lf 1335443) (lf 1335443)) (node (lf 3154468903) (lf 1008898685709058088) (lf 3154468903) (lf 3154468903)) (node (lf 8781650092566125265038) (lf 114361222430762) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1126030764565946594) (lf 8707745996286051516448) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 1243039680132513810) (lf 3457383) (lf 1243039680132513810) (lf 1243039680132513810)) (node (lf 8120705081) (lf 9150341751067296202780) (lf 8120705081) (lf 8120705081)) (node (lf 14967070931) (lf 1153057310265835630) (lf 14967070931) (lf 14967070931)) (node (lf 2056371) (lf 8117504231320823922724) (lf 2056371) (lf 2056371))) (node (node (lf 88521357615255) (lf 1008913529518686238) (lf 88521357615255) (lf 88521357615255)) (node (lf 9298010295745849426076) (lf 7896161319033439420456) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 8657838175) (lf 7674737325460087685134) (lf 8657838175) (lf 8657838175)) (node (lf 68727329366109) (lf 1153052355081388074) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 125905692565667) (lf 123158725681248) (lf 125905692565667) (lf 125905692565667)) (node (lf 127008023044231) (lf 882803942785318926) (lf 127008023044231) (lf 127008023044231)) (node (lf 134706081079493) (lf 8560172040397571784730) (lf 134706081079493) (lf 134706081079493)) (node (lf 141304359002361) (lf 8117504250012521594950) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 13355901063) (lf 3350935) (lf 13355901063) (lf 13355901063)) (node (lf 385069) (lf 954858788715397166) (lf 385069) (lf 385069)) (node (lf 8043744303020015894674) (lf 999902483382517820) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1135037413930401964) (lf 8191345248612301635616) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 12349284502) (lf 3539321) (lf 12349284502) (lf 12349284502)) (node (lf 94905178124558541550665770) (lf 7822284264148849655836) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 12839492374438441811996) (lf 6936696425724523053070) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 16712114405) (lf 9445777891021384646692) (lf 16712114405) (lf 16712114405))) (node (node (lf 1318945) (lf 1144021519011135528) (lf 1318945) (lf 1318945)) (node (lf 17114325179) (lf 6862999537914772619308) (lf 17114325179) (lf 17114325179)) (node (lf 141302345490653) (lf 8781641049076476379150) (lf 141302345490653) (lf 141302345490653)) (node (lf 141304224522429) (lf 8117504244514963456060) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 11745435815) (lf 1035945575126450262) (lf 11745435815) (lf 11745435815)) (node (lf 745551) (lf 806232304564568090) (lf 745551) (lf 745551)) (node (lf 131407277777123) (lf 9445669799132769419290) (lf 131407277777123) (lf 131407277777123)) (node (lf 3195139) (lf 9445777909713082318918) (lf 3195139) (lf 3195139)))) (node (node (node (lf 11611119749) (lf 3195211) (lf 11611119749) (lf 11611119749)) (node (lf 1466515) (lf 117661167190102) (lf 1466515) (lf 1466515)) (node (lf 134155184283858) (lf 1112516664463523908) (lf 134155184283858) (lf 134155184283858)) (node (lf 1144045712696787118) (lf 882795691481841700) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 2214830107) (lf 107213927677996) (lf 2214830107) (lf 2214830107)) (node (lf 68723570860085) (lf 6862963506918730334248) (lf 68723570860085) (lf 68723570860085)) (node (lf 9298154428528259072156) (lf 8191093037137563779086) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 2023639) (lf 999906875724562474) (lf 2023639) (lf 2023639))) (node (node (lf 15100813471) (lf 1035935128356700206) (lf 15100813471) (lf 15100813471)) (node (lf 141300197695649) (lf 900825490267832366) (lf 141300197695649) (lf 141300197695649)) (node (lf 15504023779) (lf 7305631313796454940698) (lf 15504023779) (lf 15504023779)) (node (lf 115457138711701987074490430) (lf 8781695117560772362300) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 128104447402149) (lf 1135043458626453624) (lf 128104447402149) (lf 128104447402149)) (node (lf 1925339) (lf 882803943993278496) (lf 1925339) (lf 1925339)) (node (lf 8121032807) (lf 7231862355198526914592) (lf 8121032807) (lf 8121032807)) (node (lf 3293455) (lf 8781713142954398154832) (lf 3293455) (lf 3293455)))) (node (node (node (lf 14027071631) (lf 3178845) (lf 14027071631) (lf 14027071631)) (node (lf 1515687) (lf 6198817663272125448220) (lf 1515687) (lf 1515687)) (node (lf 6510272597) (lf 999913474472263760) (lf 6510272597) (lf 6510272597)) (node (lf 1056873) (lf 9445579732637779984420) (lf 1056873) (lf 1056873))) (node (node (lf 12684894365) (lf 878300893853155356) (lf 12684894365) (lf 12684894365)) (node (lf 139100906021045) (lf 900822191330246696) (lf 139100906021045) (lf 139100906021045)) (node (lf 140202699612375) (lf 7305757407988951777294) (lf 140202699612375) (lf 140202699612375)) (node (lf 8523833403) (lf 1071971067906097194) (lf 8523833403) (lf 8523833403))) (node (node (lf 11208532131) (lf 109964250529850) (lf 11208532131) (lf 11208532131)) (node (lf 178127595151426) (lf 9371954901322555981888) (lf 178127595151426) (lf 178127595151426)) (node (lf 107598678076773038304280612) (lf 990876586591207450) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 8658083961) (lf 8781587035567761784900) (lf 8658083961) (lf 8658083961))) (node (node (lf 3020251173) (lf 1134992878205894684) (lf 3020251173) (lf 3020251173)) (node (lf 5436465167) (lf 1112496871106445348) (lf 5436465167) (lf 5436465167)) (node (lf 136904835670185) (lf 1062937480237760544) (lf 136904835670185) (lf 136904835670185)) (node (lf 3211553) (lf 9445804944504986124382) (lf 3211553) (lf 3211553)))))) (node (node (node (node (node (lf 286739) (lf 3195173) (lf 286739) (lf 286739)) (node (lf 59927477723179) (lf 109961767223326) (lf 59927477723179) (lf 59927477723179)) (node (lf 6375989263) (lf 990890335318802468) (lf 6375989263) (lf 6375989263)) (node (lf 1117020815994978472) (lf 7674692299359418548256) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 221203) (lf 3342685) (lf 221203) (lf 221203)) (node (lf 1466519) (lf 8412426952121298173980) (lf 1466519) (lf 1466519)) (node (lf 189124053827668) (lf 1112518864292118608) (lf 189124053827668) (lf 189124053827668)) (node (lf 1007715) (lf 8560172045895129923620) (lf 1007715) (lf 1007715))) (node (node (lf 1302559) (lf 1008913529384468508) (lf 1302559) (lf 1302559)) (node (lf 139101174472885) (lf 7896071247040891846696) (lf 139101174472885) (lf 139101174472885)) (node (lf 8265145767599913156766) (lf 8707709957593427836942) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 17114816747) (lf 1071977664975962154) (lf 17114816747) (lf 17114816747))) (node (node (lf 29140078370853) (lf 109964250579008) (lf 29140078370853) (lf 29140078370853)) (node (lf 8412670172896167502018) (lf 1117019164847833190) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 128108474425541) (lf 7231970438291049119770) (lf 128108474425541) (lf 128108474425541)) (node (lf 70927023611969) (lf 8781641078763290329156) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 1613957) (lf 3473717) (lf 1613957) (lf 1613957)) (node (lf 7449468943) (lf 810742501127651372) (lf 7449468943) (lf 7449468943)) (node (lf 15101206735) (lf 135805524607018) (lf 15101206735) (lf 15101206735)) (node (lf 8389500973) (lf 8191246169420499304480) (lf 8389500973) (lf 8389500973))) (node (node (lf 10671562903) (lf 3342701) (lf 10671562903) (lf 10671562903)) (node (lf 16711622837) (lf 900814493943431196) (lf 16711622837) (lf 16711622837)) (node (lf 9224371956933029675162) (lf 7231817309306648477710) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2007157) (lf 9445669804630327558180) (lf 2007157) (lf 2007157))) (node (node (lf 87421577519247) (lf 878300894658461736) (lf 87421577519247) (lf 87421577519247)) (node (lf 4228341791) (lf 8412724196293774934056) (lf 4228341791) (lf 4228341791)) (node (lf 6510321745) (lf 8781541969884674048014) (lf 6510321745) (lf 6510321745)) (node (lf 141304224768237) (lf 8560172059089269456956) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 125905424130181) (lf 139651400097918) (lf 125905424130181) (lf 125905424130181)) (node (lf 114912455614661) (lf 990890333842407438) (lf 114912455614661) (lf 114912455614661)) (node (lf 9003074085041039229092) (lf 8117459189826991996954) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 141304358772929) (lf 9445669823322025230406) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 17717067782) (lf 3195205) (lf 17717067782) (lf 17717067782)) (node (lf 368681) (lf 1008905282778824756) (lf 368681) (lf 368681)) (node (lf 6241820741) (lf 1071960077420576828) (lf 6241820741) (lf 6241820741)) (node (lf 7449927727) (lf 8560289137286418513952) (lf 7449927727) (lf 7449927727))) (node (node (lf 85231410240267290920763402) (lf 3441021) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1126004373065261234) (lf 1135017067730141212) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 139103053766813) (lf 8191075022739054264334) (lf 139103053766813) (lf 139103053766813)) (node (lf 16980549813) (lf 891816085010481194) (lf 16980549813) (lf 16980549813))) (node (node (lf 1297071879269629980) (lf 109964250415148) (lf 1297071879269629980) (lf 1297071879269629980)) (node (lf 4362592289) (lf 7084387488397454164012) (lf 4362592289) (lf 4362592289)) (node (lf 123709890896033) (lf 9445732842930482954254) (lf 123709890896033) (lf 123709890896033)) (node (lf 9445872513900345131228) (lf 9445669817824467091516) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 15503581351) (lf 1035951072684589152) (lf 15503581351) (lf 15503581351)) (node (lf 876635) (lf 882803943590625306) (lf 876635) (lf 876635)) (node (lf 131407143526599) (lf 9445723842328297963546) (lf 131407143526599) (lf 131407143526599)) (node (lf 3547567) (lf 8560280156475442823248) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9961593105863866925062) (lf 3178833) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 93091568025198314593337380) (lf 963886878691082324) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5839151175) (lf 936857586157355078) (lf 5839151175) (lf 5839151175)) (node (lf 7449944145) (lf 1044925280483098660) (lf 7449944145) (lf 7449944145))) (node (node (lf 51131384569883) (lf 107215269855296) (lf 51131384569883) (lf 51131384569883)) (node (lf 68723839311925) (lf 9150359772062875484200) (lf 68723839311925) (lf 68723839311925)) (node (lf 69825498701855) (lf 846754799298101262) (lf 69825498701855) (lf 69825498701855)) (node (lf 141303956283625) (lf 936857579513495594) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 123708011454621) (lf 878304193998700596) (lf 123708011454621) (lf 123708011454621)) (node (lf 1153027620231119008) (lf 7896071253637961613364) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15772442787) (lf 8707583863400931000346) (lf 15772442787) (lf 15772442787)) (node (lf 140204578824415) (lf 7674737355146901635140) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 127555698237606) (lf 774704908015599644) (lf 127555698237606) (lf 127555698237606)) (node (lf 1712333) (lf 1112503467907874848) (lf 1712333) (lf 1712333)) (node (lf 8121032745) (lf 8560027928508030550048) (lf 8121032745) (lf 8121032745)) (node (lf 3277077) (lf 8781650099156684619868) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1106053) (lf 3326245) (lf 1106053) (lf 1106053)) (node (lf 11068532865973856059428) (lf 774711505085366312) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 16040730831) (lf 1071955128611618852) (lf 16040730831) (lf 16040730831)) (node (lf 7449960491) (lf 8781496943784004911136) (lf 7449960491) (lf 7449960491))) (node (node (lf 945853788618670227) (lf 3391845) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1368215) (lf 6641584557038233780252) (lf 1368215) (lf 1368215)) (node (lf 8255152219) (lf 1153057308252569680) (lf 8255152219) (lf 8255152219)) (node (lf 2007267) (lf 7674737337554715590692) (lf 2007267) (lf 2007267))) (node (node (lf 34636831121423) (lf 1144021518205829148) (lf 34636831121423) (lf 34636831121423)) (node (lf 103915996946589) (lf 963880282695057448) (lf 103915996946589) (lf 103915996946589)) (node (lf 9371950412022486253726) (lf 7674728318260832927758) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 16846119099) (lf 1071978764487606314) (lf 16846119099) (lf 16846119099))) (node (node (lf 10773132750418941878306) (lf 1026927930309902400) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 1630279) (lf 9372081032898448162936) (lf 1630279) (lf 1630279)) (node (lf 125909316706469) (lf 8560136011600552755226) (lf 125909316706469) (lf 125909316706469)) (node (lf 8658067553) (lf 8781650085962545086532) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 188423) (lf 3522871) (lf 188423) (lf 188423)) (node (lf 104465350049934) (lf 954857689203769388) (lf 104465350049934) (lf 104465350049934)) (node (lf 5704933395) (lf 891816092325429308) (lf 5704933395) (lf 5704933395)) (node (lf 139104127639725) (lf 9445624766435030515744) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 14429642899) (lf 3391859) (lf 14429642899) (lf 14429642899)) (node (lf 12416524441) (lf 9297942725255005323292) (lf 12416524441) (lf 12416524441)) (node (lf 68725987057693) (lf 8191048001141289992206) (lf 68725987057693) (lf 68725987057693)) (node (lf 8121131061) (lf 8781641061171104284708) (lf 8121131061) (lf 8121131061))) (node (node (lf 122608365592719) (lf 954870334661230632) (lf 122608365592719) (lf 122608365592719)) (node (lf 8523341855) (lf 8486529186987256873000) (lf 8523341855) (lf 8523341855)) (node (lf 53332555735073) (lf 8560226076996030562318) (lf 53332555735073) (lf 53332555735073)) (node (lf 139105067180221) (lf 7674737350748855124028) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 8412490009117514285188) (lf 1035944475614822484) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1044949476249747652) (lf 1062947927880466446) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 9003074085041038983332) (lf 8781541976481743814682) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 141303956119745) (lf 8781641079862801956934) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 122891) (lf 3342661) (lf 122891) (lf 122891)) (node (lf 434227) (lf 1008908581313708090) (lf 434227) (lf 434227)) (node (lf 696389) (lf 1112497972765573188) (lf 696389) (lf 696389)) (node (lf 131407411994799) (lf 8707908125872637149216) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 85232590957989897410068490) (lf 3408255) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1548349) (lf 9297933719155262193694) (lf 1548349) (lf 1548349)) (node (lf 139103322218701) (lf 9445453619753585475598) (lf 139103322218701) (lf 139103322218701)) (node (lf 991351) (lf 1044938474622779434) (lf 991351) (lf 991351))) (node (node (lf 1297089473536073758) (lf 1035935128222482476) (lf 1297089473536073758) (lf 1297089473536073758)) (node (lf 4362543137) (lf 900825490133614636) (lf 4362543137) (lf 4362543137)) (node (lf 1013431976714698912) (lf 8781713106670514438158) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 9335178535360133824700) (lf 8781641074365243818044) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 57727112241189) (lf 1035953271707844708) (lf 57727112241189) (lf 57727112241189)) (node (lf 1794253) (lf 1062947928685772826) (lf 1794253) (lf 1794253)) (node (lf 9076870068535266394278) (lf 8707908122574102265882) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3260681) (lf 8560289163674697580624) (lf 3260681) (lf 3260681)))) (node (node (node (lf 11745222791) (lf 3293521) (lf 11745222791) (lf 11745222791)) (node (lf 1098981675520925874) (lf 1117010365533585494) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 122609976631495) (lf 1112516664597741638) (lf 122609976631495) (lf 122609976631495)) (node (lf 909393) (lf 7305757420083579682852) (lf 909393) (lf 909393))) (node (node (lf 6241624093) (lf 123158389784672) (lf 6241624093) (lf 6241624093)) (node (lf 68723570810909) (lf 900815594260381736) (lf 68723570810909) (lf 68723570810909)) (node (lf 105785658228184424664121374) (lf 990869989521440782) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 9445854497302812360888) (lf 1062958370958917674) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 15101075617) (lf 1008913530995081268) (lf 15101075617) (lf 15101075617)) (node (lf 581699) (lf 1135017069340753972) (lf 581699) (lf 581699)) (node (lf 59930430971973) (lf 7231862351899992031258) (lf 59930430971973) (lf 59930430971973)) (node (lf 9445881521099733975230) (lf 8707755023276515573828) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 32438747488291) (lf 864776900563173404) (lf 32438747488291) (lf 32438747488291)) (node (lf 15906611405) (lf 1112518861070893088) (lf 15906611405) (lf 15906611405)) (node (lf 128108608659625) (lf 846764694902751264) (lf 128108608659625) (lf 128108608659625)) (node (lf 3195163) (lf 9445777921807710224476) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 1204359) (lf 3244331) (lf 1204359) (lf 1204359)) (node (lf 15906349229) (lf 864783497632940072) (lf 15906349229) (lf 15906349229)) (node (lf 16040845519) (lf 107764152565802) (lf 16040845519) (lf 16040845519)) (node (lf 16846266603) (lf 8117450185926272122912) (lf 16846266603) (lf 16846266603))) (node (node (lf 151736094523410) (lf 3359079) (lf 151736094523410) (lf 151736094523410)) (node (lf 4362543157) (lf 7822176177757792567324) (lf 4362543157) (lf 4362543157)) (node (lf 14832853203) (lf 1112518865231642718) (lf 14832853203) (lf 14832853203)) (node (lf 2023635) (lf 8707755005684329529380) (lf 2023635) (lf 2023635))) (node (node (lf 52228882915343) (lf 109964250300446) (lf 52228882915343) (lf 52228882915343)) (node (lf 7084401006900703232156) (lf 1117002670025932840) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 70925010329693) (lf 8707745986390446866446) (lf 70925010329693) (lf 70925010329693)) (node (lf 70926889492573) (lf 1153049056546455594) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 10773348927599370633253) (lf 1144021520621748288) (lf 10773348927599370633253) (lf 10773348927599370633253)) (node (lf 127008023060679) (lf 1112479277443743758) (lf 127008023060679) (lf 127008023060679)) (node (lf 134705812644037) (lf 7674728324857902694426) (lf 134705812644037) (lf 134705812644037)) (node (lf 8658034753) (lf 8781713136357328388164) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 10134610055) (lf 3277117) (lf 10134610055) (lf 10134610055)) (node (lf 1071961176664227982) (lf 1135001674298916908) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14698602707) (lf 936852084572684348) (lf 14698602707) (lf 14698602707)) (node (lf 1135037413930598604) (lf 8707800039481580060704) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 101165808427158) (lf 3408249) (lf 101165808427158) (lf 101165808427158)) (node (lf 33539064422427) (lf 900822190524940316) (lf 33539064422427) (lf 33539064422427)) (node (lf 105181121531399715726983196) (lf 9445426598155821203470) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 7852564565) (lf 8781650068370359042084) (lf 7852564565) (lf 7852564565))) (node (node (lf 8191210140627843104910) (lf 1035935127954047016) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 17114341567) (lf 6862972516317008347180) (lf 17114341567) (lf 17114341567)) (node (lf 8657838113) (lf 8191345238716696985614) (lf 8657838113) (lf 8657838113)) (node (lf 141304224719037) (lf 8707755018878469062716) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 6912548903) (lf 1008923970718318603) (lf 6912548903) (lf 6912548903)) (node (lf 127557309112518) (lf 1153019920428040206) (lf 127557309112518) (lf 127557309112518)) (node (lf 61029808365639) (lf 8560226083593100328986) (lf 61029808365639) (lf 61029808365639)) (node (lf 1157564758855778496) (lf 8781650087062056714310) (lf 1157564758855778496) (lf 1157564758855778496)))) (node (node (node (lf 1417349) (lf 3260743) (lf 1417349) (lf 1417349)) (node (lf 1482931) (lf 1026926278358106176) (lf 1482931) (lf 1482931)) (node (lf 134705007206597) (lf 999906881429028932) (lf 134705007206597) (lf 134705007206597)) (node (lf 1144045712696983758) (lf 9445795903220870905888) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 981886983818403986) (lf 92369177608203) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 68723839311931) (lf 8265096195010743402526) (lf 68723839311931) (lf 68723839311931)) (node (lf 8265136760400524181660) (lf 7305649321597894688782) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 2040055) (lf 891820483057057834) (lf 2040055) (lf 2040055))) (node (node (lf 10805829785) (lf 878304193596047406) (lf 10805829785) (lf 10805829785)) (node (lf 141300197744801) (lf 954873083708735532) (lf 141300197744801) (lf 141300197744801)) (node (lf 1153045214430625952) (lf 720660605593452570) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 115457138711704186634747998) (lf 8781650081564498575420) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 3825541157) (lf 1117019164512288870) (lf 3825541157) (lf 3825541157)) (node (lf 1925327) (lf 1112479278651703328) (lf 1925327) (lf 1925327)) (node (lf 1908841) (lf 9445795899922336022554) (lf 1908841) (lf 1908841)) (node (lf 3211535) (lf 8707908152260916215888) (lf 3211535) (lf 3211535)))) (node (node (node (lf 927837191354310790) (lf 3211609) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 93696104730989123072213014) (lf 1144037460855996512) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1108003719927611542) (lf 1112510068198965328) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1056877) (lf 8560136017098110894116) (lf 1056877) (lf 1056877))) (node (node (lf 12684861595) (lf 138551552573564) (lf 12684861595) (lf 12684861595)) (node (lf 106115557187757) (lf 900818892795314216) (lf 106115557187757) (lf 106115557187757)) (node (lf 123710025162911) (lf 1071934784022069262) (lf 123710025162911) (lf 123710025162911)) (node (lf 2056315) (lf 999913472794427434) (lf 2056315) (lf 2056315))) (node (node (lf 6644080675) (lf 1135014320561684532) (lf 6644080675) (lf 6644080675)) (node (lf 1859779) (lf 1008916280579457088) (lf 1859779) (lf 1859779)) (node (lf 59930162274341) (lf 882790193923702810) (lf 59930162274341) (lf 59930162274341)) (node (lf 70927023841401) (lf 8191291225207982391364) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 90068884532267570048622602) (lf 1008892088639291420) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 5436465223) (lf 98417296883748) (lf 5436465223) (lf 5436465223)) (node (lf 136904835899593) (lf 990879885126090784) (lf 136904835899593) (lf 136904835899593)) (node (lf 3326235) (lf 8707908159957497610334) (lf 3326235) (lf 3326235))))) (node (node (node (node (lf 1597587) (lf 3522861) (lf 1597587) (lf 1597587)) (node (lf 4228243499) (lf 1026913084218572840) (lf 4228243499) (lf 4228243499)) (node (lf 1712209) (lf 120958292295722) (lf 1712209) (lf 1712209)) (node (lf 1941613) (lf 8781532972581023940640) (lf 1941613) (lf 1941613))) (node (node (lf 151738242203676) (lf 3539303) (lf 151738242203676) (lf 151738242203676)) (node (lf 8120639529) (lf 9297915703657241051164) (lf 8120639529) (lf 8120639529)) (node (lf 16846151899) (lf 5903651735997144842254) (lf 16846151899) (lf 16846151899)) (node (lf 1859795) (lf 8191291207615796346916) (lf 1859795) (lf 1859795))) (node (node (lf 105014166282395) (lf 1135014319085289502) (lf 105014166282395) (lf 105014166282395)) (node (lf 9298023808193998979228) (lf 8265096200508301541416) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 6510338081) (lf 8117459183229922230286) (lf 6510338081) (lf 6510338081)) (node (lf 68726792364093) (lf 7305793462074738245692) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 99517413531813) (lf 125357748936804) (lf 99517413531813) (lf 99517413531813)) (node (lf 8486466157489772093634) (lf 891811142040076302) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 134706081079461) (lf 8707745992987516633114) (lf 134706081079461) (lf 134706081079461)) (node (lf 141304359002337) (lf 8191291226307494019142) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 13356032135) (lf 3375425) (lf 13356032135) (lf 13356032135)) (node (lf 4362461225) (lf 1008901984243941422) (lf 4362461225) (lf 4362461225)) (node (lf 1744981) (lf 1112511166368432188) (lf 1744981) (lf 1744981)) (node (lf 9298226494919463764140) (lf 8560280130087163756576) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 101165808427158) (lf 3187075) (lf 101165808427158) (lf 101165808427158)) (node (lf 94905178124558541550665754) (lf 8265006121918684200988) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123709890978005) (lf 7231844330904412749838) (lf 123709890978005) (lf 123709890978005)) (node (lf 16712114389) (lf 8781713118765142343716) (lf 16712114389) (lf 16712114389))) (node (node (lf 35736342749213) (lf 878297596391964716) (lf 35736342749213) (lf 35736342749213)) (node (lf 12819226783) (lf 7084360466799689891884) (lf 12819226783) (lf 12819226783)) (node (lf 123710025212065) (lf 9445723835731228196878) (lf 123710025212065) (lf 123710025212065)) (node (lf 139104664527069) (lf 8191291220809935880252) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 15503532199) (lf 1117010368419266646) (lf 15503532199) (lf 15503532199)) (node (lf 876623) (lf 1112477079225761818) (lf 876623) (lf 876623)) (node (lf 128108608643271) (lf 8191345245313766752282) (lf 128108608643271) (lf 128108608643271)) (node (lf 3227907) (lf 8781713137456840015942) (lf 3227907) (lf 3227907)))) (node (node (node (lf 112161730035844) (lf 3244363) (lf 112161730035844) (lf 112161730035844)) (node (lf 1482805) (lf 123158725328992) (lf 1482805) (lf 1482805)) (node (lf 134154714497220) (lf 1062957276212330564) (lf 134154714497220) (lf 134154714497220)) (node (lf 1144045712428351662) (lf 891802890870800420) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 33537319477275) (lf 107214061895726) (lf 33537319477275) (lf 33537319477275)) (node (lf 68723570860077) (lf 7084324435803647606824) (lf 68723570860077) (lf 68723570860077)) (node (lf 9298167940976408625308) (lf 8560027918612425900046) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 2039929) (lf 1044942872669356074) (lf 2039929) (lf 2039929))) (node (node (lf 10805813401) (lf 1116999921649516590) (lf 10805813401) (lf 10805813401)) (node (lf 869299194305118368) (lf 8265006131814288850990) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 15772459235) (lf 7674566195271317061658) (lf 15772459235) (lf 15772459235)) (node (lf 141304358985967) (lf 9445777904215524180028) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 128105521160357) (lf 1144050657881211000) (lf 128105521160357) (lf 128105521160357)) (node (lf 1053962173398220994) (lf 1112496870838009888) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 7047274537) (lf 7305649331493499338784) (lf 7047274537) (lf 7047274537)) (node (lf 3326223) (lf 9445795929609149972560) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1712289) (lf 3195229) (lf 1712289) (lf 1712289)) (node (lf 1515671) (lf 6346391615862070296604) (lf 1515671) (lf 1515671)) (node (lf 8120885333) (lf 1112511167710609488) (lf 8120885333) (lf 8120885333)) (node (lf 860241) (lf 7305793448880598712356) (lf 860241) (lf 860241))) (node (node (lf 14832378013) (lf 878304192388087836) (lf 14832378013) (lf 14832378013)) (node (lf 139100906021037) (lf 8264979106917989695528) (lf 139100906021037) (lf 139100906021037)) (node (lf 122610245099679) (lf 7674692289463813898254) (lf 122610245099679) (lf 122610245099679)) (node (lf 17114833147) (lf 1153035862406725674) (lf 17114833147) (lf 17114833147))) (node (node (lf 15235063971) (lf 1008913531397734458) (lf 15235063971) (lf 15235063971)) (node (lf 1459221260487139394) (lf 9298276011418640646208) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 107598382910851810972958756) (lf 999883785980166170) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 70927023808609) (lf 9445669822222513602628) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 4094009387) (lf 1144000077460652060) (lf 4094009387) (lf 4094009387)) (node (lf 6375989319) (lf 891811143516471332) (lf 6375989319) (lf 6375989319)) (node (lf 1117020816129425608) (lf 1071944679626719264) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3244321) (lf 8781713156148537688168) (lf 3244321) (lf 3244321)))))) (node (node (node (node (node (lf 548883) (lf 3227941) (lf 548883) (lf 548883)) (node (lf 4094009381) (lf 954849992622374942) (lf 4094009381) (lf 4094009381)) (node (lf 7449731087) (lf 1044933530847346724) (lf 7449731087) (lf 7449731087)) (node (lf 1925227) (lf 8191201133424225517600) (lf 1925227) (lf 1925227))) (node (node (lf 679955) (lf 3162463) (lf 679955) (lf 679955)) (node (lf 1564839) (lf 9371657643955939688476) (lf 1564839) (lf 1564839)) (node (lf 1794139) (lf 1071971072536854608) (lf 1794139) (lf 1794139)) (node (lf 111830139851395718072385586) (lf 8707745998485074772004) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 18144022454287) (lf 1026927927893983260) (lf 18144022454287) (lf 18144022454287)) (node (lf 106115557073053) (lf 8265006128515753967656) (lf 106115557073053) (lf 106115557073053)) (node (lf 9371954918371161194654) (lf 8781496933888400261134) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 17114816731) (lf 1153042459476590634) (lf 17114816731) (lf 17114816731))) (node (node (lf 55528357437477) (lf 954870336271843392) (lf 55528357437477) (lf 55528357437477)) (node (lf 7822338331541218279556) (lf 8412724221582542372950) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 128108474425509) (lf 7305757414586021543962) (lf 128108474425509) (lf 128108474425509)) (node (lf 8658067577) (lf 9445723865418042146884) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 13221798021) (lf 3522869) (lf 13221798021) (lf 13221798021)) (node (lf 61026049810447) (lf 837764098891923500) (lf 61026049810447) (lf 61026049810447)) (node (lf 15101206729) (lf 130853897093162) (lf 15101206729) (lf 15101206729)) (node (lf 13429788191944845590572) (lf 8560181050895361425440) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 10268893319) (lf 3285391) (lf 10268893319) (lf 10268893319)) (node (lf 12953526441) (lf 7822194192156302082076) (lf 12953526441) (lf 12953526441)) (node (lf 1810525) (lf 7305604285601620901902) (lf 1810525) (lf 1810525)) (node (lf 8389599349) (lf 8191345250811324891172) (lf 8389599349) (lf 8389599349))) (node (node (lf 105014032031887) (lf 878304193193394216) (lf 105014032031887) (lf 105014032031887)) (node (lf 8523341883) (lf 9150593959243499175976) (lf 8523341883) (lf 8523341883)) (node (lf 8657838173) (lf 9445624756539425865742) (lf 8657838173) (lf 8657838173)) (node (lf 141304224768221) (lf 8707746011679214305340) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 125906229502117) (lf 963886881576763476) (lf 125906229502117) (lf 125906229502117)) (node (lf 128106595147973) (lf 999897533097164814) (lf 128106595147973) (lf 128106595147973)) (node (lf 8707908163813707907236) (lf 8191246166121964421146) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 141304224751841) (lf 8191345269503022563398) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 17717067782) (lf 3227973) (lf 17717067782) (lf 17717067782)) (node (lf 532525) (lf 1026919681288339508) (lf 532525) (lf 532525)) (node (lf 7852499029) (lf 1153024870713393212) (lf 7852499029) (lf 7852499029)) (node (lf 8523735087) (lf 8707863089876363362336) (lf 8523735087) (lf 8523735087))) (node (node (lf 85232590831888008332066826) (lf 3539325) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 9224227824150620029082) (lf 9150611967044938924060) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 123709890928845) (lf 8560009904213916385294) (lf 123709890928845) (lf 123709890928845)) (node (lf 16443547861) (lf 936852081955274794) (lf 16443547861) (lf 16443547861))) (node (node (lf 1297089471455674396) (lf 954870334929666092) (lf 1297089471455674396) (lf 1297089471455674396)) (node (lf 4362575905) (lf 900822191598682156) (lf 4362575905) (lf 4362575905)) (node (lf 141302345474209) (lf 8707908115977032499214) (lf 141302345474209) (lf 141302345474209)) (node (lf 9445872513900345131196) (lf 8191345264005464424508) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 15503515783) (lf 1117015865977405536) (lf 15503515783) (lf 15503515783)) (node (lf 12175328519692063621130) (lf 936833390257528858) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 127008828350631) (lf 8560289133987883630618) (lf 127008828350631) (lf 127008828350631)) (node (lf 3178761) (lf 8707854109065387671632) (lf 3178761) (lf 3178761)))) (node (node (node (lf 9961593105864873598986) (lf 3211601) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 134702859460773) (lf 1008922874964869204) (lf 134702859460773) (lf 134702859460773)) (node (lf 6376054855) (lf 1112503470458011718) (lf 6376054855) (lf 6376054855)) (node (lf 909417) (lf 1062939679261016100) (lf 909417) (lf 909417))) (node (node (lf 4093911069) (lf 13423370392) (lf 4093911069) (lf 4093911069)) (node (lf 68723839311917) (lf 9297933724652820332584) (lf 68723839311917) (lf 68723839311917)) (node (lf 69825364418639) (lf 882783596853936142) (lf 69825364418639) (lf 69825364418639)) (node (lf 136905641238713) (lf 990900775847247914) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 12953329817) (lf 878307492533633076) (lf 12953329817) (lf 12953329817)) (node (lf 1153027620096901280) (lf 9298023803242437673012) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 8634112179769926238370) (lf 8781370839695903424538) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 140203773386943) (lf 8117459212916736180292) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 127555698237604) (lf 783712107270357020) (lf 127555698237604) (lf 127555698237604)) (node (lf 14832738501) (lf 990890335050367008) (lf 14832738501) (lf 14832738501)) (node (lf 13282196222757368004648) (lf 8707601881097975398432) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3293461) (lf 9445732885811436437596) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1204357) (lf 3309863) (lf 1204357) (lf 1204357)) (node (lf 12684992677) (lf 783718704340123688) (lf 12684992677) (lf 12684992677)) (node (lf 14966972615) (lf 1153019921904435236) (lf 14966972615) (lf 14966972615)) (node (lf 8255266859) (lf 9445579730438756728864) (lf 8255266859) (lf 8255266859))) (node (node (lf 3557007379) (lf 3424613) (lf 3557007379) (lf 3557007379)) (node (lf 2023591) (lf 6862945485923151052828) (lf 2023591) (lf 2023591)) (node (lf 6241869851) (lf 1062970470351863900) (lf 6241869851) (lf 6241869851)) (node (lf 2007251) (lf 8117459195324550135844) (lf 2007251) (lf 2007251))) (node (node (lf 52229017165839) (lf 878294296917508126) (lf 52229017165839) (lf 52229017165839)) (node (lf 139100905971885) (lf 1008916278968844328) (lf 139100905971885) (lf 139100905971885)) (node (lf 1843297) (lf 8117450176030667472910) (lf 1843297) (lf 1843297)) (node (lf 9372081034554964132026) (lf 1153043558988234794) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 10773348923201055662114) (lf 1035935129564659776) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 12027664488512300269574) (lf 806229005224329230) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 134706081112293) (lf 8707709964190497603610) (lf 134706081112293) (lf 134706081112293)) (node (lf 8658067521) (lf 8707908145663846449220) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 319495) (lf 3359035) (lf 319495) (lf 319495)) (node (lf 130854635823270) (lf 1008900884732313644) (lf 130854635823270) (lf 130854635823270)) (node (lf 14430150867) (lf 1112497972228702268) (lf 14430150867) (lf 14430150867)) (node (lf 139104127590605) (lf 8117504229121800667168) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10671546503) (lf 3424627) (lf 10671546503) (lf 10671546503)) (node (lf 16711622825) (lf 7084360458003596869660) (lf 16711622825) (lf 16711622825)) (node (lf 68725718556701) (lf 8559982882616152113166) (lf 68725718556701) (lf 68725718556701)) (node (lf 8389566565) (lf 9445723847825856102436) (lf 8389566565) (lf 8389566565))) (node (node (lf 7010483411371519295630) (lf 963877533915988008) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 12953575611) (lf 9150611973642008690728) (lf 12953575611) (lf 12953575611)) (node (lf 70925010313249) (lf 8707800029585975410702) (lf 70925010313249) (lf 70925010313249)) (node (lf 139105067049149) (lf 8117459208518689669180) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 8412526037914533249156) (lf 1117009268907638868) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 114362699792580) (lf 1112518859862933518) (lf 114362699792580) (lf 114362699792580)) (node (lf 1892455) (lf 9445624763136495632410) (lf 1892455) (lf 1892455)) (node (lf 1157564759124410592) (lf 9445723866517553774662) (lf 1157564759124410592) (lf 1157564759124410592)))) (node (node (node (lf 221195) (lf 3162439) (lf 221195) (lf 221195)) (node (lf 483379) (lf 109964048924736) (lf 483379) (lf 483379)) (node (lf 6241820741) (lf 936856486645727300) (lf 6241820741) (lf 6241820741)) (node (lf 140203773485231) (lf 8781695102167609573408) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 837756402579759250) (lf 3473791) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 35738222026805) (lf 9371720695450234617886) (lf 35738222026805) (lf 35738222026805)) (node (lf 139103322218653) (lf 738668407033200654) (lf 139103322218653) (lf 139103322218653)) (node (lf 1040503) (lf 1062952873400696874) (lf 1040503) (lf 1040503))) (node (node (lf 1297089473536073756) (lf 1116999921515298860) (lf 1297089473536073756) (lf 1297089473536073756)) (node (lf 8657575969) (lf 8265006130714777223212) (lf 8657575969) (lf 8657575969)) (node (lf 1153045214564941984) (lf 9445795893325266255886) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 9445872510601273245884) (lf 9445723861019995635772) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 335911) (lf 1117018065000661092) (lf 335911) (lf 335911)) (node (lf 1925325) (lf 1112518860668239898) (lf 1925325) (lf 1925325)) (node (lf 9076843046387410583718) (lf 8781695098869074690074) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3293449) (lf 8707863116264642429008) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13892706439) (lf 3342673) (lf 13892706439) (lf 13892706439)) (node (lf 1098979476296319140) (lf 1026943870544150624) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 122609976533143) (lf 1112518863621029958) (lf 122609976533143) (lf 122609976533143)) (node (lf 8657936489) (lf 7674692301558441803812) (lf 8657936489) (lf 8657936489))) (node (node (lf 10805813403) (lf 125357413040228) (lf 10805813403) (lf 10805813403)) (node (lf 95509714830349899919622172) (lf 8264925063722461151272) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 123710025195735) (lf 999877188910399502) (lf 123710025195735) (lf 123710025195735)) (node (lf 1153058410315284664) (lf 1071965570347876394) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1335331) (lf 1026927929504596020) (lf 1335331) (lf 1335331)) (node (lf 1614019) (lf 9298023806540972556346) (lf 1614019) (lf 1614019)) (node (lf 59930430971941) (lf 7305649328194964455450) (lf 59930430971941) (lf 59930430971941)) (node (lf 9445881518900173848766) (lf 8781541999571487998020) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 58827831861283) (lf 109961633005596) (lf 58827831861283) (lf 58827831861283)) (node (lf 1810637) (lf 1071955128343183392) (lf 1810637) (lf 1810637)) (node (lf 136904835915977) (lf 882793492458586144) (lf 136904835915977) (lf 136904835915977)) (node (lf 3244315) (lf 8781713149551467921500) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 1335431) (lf 3260715) (lf 1335431) (lf 1335431)) (node (lf 129754989961380) (lf 109962438311976) (lf 129754989961380) (lf 129754989961380)) (node (lf 14966972559) (lf 135802839924778) (lf 14966972559) (lf 14966972559)) (node (lf 16040943843) (lf 8191237162221244547104) (lf 16040943843) (lf 16040943843))) (node (node (lf 151738242007058) (lf 3408231) (lf 151738242007058) (lf 151738242007058)) (node (lf 3825639465) (lf 8264898035527627112476) (lf 3825639465) (lf 3825639465)) (node (lf 16846135515) (lf 1112518865902731368) (lf 16846135515) (lf 16846135515)) (node (lf 2056419) (lf 8781541981979301953572) (lf 2056419) (lf 2056419))) (node (node (lf 86441664369572614550798358) (lf 954870333990141982) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 9298023808194401697948) (lf 1135017068535447592) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 53332690051105) (lf 8781532962685419290638) (lf 53332690051105) (lf 53332690051105)) (node (lf 70926889492541) (lf 1071986461069115434) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 95119098552483) (lf 116561655914580) (lf 95119098552483) (lf 95119098552483)) (node (lf 118210990497927) (lf 98415820488718) (lf 118210990497927) (lf 118210990497927)) (node (lf 134705812644005) (lf 8117450182627737239578) (lf 134705812644005) (lf 134705812644005)) (node (lf 70926620958785) (lf 9445795923012080205892) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 11208351879) (lf 3309885) (lf 11208351879) (lf 11208351879)) (node (lf 3154485289) (lf 864786796167823406) (lf 3154485289) (lf 3154485289)) (node (lf 14430134419) (lf 1112503469786923068) (lf 14430134419) (lf 14430134419)) (node (lf 1135037413930598572) (lf 8781587015776552484896) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 10738671766) (lf 3449251) (lf 10738671766) (lf 10738671766)) (node (lf 34638576050203) (lf 9297996768450533867548) (lf 34638576050203) (lf 34638576050203)) (node (lf 12839492374438441861148) (lf 6051252710184853962766) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 7852564533) (lf 8707908128071660404772) (lf 7852564533) (lf 7852564533))) (node (node (lf 8191210140627843072142) (lf 1116999921246863400) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12819325103) (lf 7084333445201925619756) (lf 12819325103) (lf 12819325103)) (node (lf 70925010214945) (lf 8560280120191559106574) (lf 70925010214945) (lf 70925010214945)) (node (lf 141304224653533) (lf 8781541995173441486908) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 6912598055) (lf 1008923977362178134) (lf 6912598055) (lf 6912598055)) (node (lf 127557309112516) (lf 1153057303823384590) (lf 127557309112516) (lf 127557309112516)) (node (lf 61029808136231) (lf 8707800036183045177370) (lf 61029808136231) (lf 61029808136231)) (node (lf 1157563659344150720) (lf 8707908146763358076998) (lf 1157563659344150720) (lf 1157563659344150720)))) (node (node (node (lf 1417373) (lf 3342663) (lf 1417373) (lf 1417373)) (node (lf 1532083) (lf 1135012669415194688) (lf 1532083) (lf 1532083)) (node (lf 1098999269653364932) (lf 1112511166905303108) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1144045712696983726) (lf 9445804910420125663264) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 981886983952621714) (lf 92369177829416) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 33539064504365) (lf 6420241649148895789096) (lf 33539064504365) (lf 33539064504365)) (node (lf 9298167940976811344028) (lf 7674584203072756809742) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 2089207) (lf 936856480001851434) (lf 2089207) (lf 2089207))) (node (node (lf 106113677910169) (lf 878307492130979886) (lf 106113677910169) (lf 106113677910169)) (node (lf 141300197728441) (lf 9298167914032467279916) (lf 141300197728441) (lf 141300197728441)) (node (lf 6913040483) (lf 6936696432321592819738) (lf 6913040483) (lf 6913040483)) (node (lf 115457138711704186634747966) (lf 9445732868219250393148) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 7046766629) (lf 1135033563021803622) (lf 7046766629) (lf 7046766629)) (node (lf 1794243) (lf 98417028448288) (lf 1794243) (lf 1794243)) (node (lf 7047274597) (lf 9445804907121590779930) (lf 7047274597) (lf 7047274597)) (node (lf 3244303) (lf 8781695128555888640080) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1319055) (lf 3227993) (lf 1319055) (lf 1319055)) (node (lf 1515699) (lf 1117018062114979940) (lf 1515699) (lf 1515699)) (node (lf 1108007568553853078) (lf 999913472794427443) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 893009) (lf 8707709969688055742500) (lf 893009) (lf 893009))) (node (node (lf 14832345243) (lf 878294296783290396) (lf 14832345243) (lf 14832345243)) (node (lf 106115557187741) (lf 8264952085320225423400) (lf 106115557187741) (lf 106115557187741)) (node (lf 140202833862863) (lf 1152999578522697742) (lf 140202833862863) (lf 140202833862863)) (node (lf 8523849851) (lf 1044949469739221034) (lf 8523849851) (lf 8523849851))) (node (node (lf 2886000675) (lf 1144021519816441908) (lf 2886000675) (lf 2886000675)) (node (lf 1613893) (lf 9150593972437638709312) (lf 1613893) (lf 1613893)) (node (lf 64328208785445) (lf 891797393312661530) (lf 64328208785445) (lf 64328208785445)) (node (lf 8658083965) (lf 8560226106682844512324) (lf 8658083965) (lf 8658083965))) (node (node (lf 90068884532266470469812234) (lf 1026906487148806172) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 6376005711) (lf 846775147242684452) (lf 6376005711) (lf 6376005711)) (node (lf 136904835899561) (lf 999887084515049504) (lf 136904835899561) (lf 136904835899561)) (node (lf 3440927) (lf 8781713150650979549278) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1597603) (lf 3178801) (lf 1597603) (lf 1597603)) (node (lf 3154468879) (lf 1035920283473330216) (lf 3154468879) (lf 3154468879)) (node (lf 6510223439) (lf 122057803939882) (lf 6510223439) (lf 6510223439)) (node (lf 7315742821) (lf 9445615759235775758368) (lf 7315742821) (lf 7315742821))) (node (node (lf 1237015) (lf 3309929) (lf 1237015) (lf 1237015)) (node (lf 12953526453) (lf 6641602571436743295004) (lf 12953526453) (lf 12953526453)) (node (lf 14967070875) (lf 6051225688587089690638) (lf 14967070875) (lf 14967070875)) (node (lf 1859763) (lf 8560226089090658467876) (lf 1859763) (lf 1859763))) (node (node (lf 122606352326811) (lf 1144021518340046878) (lf 122606352326811) (lf 122606352326811)) (node (lf 4362592315) (lf 9150539916047970631720) (lf 4362592315) (lf 4362592315)) (node (lf 70925010329681) (lf 8191246159524894654478) (lf 70925010329681) (lf 70925010329681)) (node (lf 114852675792889672658419804) (lf 7674728343549600366652) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 95119098552453) (lf 126457260564582) (lf 95119098552453) (lf 95119098552453)) (node (lf 7896134315035445444742) (lf 1112497969141694478) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 130307497435301) (lf 8781532969282489057306) (lf 130307497435301) (lf 130307497435301)) (node (lf 141304359002305) (lf 8560226107782356140102) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 891803995751956615) (lf 3522881) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 385065) (lf 864790094702706740) (lf 385065) (lf 385065)) (node (lf 6241820755) (lf 1044938479656304700) (lf 6241820755) (lf 6241820755)) (node (lf 1135037413527748780) (lf 8707854082677108604960) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 12349341849) (lf 3219847) (lf 12349341849) (lf 12349341849)) (node (lf 105016045559963) (lf 9298023790048298139676) (lf 105016045559963) (lf 105016045559963)) (node (lf 139103322218715) (lf 7305631307199385174030) (lf 139103322218715) (lf 139103322218715)) (node (lf 16712114357) (lf 9445795905419894161444) (lf 16712114357) (lf 16712114357))) (node (node (lf 53328528793629) (lf 878300894926897196) (lf 53328528793629) (lf 53328528793629)) (node (lf 17114325167) (lf 900818893063749676) (lf 17114325167) (lf 17114325167)) (node (lf 141302345490641) (lf 8560289127390813863950) (lf 141302345490641) (lf 141302345490641)) (node (lf 139104664527037) (lf 8560226102284798001212) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 11745419427) (lf 1135024766928781398) (lf 11745419427) (lf 11745419427)) (node (lf 647179) (lf 806234503587856410) (lf 647179) (lf 647179)) (node (lf 131407277777095) (lf 8560280126788628873242) (lf 131407277777095) (lf 131407277777095)) (node (lf 3293443) (lf 9445795924111591833670) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1171471) (lf 3260747) (lf 1171471) (lf 1171471)) (node (lf 33538930286629) (lf 136352864862328) (lf 33538930286629) (lf 33538930286629)) (node (lf 1098999269653364932) (lf 1112518863486812228) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 9372022478413690945710) (lf 936838887815594020) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 51129505521691) (lf 107214464548916) (lf 51129505521691) (lf 51129505521691)) (node (lf 68723570860061) (lf 900814494748737576) (lf 68723570860061) (lf 68723570860061)) (node (lf 1826911) (lf 8707601871202370748430) (lf 1826911) (lf 1826911)) (node (lf 8121131113) (lf 1062957271447273514) (lf 8121131113) (lf 8121131113))) (node (node (lf 123705863938201) (lf 1135014320159031342) (lf 123705863938201) (lf 123705863938201)) (node (lf 1153027620231151800) (lf 7084387492795500675124) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15369789603) (lf 8117288053041151606810) (lf 15369789603) (lf 15369789603)) (node (lf 141304358985951) (lf 8781713131959281877052) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 101166412513444) (lf 1144052856904466556) (lf 101166412513444) (lf 101166412513444)) (node (lf 14027432133) (lf 891811143248035872) (lf 14027432133) (lf 14027432133)) (node (lf 8121032805) (lf 7674584212968361459744) (lf 8121032805) (lf 8121032805)) (node (lf 3178773) (lf 9445804936808404729936) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13959954574) (lf 3244381) (lf 13959954574) (lf 13959954574)) (node (lf 2023609) (lf 6420178592157042720796) (lf 2023609) (lf 2023609)) (node (lf 8120967255) (lf 1044949474772582480) (lf 8120967255) (lf 8120967255)) (node (lf 1056849) (lf 7674728330355460833316) (lf 1056849) (lf 1056849))) (node (node (lf 121508719763613) (lf 878307490923020316) (lf 121508719763613) (lf 121508719763613)) (node (lf 139100906021021) (lf 8412553059507934543912) (lf 139100906021021) (lf 139100906021021)) (node (lf 140202699612319) (lf 8117414147233648443406) (lf 140202699612319) (lf 140202699612319)) (node (lf 16980599019) (lf 999920069864292394) (lf 16980599019) (lf 16980599019))) (node (node (lf 15235080355) (lf 1026927929907249210) (lf 15235080355) (lf 15235080355)) (node (lf 125907840344261) (lf 9372062987713613070400) (lf 125907840344261) (lf 125907840344261)) (node (lf 107598678058756990325784612) (lf 1044919782924959770) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 70927023808577) (lf 8191345268403510935620) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 7315234859) (lf 756691609017712670) (lf 7315234859) (lf 7315234859)) (node (lf 7449731143) (lf 1112497970618089508) (lf 7449731143) (lf 7449731143)) (node (lf 1117020816129425576) (lf 1153009474127347744) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3277089) (lf 9445795942803289505896) (lf 3277089) (lf 3277089)))))))
set_option maxRecDepth 524288 in
private def p39140 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x41a28b0c02508aa114c89d5069877241a28abc76122ad457e15a8efaa2bb229c3e6515b889212ca8acc5290965455e3d987af05560d74096822b0a120f6c32d515588c6120a8a9c3e722814546023914f812e45363e487e1917e1f828a5c3df075610a28a4d0110552451e144835ca28b0424898514186de4504269514388aa114c893514188aa114c89450a38db6428a89dd0e50a0a11d4056913aa27f1ecc3d782ab06b944f628186db016211d289dd0e50a0a142423a875f050a02cc351837507ba159401047e391621f8a89cca3f05b6292a89bc1bb045d44d60ec804aa267095c1625131a14a44be0a2912d8fd622f43fc50bb892642ea895c83b100144a689383dca1431b6c85051278c32185c351512580ae2d12891cb4500ae2aca890c12121bd447e7d0871d1f3544761a3814a86ab0d5414986e90f6d446e88d8fa308063e7288dc3f907ee3ed288cc0850129445e24990f3210a142288ac01d07b9437e2a090dea2271d9c28451118ec2196a887c6b90e99443638182c4a17b0dd43514811a17a2042885c2a906b943de15a90f722130bbc40888bd1065441e167818ca20b145425b50f7877e0ef487b51039c4203746d150a5877e0eec85251018eba196a87fc8a70ffd43f645f887ca1f71b6c23a50f98d221d3287bc2b503e943ce249876121e543d624990f38a761422878d0f11e6a07fc76250f1841607f477650ef8a7a0fbc07e84930a12135426c876521db1b0c3a350eb81d612da874c36f07d600942cc8388a1cf015c5a950e58db61b5c28650e38db61b5c28146e78dce1a8a870c25d035d1fc645387f0a1bf1d8428447298e521cd435150dd845a197a86dc3cf079216fc32a435586aa0d6c14950d984b6096401050d78a4a14cc71d50d58b7e0e9c1d04821911220827f3c1210a0914c643788850842149e1dd84b28a37146c29385190a4a3f9a293c51b1f9614447e9451b8a3614c42938fc2a1a7003c868c3f100b9433e0da819ea19b0fac02e450b855a02f2283c50b07a6141a865c3d507b61412864c0ad08e541ce36b833b20e51db636b876ca18f0bf43818746a18b0abc0f250c38dee1b3c3bb86470ead430612a82a304d942fe02187d38fa642f645e87c6a17714f426c486390c60f1a85cc84510cd1bbe36a86ee88c31b5423047cb91621f2a85bc22d038a1952450c8bf114140be36a902ea16b0ac481750b3816204ba05cc0a5017142c612782bca15f09f413c812e919709e405c483d907a232646588c8a15b1b5415786eca157124408a80c6a1530a241b250a782c20d8a852c085018d211645f884488c317ec23050a3816242862178474a13f0a3409748c790a622c43eb483f907e2104463482f919620ba84ec33d0459426e17d905ca13306f42e750978b061a8a84ac6d50bee1bb2849c67f0cea19ac7ed50718daa41c2848c1bb0459423e34c8748a11b0cfc32c4a6d866a0d7a413c27514da1fda3e2c7c5104d422e36b86fd0ed142260718d58a10f1b043a4427184aa09c2842c6fd0e8d420e12a829f04d904d641188b4826304c41448134a10322fc3fd507f8d2e1d1283ec6c50e9141ee3e2883ea0f30cd41b2489b9156226a83bc6d50d7e0a9437650758ab6173a411c8c3104541ce384876c912b232c44a50718d721bb2454c8ab115141be364826ea0db095c36b87090d4509ae12a826a84df0954137506b844a39a215dc24f057508ce37e876a846308c41438232a0d30de48318096a0cf28cc2408a2ca0cb28bc3118a6e839305ec0e4506390921f9645387e4a0c310bc22e474f89320342134c25504d11d2e3a7868b0e95417e5488af305b22be282ec2570e060b22809c6d50d7629a258ec6c10e9a1a5c2d242c384ae0b0a52aca550c42295a584c6c30e992c1636a8b1c96071b640e085630b9916b65848b0508fa2c0a2d3c68b0d32116a1b3c5a70d1a16b205fc0bf04fa02da1b1c36704f20d8a591c6c70b45227e15681e482af0aa40ab80bc8f831f0444f48a39146211e458884696430a1c1af4b1f908a22fc43a4a71804a404a536c8b710550e861b883a08de71b54230c2af0de5116622c868f08c1174615680a90179079e0de85d083c7078c13d81e694d30abc3784a6594ca29a4536847b14e12c7615886f096372c6c5918b2708f62c7a58dcb1b164211f458e4b1b88fe120458d4a6594ca29ac23e8a6694cb11fc2408a64a0b707142ad85cca0b31aec375505780a207ca82ac8bd1021414e1b5856d06f5414614f8360a09f229c440504d86d615d41bd504b83ae011240cc7c11031412630883dca08f0dac1bd8193208b212c405c8891015410e24d86a2a083184431c503f917e204a81ec22500c940ee80f8802a073019480cd019102540de24f83dca06b0744819c031008940c6306822103e540be35c86ee80cb0134032502d855e077a815c2a906c940a646188aca04f22f44275025900a22fc3e450238066019280bc3410dfa405a810c05100ca0ef40f9501f917a1f4a80ec8bd0fd5406e3f69019917e1f52403c8b1100d405e36b84f90f3a1db280ac33b0e120b1a0d2c41900e906660cc81a50041404e1f58388a0230aa4807c1670179403636b8651201707142e94b318bae17845985009837a1732803c1bd0be60e542e7457b8bae155c2bd5005815211ca0cfc5570b71065e0cb819f0041) (ReplayFast.packedGroup 6 0xd1c0ab90688fd7443c0ab83bb1f3a38847cd851701d612dc43e88bf0ff63884162c347029d055e88f83fd1f861c747e740b7858e443c88d916b07e602dc0ab810500e21fac1fe8c7918fa38c41a383ef058a0d1c1fe8db301ba46148b44801892a1a8a3f5c15700e202dc163910f223645ac1f98e2118ca319c1a383ef0fd60b1609380f7058a039c40042c589321ccc3938817058a035240bc01d011644a2400cabf155a0d7411f82a715391fae082880082af02dc163910f223645ac1f9815707fa31e4718834707de448c1df83bd077636cc06e8ef5056a0bbc41a8833114e22f440b87eb03ee00140654157858e443c88d916b07e63e7463283ef224638846d18109100102de163910f0e2202dc082815707fa38c41a383ef006240546d9849901ee1364287916f029940561a3916693fb45bc0a54157820a1c448878f9d1c42319c1a390150932049407b847701ce055a273c0030081055e1f784d90eca1e940ab89fd09ce27ca80ace21068e440c8988da2816f1c44163910f223645ac1f980b707fa31e41f790152247126407b874f01a6005400e807507ba08ac30c82c4a02b0ff40188e31068e31e488d83f31b66037480a8ef5056a457c89191450a1e45c28a2c3f3228a1ebc1ed82ab233e0d728afc2c3059218648cf501587fa38c46d980dd068e31f463c911b0ec6405477a82b522461e943d1835d04fa0aa48a2849508f2299426189eaa28b0ff463e8c7907e645948a98f74816f1c44163910f22360fcc7ce8e211f423194633862107de451424c80f709b61d3c219801d0112039c1ee80b713ee1b1c89351459c420d1c88191451b45446e88d83fd07fe3f42887c3f507ee19dc7d95081a24e19525a8c8190fe520b613a88411059200688191bc858f01dc16344758f66443c3da42c7858e11d48dd83f523860d1c8b5880116a203ac1b1874b22f12d4638c871d1fb920067e386751f9511d6163880107ea457c840876108ea143c40083f522d60b1c5a8919322ea041409491731be6465c6ae5175a3260fd48b991748fdb22fc3f6519d829e457602587ffa2ba1ffa8bac3f307762f9471784b71106222441b82ef056637cc15a8d5d093e035c8ba850ca3270fd41dd8249068e38bc25b803123232204453918b8f9a01125a8c3f516a238d438e8e2e88eb42043b082c707e6455c23a812b00e2196c32e83db0c321b648c98502a2c7458c07280eb1ab9458e71780dd1b6111d61f982c72102455c3b085090a0e0f6c24d849d0db6467c3a686b90f6a0d7413e8474a2bf039c0768e2ea283008c0d750f1854e0d72840c80107fe0fd41638fc91c6e3f6c38e834701d641a61dd8529227536ae840887c90030b1c1f983bb236e1d8487888011c42447c7cd834701d636ac83485090a1e44ee25b90f7a38e21f2834c105025246f26d5c3f307b6127c32d8da3043243dc7724801858e19dc20f8fab1c520d1c075814f100220ec2248530858f01dc6d591bb07ea470c0738dab06c646ec1fa91c3058e143c5a8c34722e51d9605f89ec858f0fd41ff906922d60d1c24983f322761c44163810502521d9406e8db70cea36ea3b2d16b0eca19d48b147659b7645dc8b442c787de124c8898509222e1d9434886c30d72135407b8057058e2d3c5a88b450f2645da89dc3f507de13648c8805722822d3c3c68fdca0d3424c7ef4dab89260fcc29d90690ec243cc8ab91b90a060414094806b00e21c4439987270db646746d583f522d6470489d834722be462c5e49127085e02fc5148a2f0f52419a8afc6db07b20fbc02a805709aa10bc86c9126a2771b6c1f78be3237e449c02b842f09a936ae878913b2206038433b8daaa27746f433b8e29231636aa834d1b707ea0ffc7ed8e370416039c1fa83ff1c6e0d1c1f990690e2244ec08281291b72457c8b4513b8e6643d43cf913b22c302fc514513b892614ec28283ef00aa015c26a842f227541a61ff83f50a760fbc24983f309a6136421e80f71b7202148989069020a45847bd51c7917e47163fd814ea38738d433a8e38a2c7458c6db51c18db60f3c06c84d5085e449c0738be2a37f35746f982b522d2090459a51bd9c42368c7728347232d46ee8dd8fa10cfe3efa8ddc6750cee3e928dcc76121e601c432d51b7a36e3e841fc8fbca36f198c33b8fa2a36b0dbc1ef8386a367036c6c851b18342078a8d7c37307b946b60188042a3570dbc0138388a3533c8438a8f2aa34f22044538848a34b124c26a51a38e0e1db28d0c449012d467e3b1822b0cb54636199918d026d467612b8339058d466e3e48042a33324844a1823d1279464e8c9874ca32f0ad48b45195885e449a8c9c68f08e9464687384d8a31f095c163518d84fa0d72859c503067a42ca8c5c3472261462613d822ea30f1fac04b88bd0fbd45862499160a1df43cc8774899916e22628c2c2b51de945ae105916aa30710bc351518183fe3b1a8bfc449145945f637487b0a2f7076481948ad915a1a1a8b1d16322d30efc1dd9168a2f3439c55f51779b760ad477e51758116022423a5173806245c60a7916f8ffe229c8b6c7cd008545ae0fe8ef8a2d30bbc064901d1065458e15a8ef8a2830fbc1ff83f507e61c4438b84d909a632347ef8c8b01b203dc21e91411b76458c7be516781ba44c28b2c3ef07fa0fd426c84d301ee10f46d99163810a)) (q (ReplayFast.packedGroup 6 0x1a742d551678b7e0e720f6c02b00a20dac06c80ef1b12123c042882b10c61f543fa87c320b207b40325111a2363c7c01283eb21be3d04888805d03f200ac7f38ec6a2cb14442595037882a40da8afc7b90f8e01127f3d1452072121c24782b31fcd455e36385a4a243065404d8569087a0e2a888c0ef1b12437c2478f41005646048ab50dfa1be3d0479d83ef01fa43bc79e807719fa00ac888912122af3b1c8a2c21f22621f540325131a07e0134305821f1056002482b512187de44440159120a2470efc1bd5121890e12446c480d3056640e4763511f8f8e409c1c75039843e40e456650ef882a43ba88dc07719f9445e82b91139036218a888c1f9041201740118e6ea21f00ac81e510d8806101c79e812119f9440e8678f1ea20319d43388f451e7e1d8445785bf21e70f6c32a458782fa161a86fcf410cc63d0a86ac22720ad433e2228378a19305ec01050c3891e032285ac3c5096d42ae2c685a10d45426624f88aea12b113c1be50758d7617a42ad85a4a0d300140c7505b8ec21eca82cc48f2063021406550298b620e42811c02b008540562268378a027119c534500b882216fc32c50098056018a803c411073d161e2c390058b76159a7f3c0d31b1127f624989fc959f104c01c8074959b182c564c21f03e92ab6384833b22652a1e11288d0950b04544538a818002018a53dc5bf074129c601c888894d300cc1c748c3a03e230c46849fd8a0a118c1c748c3843e3b1a460c415222d22fe06d9130917b10648cf48b78c324402458c415222122be20a90de915b106489048ab882a444a453c04f2155224636890ce911f1b2c22e41f180a207c20fbc05103ed067e368819e8b731b442dc437986d60de20fac05103e91b4e028903086fb0dac1be437b86d60dea235c6d308d51b8e36686e28eb31b3c3ac47558d9e1d523abc6cf0ead033602780cc818b013c06240cb809e032a064c04f01910e461b68390818f013c0634067809a019a132c24d04c90186026806080d301340344063809a018a1c7c36d071d223612b910c9113104486a4841882a43ca40ec84110391a1e45b868684eb22dc13a483b916e223a3e1c83b0f8520e641d8838903720ec40d480d907620323fac83b0fe91fa641d87e88fbb20ec3ee482b917e20aa005c8bf0015201645f8804910f22ac4484879918622b243bc8c311812186461888c837322240dc4837911220da42fc8a710f11ef645887bc90bb22c443b48539162214a3ddc8bd0f751ee645e87b890b722f44434687915e1a1a1e3c85f078d216642e83c69057216c1e3480f90c20f1a3ddc859078d09d641582748373203c0dc400b8f76002a3e1c7c300151efe3df800a8f7b1ef400547b98f72002a468c401009a408a440c6d5216921f619590c2909f1b6484c4835886e4322119c6d7046520c6157909490531b6483a48178daa4162409c6d514d1200636c905a83cf1b640f343a386e20e8a1cec37107391da636b87688597095c16542c984ae0b223b8c6d70ee11dae36b876a88770dcc21d46f18daa1bc2376c6d50dd91bae36a86ea870f0dbc1c3476f8dae1dba046c25b011909b612a826c8b9f1b642e747d18db2402a2e9c6d90ba5172e36c85ca8f8b1b6480445cd8db217321cfc371073d159e1ba8566870b0dbc1c2438b86de0e2a1c4c36f0711060612c81808eb71b6c803471b8db64012238c6db08e111e636d847888e71b6c23944778db611da1c9c36f07251c4e2fb90128d6f0dbc538443f86d611340218379077f21143e44393804e0f9c22a85a107150d3620883dc868b125c40042bd88ce0f1c1c7885b117e21420f9c5850b2a1a8a0d9c417092614f47f341798b5e1802095c83b0fa103063608746816f1c7425b409f8a52053a024c077016e06cc7a083f31e5a0ffc7a186751e8a0ff479e87611c0a0124082812d025204ac0388d890cba036c05b81b31e5a3d0433a8f450ce23cfc6198c3707fe3d0c2e082930dd2381404f871101823cec83483fd1e7a0ffc7a1876107760d0c12487b50a1e12dc44088a70f9a012a060cf2d07fa3cf41ff8f430ec214ec3da83432261027e0188e0507fa3cf41ff8f430ec20fcc8ab917d0a1e0d0c4fe40499c0a3d041f983ff1e8619d47a283fd1e7a1d841dd83b921e63cec07480490062027c32d865d07b616bc284850d0a1e118c25b8881114e21541c9409f9e820fcc1ff8f430cea3d141fe8f3d1c0a43cc79d80e9009208ac834803107e60ffc7a18f410cea3d141fe8f3d21e63cec7028ec703fe1d846188c35186609241a68345013e05e45678acd0eb62334461883103e644340608ac90df60af20f9c10314f905e602b821714f62a1c0c1819d03421d6c5408a8511a21adc3e28264813f0eec0a09191096d01261fe8f3d1c0a0fcc1ff8f431e8219d47a290f31e7603a43b08ec703fe19c479f8c31186a30dc61983b90e221c4c38d91570a1e00c4024865b0cba0f6c2d7850d08c60e4c42788bd0f8e1fe40258249029d012610c8229045645c41df83bd07760d0c124834d068a45f402482930f92027c45f881310fa07cc259817702f210fc163c2750d0e40a441441b387ea19dc79a40b7858e443c05b91bb07fa3f3c33a8fd2835707741494011836600440d540b780ee02da3f5c6c10e99055e21884a4816f0b1c88780b70fd60ff47188fc301d6) (q (ReplayFast.packedGroup 6 0xa6c24682c6a4df07b4917510d810a48c2737c1ed24de02fc73780f724da00e44f78197804a0fac02e836f074e3cfc0ec804b13c61f240f187e1032e0684040910d071549b60f6807e9cdf07b470283eb004a49bc936836f186630dc6c480851cde1adc1c3843d08aa114c04b87df203e407491d8f3d09260f742ae9127214a33f401c839f074211bc0468021160607042cc8180a14b00ac8524e6f9b1202140f6926f017e0e9c79f81d900961f243f0809724f239bc0f189e300ae28340fd8ec6a4f300941f5843d0716167c92452778056010c3e487c70fda407c852527588f60e3a937cf2d24da0fac1b781ed24de362407b849907ba01fc8d687cd21fe491c939c74f01a60054928c70b24a201d2937c1ed1c0a3cb4018802507d60214937927119fa02fc8d687c90f8e1f848138097087a0e1c1c583b50bea16642fc85911cde01240e8838f08fa2882938c401020e4022937c031217d49b60f68e0507e649a42098411081e33f47a18f3d021e14741128147244e019a935c02b245949a679681ed00fe105c933d2451e794996020825d039606a28acc44522b1498e0e08563030149866c4925f810a488a92ec0b108ed496e11f9056963f0de458f8482a4b31b042d25155a2aa0e8a92bc4030f754956226922320c60de2929c7e91109494619b9132a49f05bc369524d803602040d7825d0129492e21b90faa373145c8dc52498ce23d02923c1ed1c0a041409481470a3a3cf2922d1ad0062447e1fe8467223d490e1ee80d524831c2c899523f8926134a91ec1ed1c0a041409481470a2e3cf291dc1090922031a91cc60d20ad48de01a8037052540a61ff9028a46b483c1ee5233891e041c063912d028d48c6247810722fa031a917c7610aa948561b89214a45b043c28e922ba43a48a60a39227a1fe1f62912c7c7203e4872911c44d012d488601e8292a43b101490e50a5820e4294031521f810a025a90ec10f00c5486e19c9132a4330dd48ef52178c2240da88dc4db01aa440e19c888c9fcf075c81948c38f96010a0f6c1ed11863cea53dc41114f507b688d8fe703da47c473783f103a200ac02287c90f8e40fc422901f242e01740129102a42f3f9c0f6802b23e239bc0fc8ec72043087c0b990209187230c88d42b7856e0ae416351f38b7e1802461cfe703da00ac8f88e6f03a2230a8f8c3f10426008c02e48c3a3e201144618f2ca3e300ac8f983711fce00ac1f891c723e23d0c90ac611069947be35f91eea427101408a8066a423151c26c520f8c2a483630986a2a4170fb431c52098d9209c2903c1a9035a16741365205872208642d78658a4071c44258520190a621fa8ffc467071d4356306817321a947f61a286a30c2a0f728fdc2890465479620c86110b2647928fcc56906f547de1b783e907b946fe22291bea3d70fa48f551f58c22402a8f9c7d3008147c624984991e7a36248e0c405238147be15286eea3db006c0d651eb8b3e46aa8f4c2a504d9230e46187c6a3cf0e4446388d0a3cb161c8ef51e387d216242cd8381068a136c31483dca3c3128435151df87da18d48eec73d235f1cac1a291af0d45476e19b888ca383045403151bb90321f9a8b8c36f07120e1c1ee85890b3610c424e86a2a2a3113c04b510f8e621a8a3e1c3ed0e6e18d20f6c07703d907be0e8804683db03f479d8cfd03de3c7c22781ed1e5a0dc40158fe707e23b1c8e08f430c2210441ee91bf1e7e16fc32a8659067e08b414681c3074610d427d847283df07b4796802b01de3624042804f1fce46ec06c91511cde3b1c0e8802b043e05cc8af83b9078645c403241ed9d8e10040778d89010a013c07e8f3b01b23f9c8878f430c22476c78f844f03da1f0c1bc81ef1086407482c51db86da00ac7f38025239e1f54005816f02e639bc109859f035a06c48cb82a104d9443e200836d005603bc6c48085009e3f9c1f891c11e3e009488787d5001605bc0b98e6f0426167c0d681b10716476615086cb04d9475e013859f0715475680f91cea3a7097404d50978b1e425a8e1d1c306f547462ad85cca39f087c46851cd8f361d228e5c3c907aa18e28e4c42f08e546ee8dd8ec6a38f101c88751bba37607ec73751c38ad218e23e1c36b00621f0c4268378a3773b1c7f3807719fa00ac0778d89010a03f479d848f07e207e406c821f23763cb48a88f1f089e46fc79f8593238241047a151c181fa3cec203860d03d946fe0ec8045237b0efc1bc515180460fc42cf838b0d6e10f41d38f3f03b245428ddc04f06da23443ea87ed001607ac06551b9891212ca8b2c48922c946de2b8837aa33f061c1bd519787d2166c31e86c3071546463618748a21b10f404b5101a04e1f1a7f3cfe700ee33f42028f3d08023cb42038f43221a0fcc7a086750ce244047a28f3f02b605643b085bf08ea186432a50db8ec2436a886cfe707e630cc61b83ef01fa46448868f4302b601dc67e8401080a3cb479e8371092642ec26a83dd0d8618648938747085e464e3b08502a3233f9c03b8cfd080e10147a190ef1e79461604280e3018d3f9e7f3911a815f02ac0578020a303407c031517d8fe21f640315175887a0de28b9c45d09b501a60349171a032415a7f3c02b1fce0414888c0630fae437e3e590229fcf446c7638f410c16444486f81ed1fcd45be0b990569fcf00ac0ff8fe6a2d7) (ReplayFast.packedGroup 6 0x1c041ee415582aa01c409b432b86561d5a965c22103e94b261b783e707b94b1e1f780fd09a94b1637d90b0a5870cbc8c752c18d6212bc39152bf8dee1d5a95ec32306a14aee1908350a5731a2434a845ca56f0c4486052b58c2218ea959c6fd0ed94ac61f18428a20b122488252af892610541ee477186821dc2956c3d52196140c1a0876aa433184490c83dca237446c06852ab89263b1a954c3db0c714a9e07992a589321352951c3db09a94a8629d9192a53f0fd4299929da35a4a6e79f8420a5330acc94bc49901a9464e20a9192a30346043e35295878e413c25852938daa17fa906c63f0c721bfc90652918b224102947c7370a8e1364946c3db0c694a2e0138599071549ce0828840a1c3438404c52498c2a184c22a84530d45466e0b9800aa21b14b4210480d901a229279fc12b10dd381670283909e7b1cdc2694f3b8f921f1c4029027031e175c1c84f2d82e6063a78fc85310d13b1e20b85049c0b17648194d89a03e207a67ec53b09b107b61b8910c824b127c09b408783da3814043812507de03a479d470983fe100481c433b908a0de211ec6110cb5049667e8f2d08260dc404381ed1c0a03a479d80db1b12049424c83dd010e0364007833b0e9d049676381ed1c0a021c06d8d8919fa3cb40748f3b093203641b8841307ba017438481291e7a04140fc8607024a3c7c79f8003089a14741bc884b1092213440c90ff0256415c0a6823d00953cb679680311e7f049421f8f1e99fb33f479f8845024a405478f4f3f8056466a092d27303da021c06c807f082600e4012836f1c0a036c0748d891e7612641ee87090252049492483a71e7d49261c3839f08a611ca79fc1ed1c0a49cc04380db1b12036403f80e91e7612641b7841307ba1c240948f3d0a3a01c408280bf1e7e076402587cd21fe053492481e30482283a924c08701b247c492452739e5a07b404380d900fe0dbc70280db01d2362479d924509323cf420b812924e60f7291ec6c924794a261bd884b109a202c095928789ce063a19dc33b01a94a1603a9283843207d253fc10914fd4a061d390e8a4ff0ed435b527da04a063a93dd045031d45662229159234e0de293cc12b0089491e9239034a4df0004020526d83a22832934c49d093616d2933c82d117549862af81bf03010df62ba837ca4a300cc200806290b3214c42c52478f9215d4422837aa4831f7490e523d834e09aa91dc60b105548ae308916d8ec21952275c4eb08c60e7a886c411225140f630581ff20ad3d0e10f860b20ad3d0606a910301a139be0029056986f101c81e4c35889e433c8d391b898670a643714c31844e2342543c28d045d27f604292548677049c92040878676021c78f844f10e7433c438c849109a1f940958827904e025a235c03108d51b7e26c84d50d861bfc351433ba4da1b7c6c4833b1e7603dc24c83ef08260dc41ee870924da021c78f92470ff61ff43f087cb2446209e00080428e1300e4209925101a51b7e042808724aa3c7a19dcf2d1e760fbc93692451e7a105c249833b0dbe03dc09480d30e9e005400e807507ba08ac30c91328dbf3cb40438f1f0062010c3e487e124c10ffe042923a867700c402187c7204e3d0c1ff838f08c61f243f08f3b24da105c24986df1b1203dc09489fd01a6143429d870906761daa36fc08724be3c7a2d9c02b08d7010c163c3bf219d073643b8720832f217c42a410b806640a442b87dd150d021e08580870072104c737802507d6065c35b8387073e1b1c217845a832f042c0438039082607b47028e6f1e7600941f5836f074e3cfc05f84490a52065c0ec810300961f243e687e121fe217c04b923d013e1214241808100ea0d0c1a786dd08c600840df8f450746158c2e686510c9a1ed481b854c810f042c0f68e051cde3cec01283eb06de30cc61b8cfd00560b1c79e840f104e362424f83dd010e1adc1c386c7039a449c217839d0a52192c28681050086088e3ff8146839b39bc0858cfd010e1adc1f58025070e1b1c0f68e051e7600ac1638f3d081e0dbc4138d89093e0f746198c371e8607347a08591241e3b1c21780bf044e0e744008a38839b33f47378f3b0c3a042c04381ed1c0a00ac1638f3d104e362424f86b707d600941c3840f06de0f742ae810d8b4e186a043c1ed1c0a3cec01582c71e7a103c4138d89093e0e346188c35074e010c79f87c90f9e1f3422485290fc243fc42f8097013a051c04f8483090a00140438083052a0414086846308d61b7c286850510e221cc9378823105a3d0c13281cd044616cc0dc482783da3814042852924650b1e08785172455042e93482c7021516de25184a10b69119604b87e522d90b1e02f8f2d006207b47028e6f1e7630c461a80430f921f1c3e687e1204e43fc42f82c71e860ffc922838f072216dc2248529013e12142348097028e0c8414d8085104e0462163cf2d0062010c3e690ff1cde3cec1f5836f058e48f423292668b6b16242cd86a288cb1f1c8138f2d093e40dc3088f41009219d41c78f4508c61d8428642c780861f243f08e6f1e76362404291a0821739bc796926919fa07b47028f3b006210048868d89186230d402187c90f8e1f343f090fd203e409c87f885f00ca4874804838f07223cf4082810b021a118c0db849f0a0a1434287814f24de3d0c2da844908ca121404e84b30d5a)))) (q (q (ReplayFast.packedGroup 6 0xfe41fb8f8ca5530f349545377876e10241d95375821e46029b9c419007217141d04e0590ce21944348845204e1f2c702837aa6e3058c8f84a4389460b04521536f880229a29b6c59d0b160d128d5c3df23554dae30883ed255e468c1ee52058b260fc4407c21320811fc6019901f204e48140324267835a00440be82670d450f1e027860b040a0ad41e3880f0fe22064065800525b9490680980332482215a05bc0eb0a2e122405b52db87be0e941c244eb8912216c80f8517243a043c01484ea94d3409c80f803314d2018c23192daa6d300c41c8533f869e4cfa9b3c12b00954d961bc9363a34e12c29b0c42f26bf02c4239535d8b2618da9adc3df074a0e1a9acc71514c14d5e1f1853f08514d56361845aa6a7074402553518e7218da79ec4930a763cf29a7c3a72355496e1de925a8eab1bdc3aa5221807648829a6c3eb070d4cee1a4933aa54b03dc952534b8252035a9a4c15d017d4d1e0fe8edea68b02fc532534382ce02fa9a0c493081e140a99fc535029d375619a8dd4a67b21ac210533b869e382a94dd29b13d90d361b8834ca557098c4f4529b947e024c528516788423cfc02551158072104c1cf4ebf8822459a6eac2a906c12bce05490fa91970a244654ac1873e109420785529573218445a4a43a22a0352211c423148605a405f4a8380560fec94d80428847108c3a0873d0e661b1436186c11506395403b807d258e353c7ee8493093200ac1fd8ff91baa04548884a839ec20d1c5418fdd1ec2039c09d83ef06c62ae475f801100ae135455e84930a423fe255cc26303a22bca541cf6101ce04ec1f780791a9e0d8c1a38a8301ee49dc6ea4a838276135424984991ff204c46ea8109150529261f3838a9487290c07e8a430e821cf43998f610d86292403b8d4f0056010c3e588691571292639e87330d861b1421186c113c627a44f889f703123afc1c9844d1f2d290e3a0873d0e663d8472a8a4301ce0d8c5604a438e7a1ccc3a086c50d861ae426792ab14863afa522c5330841290e7b08263148629242408a44a557108c36286c125554ce600d81aea557015c0084b758a421082211c7410e7a1ccc36186c108462dd292fc40114d12dd67b093391f2e4cec3e487cb0fc221a455c8b7501ee497c6ea4b75889a27c2560c34713d92ae61f780d901c2039c6ea8e55093201dc03e84d51a9e3f742878a8587f61082211c7410e7a1ccc36186c10d72108c99c8f9688473d8499d87c7203e108c0738e5502d24b1c03b807d092612646a78fdd1ff237541fd85d1822a4022211d33b0f9a43fc3e3901f055a3d8455c8a851caa2b047ee80790846109c6a7802b068e48740a28ff9020a124c2e885049583107472a83ef00fe0d1c560814f028a133c2908105016a3fe405492aa950b05a49638077092612646a78ff9150a3752560c347029e143c29084d509263fe255cd33b0f921f3487f8845267a0de455c84cf02d22b0c2e8847d15812ae67ee8f611572353c03b8e5506c60d1c2998b749573017c992807f02ba059c1208ab8a67b3d8403e80791caa0d8c6a78347028a2ae408380f71ba94cee0e5804aa6730f9c99bc02507154cd61f38384a6671324361874489f313e41a0876ea6634cc46698cdd0ada337a998d3310ae215d46a353319a2a15bc689532f87de040402e532d88e629925c2d0ab1677009c1c54a9f96762e1454f82cf15452e1659d82d305b22cf2589cb85162a176c589518180564604022532b87ee146421053218b7e1964116803908e60e8a59dcaa116760b8c5a24b5384ae09549904b43a6562d4c5a182cf16954cae9958b4505b62cf2995c2d505ca2cea053c3d70147029c0518020a6530dec85c8420a64f0fec032532587f600ac85f8064a64703fc39d84d6a64303fc1ac873b062d2a1680e901f080a2a1298fc7f110d54c760e9826303294c6e40387eea633160c1a25317815a008298ac3db07a616ec32c53138b8a0e8a988c6710cfa3de2987c6d90dae197a986c7330d8e135a985c02b00c1297e52d8a5d08fe297a5b9c2ed05b22dca518ca350c4228c2619c6ad18652e162f285dd17094c2636c86d70ca94c1e0158044a60b00ec1d0530387ae0a1401f90d8a60317bc37852ffa4264bc680d88a697074bc42f085e517054bc658a85df16214b662068428915b22b496c52db820a141296bc4451d512a0654080c6915b22b41f28e9e915b22b497892d71d5122b696d88ad1bc94b6e29992daa5ef19dc75b52dba5ee4b6c1dd844f01d24b7a456c3fb19ba0fe475c83f71d620f3445692fd8cfe3aea97dc44509614be624483f7105548ee028923aa5ef4bc496a8ea8a5eb219c979c845219d4b5e29292d6a5e30fb475b83e125df19dc74f52ed8a1e135a26ec0330721135e26b83cd09b94bae19e822ea5d31494210527781b649da973c0f30e9d4b9682c809b05b612e28c2c48f230945962249164a5c7469c25c48399072221230fc6210c3e4a52970c44525bf0de48d384b2a5bb182c0fb52d7a5ae4b6e1f78ea8a5af4b5c96cc3eb1d094b5e867884707ca21a42108e9e871f00c41c752d58a4a111421090b906f1429606d8085012e1f7c80f901d21494b4e0068015093203dc06a874f00ba136419c82fd1119204e2fd88128c6f18dc1e7863ea5a307142e652cf893e034a0dfc02121b206fc14952cd8dfe) (q (ReplayFast.packedGroup 6 0x4b4e1f792d2a51f0fb4947470980661c2209ac299026920fe247938487831e1c41f400980120f02809c40120254c0e141930282ab0cf40aa4acd83fe2b329e9c29927d5137620084dca6af0c9c9e9532388164d5a989c41126254c0635e9300a58b151c9915099864e4b1282cc11f2131224607190588bb3176444853b787de4eda9e3c303278d4fa618293e8a8471e9c440534d804a4d3299bc3eb266d4ade36292b68b0f185c2c348358db620d2418c6bb106150861ea863aa83f18340fb541d8e8618da9e1c3ed2785506e1368010a8330dc41ee541789320d32a0ac49901e61362a09c533150950463de87d6a81f1b242d1508da11a1952a06c3fb25a9502e3f187fca19b0094866424d84a6093404a54038a8610a29fec3f526d14fd624c80f909b530d60748c34a63f00043fd87e1012d3cae2c981ac85630ac43774ed387f64ba2707cb75263e0ffa684c807102906ce70781b31a11383e76980771c1d06ce0d993f71e5512fe25f83dca67b0fdc289842096eb0fdc5ba53358056487292dc489096d48961ee90bd86e642f290fc2130c7145c60159129a44a010a7a2c1d924f2414a4fec0db13f93b4e76981b3202a3caa769c84d02563b4c7a2807920463422769c53303663cac7699073884240eea03886687ff036c1ff4a4181262902769c1b31e563b4c21f9015089a000c000884b1092213440c87e510be04ac04c848500960a5c2f28135030a496a7b1c2130c793d861dd84209ebb14b422780e90a61312606d921e836706cc7b08c4918613d5e81d8f2c9e9f1af43754f39a7961f1a73dc003031d31260d98f610ce23d745228e7b00f2342401581d103663d8410493fd1da5311e1b78453097a44a2618c677010d29161d58599235513ae1b6848907fa1eea0d9cc4709d63ce4624808707ea00c43e3901f204e0e3c2318a451c1e45c47b193351e9e41cc7ab81b31a1230c4769533589d63ce4624808707ea4b6e3e5886925d145c62758f391892021c1fa87cb10d245c49748f4ea2e318442758f3900621f1c81383e906de4abc8398f56948b0fd43e58869148931262758f39006201e4684840118921f1c80f93f4989300943f491351eb9311e27591ad1e71200e01890728fd30fa41d58591071118fe25983f7209e4cf2275c4eb010e0fa431f93370b2219f47ae463fa66a3d3c27580870a4a10f431f85318a6204ac3f488268c7f4cd47a780d901d2383ca0180771a1113ae99a83e9074a47ac73d84eb188e3b4c624817307d218fc95a85690b223d8c7ae81d71e5a200c82a86d2989310241b792cd0e92464436092da988f07ec76944eb874a47ac73d83e9266a10240e881f91e9e312462380250d6e01e403e85690c563b4c6848e0f1e5a45c44018f57080a13aa99ac3e9266a3124623940d08aa483ca058409074a10a425e91f6a817021ca058413082234247b1937b1da5502e99a940d1892311c22a920f07d20dbc1ee84970b6a130431a533587d24cdc99a8f5d281a0fa46248c470b3616249078345281e502c043540f881247daa06c453281a3d14012935aa81b114c99a940d1eb94cd61d385912669475e1f491d6a81b12541f4940b8cca48547b154099086213480f812b00ca08fc0225407908a4052952c3ef25495016812818ca4f749ec1bd54039c1e500c03e8f44a8073b4c33b8f6123e239eca00c1d127ff07ec01593fda04201129fdc3fb22194fe62028062a0431f1c80f87c9207e40828ead1d50f8d49e693c884ca7ef00ac21f53f5a6fe3b4a9f9c02b23ff42fc61b51db885e11c232ec2fd23b5195e32e83d50cad04d69f58135186543261b8803d219141ce1fe91fe8edf1dbc83983350631194e327865307b94fc635786f90c421c822f1c6a90bc60a743714139816204e29f7c6bd10254fb640587be907f1a9c2f286e286a30a6c35382d50df20d4441f8720a7d71ab413253e9853e4f9e362826aa7cb1ea4155902ea7c732e465d82b519394f8635c86eaa7bf1bdc3ac53dd866e0b2a9edc3370cb51bce8f786f3035d018606f8060907b20f495d53d9a0aa40749ebc1f503e20f1400280caa7ab1cec26c53d38df61d629e8c3a914f54f3e35f82a50de14f3615286bf04d54f2e20087f0a79305cc0c653c78d96420a9e2c18d204a01029e1c7430c754f061b8837315e54efe3cd902e94db0aac3d18a6ca773215c3ee93b8960b1af458253bd891e0ad49c28b5125954eee1838362a773473c76f5347a68e3c9a9dbc10120114ed607b805ca76705cc36953a790ca407c9d353b18e821a8a9d5c49308164eaa9d7c66d1f294eb601c8020a75714e428453a780564eaa45fc0e1020e0d1c45f45d1880a1742804c023274d22fe45f8145244e40229d5d37f1dbd197e1ec865ea7530d1c075809ea74f083c02e53a5817e28ba9d1c0e9028d0f0e1a483c2a597183496553a1855a02ec9cfc28d03bd4e761518268a73707ec76f5399830200829cbc44909054e5603b8d14a7271afc8605391802e2c0c1d0538f8ab6172a023c047229a02529c6c8c310d14e2e0189389a066440481443c38e320bba1e0c3c1000e0f0c9c282b50fe64e1e40c81f6a70b0ad407280ca80c3041c0a587fb0ff21fb480f806700c20eec00080c68237022408d80d0a7070a841345381807229ea9bfc21f00c94df62ce858b0d454dee1139324a6f3) (ReplayFast.packedGroup 6 0x22329c5c1d92715537633186711fad536e1a7814ea9b3148c1a7814ca9af1b042d554d5853e0a4aa69c67f0cfa3ffaa68cd092909012603b8048a99f038c04b54cd90864052455c53d092622aa373c5970dcd532e15a92caa98f105c09080748ca319442ff544b805210fa995c5132233433c8d3848f089e038c259504d8ae207eca2546e7852606ac37385fea0770cc41af44e7a0764caa117c331045d012602484e69147037413191188da7228c31344e789ce1b4c71a904d1c620ddca638e2f0a9a111428880bf08b2299aa63ce35276e021c10593b7010e113480a884b1092213440c87e5025637cc21f88270006000496e82d901312c7e1a48e388da7139c58f86d2a96b1c746d54b1fa9860ddca5a844d1d3a491428e8b1f087e3a342318029082652743318ea2a96b02fca6346d39f9e49147d0803908261b4a064c0dd0192521e89694868da749147d0851d06ee30d42268fc7250a021c9db8ea11df207440fd817300961f243e6903f10be1b4c2418fdb08c65272942c34701ce519c897c7fb0ffa1f843e58826816f145c05b80eb21ed2fb6084912f07fd139ea658bed06ee4054226884b1092213440c87e502564a146ef857504120744273927aa50b02fc20b94cd1aba04a424f9285010e082ca5a8e2f08b203b4516805713e152d6a3182b31be652d402154cd810a025c07080e3010e4edc717528581ea37cc06980d10c1607fc1598015250941366ef904d0aea212ca3c8df2a9972fb44fe94c3082e02fca638d710252405421f884b000600a440c80751cbe086481e54c786ee532c22c94c7041e21c4779844d03fe28b2a65d3b7298d53260738096a98f529404354c58bd60e8aa61d04d0aea082487ac1d1109a49ec09584e697db43d45f68ea0a983113462450f59c6a105ca608db7025202fc4388fc7276e03dca318087155a0d1c07390f506c627b2a60c9fd1c6952fe0fd8ef890e3433c22780e910e145468679063a0c64542a5ec0e913e152ee2338998a9734edc04394b7868e519aa5ac00325b920e641c82f0a94f1d84a5354b1806210faa53d0f32325528e38582c8a93b0e7ca49c3a30b7e0eda97ac5c90745032615a80c8809319dc0244e0590d21f2c8d64049a96201246f38bed83a211341bc936710990126a588beb17da012471f84231c5200e420992f50cda4cf47298e4728f619f433f8e4d1caa16fc3b083a30caa11bc23691270356165ca53442387ea4b52024c02329622fac5f683ef009200e4209903b0cda394c33f867d1caa39342df83a3089a108c702932b1c8d381601c84130b7e0e8c217849328f61d8423781ed0cae06ac2cb86e50d96524a211c46307de2c7c5f58bed0a1e1464723849308da134c39981ec80934edc70581831c5201240188e050cda108433e8e530cfe143c72685871bf652740fe84230f9246b2211c3ef17d62fb43f6903f108a0de421e92a51aca0ad40f881f5000a0f1406580d9084538160c1886710ca21a47028845204e1f2c1bc837b0d6a19b4a5154b381220632a58c533202a113421f94a50cfa19fc424884d00021f9442f812b0132121402581d1026952be0b994ad84c60632a55c17d0acd52a6082814ca4af014492b54a78dca17fa559c2b501ba2acaa52c0e724ab10fc0009254a9470fd40189369008a073ca4d442389ae1354211834499fb124c67e54a180e2195aa4fc5bf074522e632883a29137226c45c487990f2225c2ec549d847e086c02287c90f8e2114813837906f64da435a949b8af6067c44a888aa933212c80a5497a8f2212aa48c1732921525623b8a64950f0a245435493835e007c1ee864d0bfd52462ba927aa91f0ccc183835ca91b1d8429d87b4a917095412c81aea9130a1c09950738a6641ca577c24304722bbaa43c10928f95216305820322dd0f1e24780e5078d520e336867d1ff952060588132a8ff006c0d4547d81ba4472a3dc12d04562b3aa27c413289d51e6104860b28e9454606f808522a151de41a8020a8eb20644058f2d047e45baa38c48f28e151ce3058f2d101b20343134dab829e36ac25d528787fe1fcc3f7880b0f964a1aa38c0df096551be00a80f700d61d3a9dac3ef276951b61a78523029506ae0ed81aaa8d70fbca34c0f70932136aa33c0e7029d07262e081c8a30f0ffc06d8085230d5196074844f2371518e07b94618932034aa2fc6df07b95176199835ca82f0fbca0b545b8696052a8f6c00f23d9516612a82590361515ea2080d50116483aa2ace9b1f9248e477954538252069400a80d6a8a30f341ed863aa89f1b6436d803907455136289852b1c95512e0b9927aa8931b641d1523982e648e28fec3ed23f9511e1f6863507b6134aa10c3c9284138161fa80311c09495e244860d24ad40a60189028a88b123c2448db28193124408480c8a887095412b831aa883096c12b80d4a87f08fc0f8543d8d8e11728f0c4a323c150ee1fb92d4a8731b84242543787da1d0c26d54358d8a09b2a19c3b7074150c6009801f035150be1e483d50c7950b6364826aa8571a2c34b85a8a8531b6c0588292a84f1ce495952938db24a4aa12c3ed0e8603fc85d53eb8d8216a29dec37b217342e499e523181be48c2919c0df246540e60ff9038a26307fc898502183f640823b7d08b0edd4e160fe93bc86a31e2c1a85241880249029bac40526e9))) (q (ReplayFast.packedGroup 6 0xd7405a8bd917a6081c54f4bc1850209dc12b8255062a0c6c39c8364816b023c46a8bc1050209dc12b8255016a07445fa8f5d180a510c1ae8bf703fa2a7a05ac08f11aa2f041428277016a0a0c0ef8bc51eba30144f1957901b62efa5e2c255141a2844025818b22452f061428277016a0a0c0ef8bdb17f207446168c5313c655e406d8bc4942709dc14188d503be023c20e8285009231745fc820924d92356047841d050609dc12c825500462f0446a90d900fe01acac581b1035207942c98a12ab170a0413b835d04ae096c1098057009230540678bdb18522f145efc347156523565e0808f083a235410983d7050209dc1ae805700fe51040248bdb178a30a406e834711fd2356047802304b21074141827704aa06c40d481e500fe164c46a4bc18046095412c820f035206c4141827703ca164c46bc08f11ad284e20e88d491af107403f88d5809219dc62e408f850609dc12c8255004a2f7c047820f036206a42cc81e4824b03d409248c3a0325212047cbdf11860854ac982770506077c1428277016a1074ac4958b03a20a0c142803f0052095c12a825b11aa284c02088d71422015c03587c913c6033c4ff80c3011e466c5e055938cee302a616c0e913c5230e616828304ee230cac6c1df2b195646042915eab1b0a1413b926d816a49b2616c1f91186562420e828304ee0a140ef807f016a01b40e8823b141d230e5ef90cd01ea0364012932f2b122f4c6028bbf0a5a123c8ad8029118621fa5efcc2d17be19dc6204bdf97be30b4140827706ba562420e807f00d619dcac6413f94a604fc4f6558d868e1a6c348825704aa308c0fe958d00ae2d0c5a2874d056a55e45e6558d84ae096c0678ab3179944e60e88c0a97fb07445fe4c2da8ea2f7c140827706ba30b4812cc13068e2fd41039024985b2f7c140827706ba107489c807f28ea2fdc0e8958900520fac01c8c2d07ea0114336867d0f96311461f88690c2210642c8910d23ee4cdc31a84c1187144e61a381fd2b1a44e2ac7c67d180d44e61a394750d220a0c13b86a1050a095c12a81df17d607646038591266e02f4299913914a6295c264845aab1b07f4a3a9025850609dc0ef902497d7095c12a8beaa04b095c12a81d117d72b7402b905e97cf19f45d54bdf97b22f9cac78bd3040e56345f58bdf17ae562401481d1008a4094796558fa8ea2facac6c60b17ad2f9e5f38bd328ea19dc5f5558b807201faa3ac0250426561a5f3cbd9040e19dc5f58bdf2b1200a40e880450f9e51d45eb4bdfab1200a41f585690d6e0744022867f0cda19f43e58bf317de2fa44348611074e18d45ef873707ea4ba45f3558986de009486c419382e6064aa09c86528250496140828504ae096c06781252881561e12c82550b3e06c2ac2c4211e3e200a839c3f920e5560e1f69214aaf303dcabc5581a03e2194542557fa71a4432abec0f92af155ee10a90d0a4630214918557989325102a21c1010e860854a21557793d2015c51254e780ae27aa9ccc3ed241a1cf431b45c38072104c1b894e7074220d42e19398aaeb163c8fe55738de22992a3bc03908260dc4a73939128ed088e111804aaaa703acaa95571856a3b5aaafc3a72abd55be36486a2aabf1664aaf556d88b228b2ab5c0bf13c9501ea0387faa71f04141678144a65315a499453198b1e4c620f3c1e7271e2c0c0d6556987a6136aab3c56924fd53eea7d8378aacb1c443d755638fca1f348d65561825201d2aafc02707ce0e22763c49f02523b1aa23c737288d55761f6953caab71cdc31b5559906a1d3aa0fc201283d555e24f812901a1507e15a941eaaab0db4244885990b2200aaa9c71d097555463628270aa9f2d44818554d8aba186c34585a4aa970f9c26c5549927e06244a5554781ce098c04a541f82e6507aaa2c2f501a9064e1318192aa8720143fd554184063cb2062c205018954161019504a7d70dd41e583d90c764fac31c52258e561cf43169224a11f1a3c847516581b24592a9fc4c50c7954f63a194e4aa771ceca7253b18e5e4ec2a9cc62909a5052e087814aaa6f175c26e414b869614d40a54b2396461a7422e553588024442a99c37b0ad218da90dd21b0e9d54c61fa8420aa5f022c22e552d889a2962a95c001012950660e4884ca6ef4ddca0c83b2a9e3102c29c94f0aa530eec1de81f7819600140fb51058e324412a93cb9d173e1a8aa92c3db09b505e62b48178aa4708648b751a58a724692a90c5692245547e39286a2aa3b1d0c1f6863caa370cd432d5519867204daa8bc47b24bd545619c80d08fe3100420a87f0aa27095412c81a8aa230414928550f81161a8aa86c53f26dd542e0eb8f2ca9ab4a4ca6a5509a05e1bbc35e84daaa0f119c72554d5835e0954a6a41c98256408a01bc0370391031615a92dd000a0312a82c575290a540e6848f2caa0312941ee54ff8b7e3afc9828655211a11cc34c876ca9fb10143dd54fb90921f9404e5221a44211bc1d154f98a564462888c02b222153de36b8656a9eb122425854f384aa095c18a51f3875247caa78c49326dd53be1ca8a64a9db1b5436b87b4a9d71f5c4299012867710f419d54e987c2150c96c54e780720e7aa72c49901f21362a71c3e1280548fe1f08539247d4386002816f21c1496e28b925aa7b30ad49ec5453893e514aa70d3f50e76154aa6fc32f05f2) (q (ReplayFast.packedGroup 6 0x434c159921703f2399475c937f20324b2a82dc0e91d3e14b4298c4490a6136263368eb894d336245348ea89b13362403e8de500f2337420588ad1812301c249853924ee35cca9e80f71cea136407392252ad5362603e8de500f233745348ea90a72362493b8d729b1322b4a9e8d8894d301f46f280e900f23374015807d1bca102c03088711d0a416c1d2842724ee010c7498d730f8e127c534505b80f2337403e8de510e23a14015840b1812301c35b932324d23aec8fb8bd30c221fe475c901f186d409692492c89e7b003401e91d10711381608f92e69b1339d40fe8e6498d7150482d4c539086433a52ed34d1173450c60543bd842a1ce495a4061877a33741fd8e9f00c201f46f24061915a0ef466e83fb1d3e101c75c88b914ba3aa42028eb116a63aec2008e9306e214bc1a78e65043e19d475b8611206e01846b94b538a7e4b6252ec8b9077a33742028eb107f63a7c1f988ad0a7210a245cc3bd19ba100474983fb1d3e0e949fb8e84877b01e474f92f7077a314c74943bd877a3ac41fb8c4489ff43fc04f43bd988a00e41b880771bca0fcc1de83bb077222b46048c0707f23ae43089215173a40dc24e849b1d5235cc29680df09fe13bc9898e650d4622e473a81fd056a0d1c5a987fb013d22e610a873f256913fe01c84ff159e297427d88b894bb141c32a8395017e297227fc07109fe196a629c3f5188b01e474f4c3f87f24ba2616c0f52011309e1f68f3c8ac707042b185ce984742d43134c1f85561aec3d686ee90f31b442ab8878983b0f8c31d4b898d421a4422b4b77983a307c5bb878317113086a5183390e9d307e3c0879916fd30763ca87930ef62dea60cc6130acd304e3e181b2981b124c8c990a31081302e1b783e7255d13de27b84f107b930162cf802703592ff61f6873725692fae87a837a97a714bca6d4bc1886e02b4046481b80564fe23fac6bd0ddd07de3fa881b03ed2d4e02887ed207e54a44154b1180de313a586c335065e1c3a46bc3db020a22ba3edc03908260e82063c7ed018d05e60bc8bd30fb601bc60a825917f2500403b8b9a8ca303ec8f84601893e095c12d8bc082f32f4c3ed817904b319442c9825904aa1802328c28304ee07945f54601842647c402981b082f305e413b828303be01bc20e867f0cda18041db8b0d03a219440e88077184e4ffc5d8465180de1a4413b8611082247d42df865511ae1bbc328856906f62134095930700ee2ed2586cc0f11ae3032300c67d0cda19fc3508285161a18046078c0d0c223afc20885bf22da11ca300c66d03a218042b4837b109a04ac0228003005249ec53d81fb184d180612b8afb04aa2bd4037869104ee1a8430286010dde16fc5888c4516a6115c648844516152c4616782db16021ea458b4b0d8d3e1a442d48b11180d05e613b828303be107434f86910d420a141d790fb02f216a43788b83180e31ac0e883f51c0a2c3458a847f08412e7630892ae82f309dc14181df00de2e748d687c90f8e2114813837b02f24ff25cec2770506077c1408bfd00ee30641168b9d043e2bb2588c1d104aa2c4457a818b04c62b7c10a8c3e91af184420888d697eb074c8264beb84b20954011821303512f9e0708a8e88a31144a4d4bdf84b2096c1b893ac97b318441f692ae97af4bcc3ea4bd38fb6317420e825904aa01245d683fb00562f5c03287d50fae21143e5837b260e15a40e581d12282302a3edcbd30fb64c945ebc21f18452efe12b825b177d1f6e5e9802500be0a0c1429589007e2f0c3ed867d18411f6e141828500be562401f8bc304ee2f5c0c181df050208b401583fb04ae09540fd821f03a24dfc8108ad715d62ba43ed904b042a208461f82cf04952f5e02f8283050a51d4ac4803f1786563a5e9c02517a62eb414182852b1200fc5f38bc387d22f0a5e9c07700dd2f1622d9336978716441d383889783047c06b4bbf81e2033a46bc28305021a8414288d695e30fa42c88634953f36241254a1380564dfa46bc5bf22da4c8246ac3bb25bd02d601382112b0d023e31885aa80df107404788d500fe01bc02b805500d602d40fc82770506077c14081d111ae08541ae8a9f14262f0c5dd834717d52a7e140827706ba40945eb4a13883a023c46a807f00de015c02a806b016a07440fc82770506077c140825904b60d745098a9f11ee00840368a8b04822a4254fc0db17b1284e12b8255056a2fac54782e315e102d6140827704ae2f4c5fc8bbf009208541ae8bf717be2fd2035c25704b6033ca20806b07ae4362037c41d00fe09dc14188d503be023c12c825b14260fc405a90d1153e0084036806f00d62f145fa8c0503fa2fdc99780f517813016609823f050209dc3368249181a301459b4c13850209dc56b866d0482303456e8c05a56a0c2c1ae4bc5811e284c12c825b21a22a7c01080290072074402287c90f8e1f2c422902710d230140fd8bc4980b30545eb8c1907ea0e3c1bd8b750842118c2b48c1f0a1e4aa42824bc584ee0a0c46a958c953f09dc14188d503be023c54f8bc5180a2fd40fe8bf6980b081c0fd8c12978b2a7c34886a1265e03d422f8bc103a207ec4968c15089e30725e0cbd317822fe254fc92103a22f4c5fc8a9f265e03d45e0cc0522a22efa54fcbd3050209dc1ae8bf7068e250a05ac41d00fe284c46a828104ee095c12a80531782) (ReplayFast.packedGroup 6 0x49142b085391e624a947058d8f24ee340273bc44d0242021c85a8d0180f23412534c4490cca494ca6746658a4a456a090c1211c1639dc5348d0507f64fec7a58d011eb2199433c8f5f03664444082810f10821582680c1211c1639dc5348d0527f63d2c6808f2707d63d4c6218c41074e1adc9a685850b2a114c1a281ed1ebe4dec7674a699ea6340479380390cda3d7c4448a689cef34047938f5310d21f2c02581d103b239dc9408f589eab1d7432a4d8b81b214c2090c1211e9601dc6828a838a4a2a0a534c67d1eb104865348d011e4e3d4c6c58561081e124c29e8f551a0a0484a6392c90a12193c3368f5e9eab362c2b083fb204644443e38105203e43bc8e38f5e94d334047938f531b16158429e8493081e0f9c6218c41001a00e49648d0507f644440828505072e11b41c480fd14d1362e1fb80771a0a00ac6c591429ea73cd41fa8f531e963d5470580771a0a00c487a91438f8e010a87ac031203e409c61b806310063d7c08290ef0ac13d5679a83f50a66108443487cb235a3cd27a9cf351ea30fd4292929c9e8f2ab42834d01883a3402798c493258d3c8e81395169d97138c2b04e7380661d8420a865b0caa08642d791e69c0f1d848c9841521e5340604380491a0a00ac85f83fb1a01362e80f8d01a6fe3b3a61ec3fb21e930ee2889396982714fc2b0c561010e3b2c68080771c0e362c798803107ea304cabf8f469827362c7988ecb1a0249f47a98561010e30f461d92cb1ea2304c79191431ce647947aa4c13a5963d4493e8f530ac2021c61e8c3b0b224cdc924867f18254b2e2b0867d010d362e2b080871b1619f47a84d8ba5960dc47658d01082649f47a983f125ae0f748e98f2309324bbc6c552f78b0655d2977cecb1a0201dc4fe8e06a5af49f47a98561010e18447aac66d1ea94b2e93e8f5323a63c8c2b080871d96340403b8e071eba3d1a8e9c025178541fe0be85c518313b2e2b0808707f600ac765937f0fae1f2c3ea87e120fe3c8c02f807f24fa3d4ca008e730426167c8eb91f1087a036407780451b16072c04291d3002141fe7658561010e017c03f802b07f649f47a9940126fe39cc3ea91f1108a03f483f8378a4fb1584618526d83a24c1a8cfc7cb108e467c9835185a4fa4c1a8a1c561010e0fd48a0d0350f921f1c3e58845204e21a41bc838f08f6108280dc889001a2f0a298c5250a613aa634e85a48ac30f942b08f5100f234040ec8ea91e464c1c3e487c7108a407c82991b706f6471c7a98e730ad2203c7aa4ea980f2340401585611ea23aa4765901b204239cc8f59140a037158489a8f509d5315847a881d900f234041d28f3100961f1c80f901a8ac33aa47aa91851ce6291479185611e8e01e48a18d009d5346147398a451e463aa48c28e73148a3c8c2b08f4707524e042d98d00a423423411652038b7e48548eac655211a468a8c2c1d100f23404015804120423b2a8b2c2c72069450e5eb91c6a28319c47a95103869e06ca83fc4451e8d406e8e78eca8d1b1a74346845a8ac3158403e8e069d630eac96c4ea9a9623cc274fc3a925b115862b08d8b00f249dc68045618ac23cc40188ecb00f23404749d1d50085308601287e88ac303dc1f08371093210241ee807d187a30ec7498c2101aa00542b04c21893230ec61e807d1d260f841b8840907ba1c2c899828918423a7c2b0c08b106a0e8c2b084270dbd3a4e24c8ea91d260352754c4091d0a00540458473073d3a4e2048e851d520f847494e9f802a00e474f4ea99d0a44541cf80151d3f54643a74e938932472441a84db22061d3a742c03b01120e7c058874e9ceb0e74732d305239113d627a91c89bcb37947c7867b1f2d379633a86711f25362619f876a9ae71b0483f85aa99bb11dc52f4b8d8f2a2e325bec77b0f061ddc5be4b8d8f1e2e32622c2850d4211ca54fc21f153e4dfa5cec51d028d29a62ae86de858b0ffc06d80850fde1f8c9114061973a37945348eb100c20b1466e810f22210b161628c44973b0b1403e8e9e915b04548c2901b24a10b1697b8a691d6222b4754933d10de44ac432901f1b123a1428c8061173a433410a8e651cea0b146f2807714263372162c0eb05892e7643390fd115a3aa453491651d6122b64568b9d00563372456ca691d6222b46b9851900c22e7466e81152b02018a5cecb9d14d23ac44568e0f1ae5362653484e71d6122b697b8499115a3a4c90a8d889d2729a4758851900c2561474950f58a32108478f9012a1a31cdc90850a38ad24cda82dd337219a18c426d4ebba66e18d421e92029d73514426c4a699d7229a466e4eb99cca018475bc02b217e4dfa604c2b3259529a65348eb700f24bba5cec0771bc929a64568a691d3e416c7548b9d01fa42ec39b92fc980f08549974b9d9d3e2e7408090a2973b3a7c6f290d11cea43d402b80f7173a301c75d8c27068e39d46b98533087a02140a787fb0fc25322603c8ad0cd24ad475c4b9d915a3024603872b0e6e1cf485e8b9ca1eb450439b90f4a28322b467e90f59d7619fc74f50d181b2428c0738e74a14722b410a8743265e33f40098b9d9d762e743348eb8a0b729a4253905b1bca01dc66e90a301f608548668e8525ae42d6a0c8378a147428c03b8cdd1cea35cc0158061010a39949bf901b107d428e03b8cdd00560184456849f023e03bc06892cf003a))))) (q (q (q (ReplayFast.packedGroup 6 0x35725dec5bf1ce929ee53d94c31ab129ee2658a7b1ab62eee01881d100f2011464e90211aa929ee1d386b7269a0facae183a706de2ef45dd8a7b2b4e3afc208803b07ba10bc0f9849d08e5570e3318d66899719dc6ae44c38996130c268915298a74f2c629544190865104ae193ca9ea7075c7a944c788aa131aae2c0311e733ce402255c3882a3582ae0c3df07560e22adfc3b7222953f639686a2899b0134a7e44bf899a12fa95dc13d257546a615586ec854b0a948d442b18d7a0ac298bc31120f947a635f91e8910f1afc152826e816702cc98b4825910e2092a0cd419211618ea7b1d1f107de167c8eb924909a23d8a851c43d21453ae610a81010e863ae2adec00f01a14bee1e2851125f548ce264845690c7021491946098c12101c431534b84ae096c24f934aab770214a6755b98d42116aadbc42714c9149e3fd87f921fa407c2938062ab6b036c08389e097032df45c68b80a22f0f8488b54338072104ca1955b381d22a5aad8cc1b28022e82ad7c3a50d6d56b680c9326ab5740fc8b755a99742087c60d48c3843e230c8e755a7911200341d38ebf079e18641c38389085e07ca91ac59b24695696295852f1c25568e27d91a2ab430e0422c4ac395861794549559f86ea0f64acc559d86e60dbc1e584d908bd566e38790bcab330dbc1e5863b0b55565e80793c2ab2b0cc41b25593866a1db2ac7c3350f460d92ac6c70720851a5634a845aa11303a4844558b87f64442a5fd4bf1d41561e1f2805cab0b126424a808cab034b5c1b2557f87960f6431e557587d20e2a480c9010041197e1e8865e8657191c195556987e218d2aaac3c92ad1435e28c90d6aa7b5554a9e8e1501ba365aaaacf211b0a037c700553d81d603946ac553981ce38eaa94c0ed010d54960d985610a3e021aa8fc33302654bd601e841125e9541e1e583d709a9506e06f8ca2a3531afca0d93cca01f0f3ca924dbf8546403a6c6c6d50dae1eba5c5cb8b235204825c5c7190e2e3e0a598cb311c12363406f8f4896632cc46b180e51c792cc607580dd1b7d2cbe2b485df126e17844e74b2d965a2cc45978b8a895b12bc25689a8aa031a2c13654f1865e44caa6ec6770cc63dea1cac39521f54bae0dd92eaa73f0ab49cf850aa99f1124a67525fa6de1f1a78fcf1f24bd4fb60b993ed1e59536e80e87f91739532630c83dca98f217424154a98a7e452a98fc3ef249254e499b522d821e48b498f8b9ca94f084c0d64c3b90be30eaa47c40124be39cc23183db2325520ea7887c6a89b423495954438dd6205c35c8634a8830fec4218847203e409c434925124be138c210419d833a2da292ed25d106a11c421a80d6a8331c143b448d5888a235496a525786d6495a9ffc1bb04694fee8558b850d461b2c0d8504988324122951c3cf25454fe6a838e2c8d5b1ab461981cd839a22d29f5d3eb241e1cc42c78636a7d718e431d858f0b06547a9d9c5750ade3e029d6c11500d14e267358d6d056a396a611c55f03011a5e34e86970949228687e88a118454dee1fe95548acb007c0c0869d0d2e1594a80533b821e04246504b2f8bba2cba989c37126254c8608781071b8d2cb62f285db0bbe2cb2989c40907b94bfe2f8884e873720d4010839b016611da97ec1b31ba20ad478a52ef8312018296bc28704f2077a965d37f153e1f54402903f031a0b3c0f8529d822a460293ed2051bd5493646391cea46b0dbc9349234a49707dc442521d81ca0ad45475219a4d24aa28f3d2690c5647da8f2c611082a47da8f1d08d26d529a6042848f14d1457e294915b8892299a834d069012d451607485309817449c60551178a7243d62058428a1a31b0c83050b5810a038404b4a41948227ba83fc22b034940a625184a103e53d7e219843101a93d663e587e3104d3d4e98387c9108a46da5b4c2a127cd2d966ff82b51ad10a4e12a82a105252b465b48b6509d22b425afc2eb05ba2d7a7a5c16d06b92d8e16882e705c22d8a79ac36d0062457a798c1d103b20182793c3ed21a1076e1b793ea806f076c01b4ecf8cee537273bc6772905382e0a9948e86a314b4a26431f863e0d426c7c53d1e6122ae0fd93b28783162c83f43bd80f2012214ec3f10779048e09188aa82ab0a741e040a5814a055227ac0b109e902b6056924a97c701bc5f14c8382f2320a623c4112641131e2638c469a0b0fb490c42b7849e0ada680c36f23c5310e028911684cf522c1334c41801e493236fc3db0dbd293e0ff91448f831c141ee45e7810a038c97f41218f82382c2f38121010e39dc79383df017e01e4682902300561f1c80f921d186e15847af8b5303660d8c99d8a4e8f83048403e80868bcf048404385e700fa382a2f3c121010e310c2b0840b18823d2c73b8f2707563d640ec83a51e6a14a402587cf0f8e1f343e0902721fe217c8148f5f1a02118c6c78485087a4cdc2b485e70cf616bc0d9853f294d363e36e86e1036614fc3b087b50a0e0d0ca544d019cee3c9c0908087074a3cd41d58f5903b2012c3e3902724be3402621ce771e4e048404383a51e6a200c42b812b075644d47ac4c419cee3c9c0908087074a3cd492285611882115499b86c1247d310609080871cee3c9c1d28f35248a158424983df06de102c1ee83ab1eb207640188c431882363c229912727123d7a6c7c121010e39dc79383a51e6a) (ReplayFast.packedGroup 6 0x120a7adc6631eb558e61428277017558de24c95828ccb123c0718664ac6b047c96756338c22103432d563187fa00cc0878063244e447212dc25b01164df2b17c40d2c5b07144148654a6c712242279363212958ae227848925c558a620a8654a5c74b8c84a56278f5246a2b12c49b26f9588e24e937cac4357dc68b561f850e173c8464899880a122452741c99006072442b4273874e3afa0cfc55711321a1c139819eac3b1bf435c879b0e8d1d5613c827b00e2577411a84df0c821d520a9c33302a60d72b0dc3312c33059c8855617841e4332591ce330cee3932412c6c7164518be4af878b12b915ee363862e84cb0994412857aac2b1a348ab5613a2ae1ada3f5c6310fd5584621984311e81583e187819cac1b0a7c180835cac17124c26c5237a46e01d2aa5c6990d16169caa5845c91bf024c46f560983a22a5ab03c215077a422470a80db1b2d581615586ee9137226c2dc502b82ce40aab01c29f06020d7aa2ed0af28b9071632a81c50cb558061f495ff8b3e18e2afec5630b9e0dd401055fb8c221952afcd0af0de14ece7c193b31d011a0e3e993068b031c9431a457d8afa1a0c2c05503aa0622aaafbc21f044a3b82afad5db209157ce2229364a7ab151c9ea55f19e4e4c6494755efa03e4dfaaf6c45328bf0d14a2f55eb8db61b641ce55e98cee05e2af3d24915e10e161f38495092e07cc1c2845507a60f6c1a285bd0ace005c1d051738d321a2c3869172abcb19dc6ce55e3804e0e4c2cc8587149257861a28453224e4b22aefc3e30c71577613e8279026d18be1c090608c5318a431783dcab2f1d0cacb55db892a0f4c97b5269a4d24792aecc29f054e06baaebc30300b957560b9824924f5574e1ec83cb042a5746a04863aaaff502410a957eab9f3d0482e55c786e232fc018836f2b8710fc65e55879216241e31089069eab0f641ba837307a2165c2f58f550d4553f63618456a93b1c9439890bca88311844c254098e5a1cfc85e53eda5ae43c28e1cd5d23854e060e88c36a5cb0214247844f219e210c424901d0fca413c97250eda59a43b29afc28704f207928cfc3ef00b9441e2b88f2c89fb13f49af504d836e19240cf4f61866604da6c5c61107c6510a258c849108e413c4348f61096135a624f80d09acf02149f6463f8a26122431f4d65a09e358e435933c9ac349243e14d5f876e4dca6aec02b07f650226adc43509f612926acc7a30ed5355e15381bb03bd35562d3933683d707ac09081fd1bf5031e2e881150922021406387d483d707e46fd81fb1bce008c0f5810b01ea4334ac38e1b1c6a0ef46aa8cc883d737ec0fd8de7276e38fc0fc81eb19920ef403c8e1b1c6a362c86641eb83d60ee26aad3b7281a38fa1dcc05f00fd07ae6fd821f03f6379c9db8e3f00a200ac0428d551c36291472681d9260e1f243e387ed203e224403281eb0772002a6aac08500a20dac8678843203a354e3dc81eb112132768a680409777102c24d83dc94f70f8c2c794fd0c75132e24f810a872300ac8cf87d7264d042e6aa83911aba35a41c88d5d021607ec53d8d528987362c8f84391821607e40fd8d5303fa355c0ff8d650722358c2c992051ace18dc39c95c68723042c0ff8d6503fa355c0fc81fb1aa601e464e8023265e357c0ec930709961f246ad8845219e35641d291ea821751048268d5d1776042c6b395cd220e35641c88d630426130a085d381193a35846ad83910216358a6b0d381193a570c6b084050722358c0ec802b260e1f1c80f949cab87570c1b89381193a441c6ac83911ac6076498387c9108a433c5ec8d5eab9b0f8c8204bbba09a3574ae68bba8987130c6a955cd8ad2441c6ac83911ac60764ae45441a8823592ae5c02b1e89132e98387d3099557268919306ab870e446b186671acd52769bf8d54a20f41346ae83911ac6441c6ad81d9270232740858d67081a51046b286112b8951061c886711ac54e0682680791ab9441e8268d5d0722358c1d28079193a19c46b291eb1aa650046aa45c9807a17241d0504d872235a633e8d628987074c8268d54885b106426143918722354c2168d59148a35a280dc66d29364ff2216c42d2962356a6b4cd5d14f719b433b8d67240a3592265d1cf1aa910b621684cb14f62eee03c8c9c94f70e446a98a4527ee3562265c4cb1ac910b61c88d53240a359cae183911aa60ea49028d67042601e464e822504622ce21c8ca7b1aca57246b3861107223574206842d1ab647d41d485bf07424e04846803d04592ee6361860f8862116a216c391177635721c8ca7b1aca0fc420e95c91ace0e446ad91f5242a08642168c9d005649b43e99326885b57246b3841114f6359430885bf0caa1c1c0e8908d2036356401c949d1aaa10d4ad184fb02e6129493d85690f850e4653d8d6507e257246b3861107ea0e446ac836f0b222bc499b81d1006201146aa87cb280221a464e92e9209213046af439187ea29ec6b295c91ace18441c88c9d083240d43e487c70f9619fc422902710d235a41bd93690ad216bc3e186551abe1d8499e8d6087230fd41b68a7b1aca0fc4ae48d670c222ee4026803328820de41bd85690aee410410a8d551aae05cc8e7821f0faa1f5c402903f0016214c8b781f1085a0e443078879220e2a7aae4c1d12b8601e464e8c3780564c1c3e98c36ab8f19ac6b455c38cda)) (q (ReplayFast.packedGroup 6 0x18ec3819097040e3042607cb6506060bfc8d781e907b20f44556958112ce303c494823f12ae01e41188337216d303e5b482a1247a55a25b2c1e9036625e46078b651252307602b819d92f223fcb1d82d9033a259a5b2c30312f2303c0f481b3176e0f5c1e583d1003a08fc4ab807900ae08c447f80d52c76400416c8b6512ce03740758255244a3712607c30305fe46bc0f481b307b20f2c4a1863b127e2da493e42ff83d206cc18183d90796303c4a182ff12f218e40ed893f048a068c4944c0f8606084c0f18f3112510bfe12b830307b20f2c1b98943183a1c0c31c81db26fa091413f828f03ca24a20f4c30307b2004c10a957b03d20bfc60e41e98606004cabd80f5042a250c03c8c071b422edc4bc8c3703f607a44ab82312002574c12c8c0e986f392c6ff43039b420f2c9b48079060630b49db8e4286072edc9b48303186e504c1eb801d0366082c4a180571b5e03547a094a71326259c0d395018c4226326d7cbb726d20c0ca098c370366082c4a1805711fe01e41b8950120ba25e45b280dd1b5e360c65a8e9380563a4aa80cbb726d20c0ca098c370366082c4a1805711fe264cb1d82ed05860b244b382792a0156060d98057294f0f5c00e88ff05da573c4c9430387b20f5c1e5801f00260d8c804820f06060bdc185943103620a9c1b2828b05020cd49af870f0b2e42f285fc2a72b0130de1b88fbf006201e46a78c37047e42fc4684c3786e23efc1ec83d12b8a30dc8015413a6d236841e59413036630b49db83bd1c87390c725c8711b8a49dc69e4e439b422edc1eb83d106e238b40858e432b8e22b486791191c96210c287936ea82736841a38bb706e252c471653699b424da4a618f19280201e46a753699b420dc4a588e98a1bb1b2c138509b926617944e74da199360dbc7be8da100f234626d0c36f176e387c1b88f7108020f5c00e92771b42444408280d101ee3e1c05f8459089223a249fc93f12860b5c4b3493f85a20b3c49f504781ce23fa800c3d907a2341636c828b051e1b5c86e4c9b8cda326c33b867d176e01bc1ec83d707960dd41b783d11a0a387c7c98f991f2e574ca0981b306c6081c1a38943294e2612682c66d193619dc5db806f07b20f5c1e5837507a20dc46828e2d1f7e574ca0981b306c64004103834726d23bc48ef922500ae05cc2b4899311fe0bb48234d058cee19b468294132136400aa09c66d193619f45db806f083a0dbc1b895d303660d8c8bb8347130a504c1d855d5848a250aa09cbb700de19b464d95d306c606cc33e9177068e26141ec83d707960dd41e891af1d82504ca53d36900ae477c91285eb2c762ab4afd541387b20f2c31c89430bf249f61228928a35f0f641e58593243d45de728927d1cad34161fa8bb71a0a46bc8bb936925aa390a9b4cbb700de19b464d95d306c606cc33e83d907ae0f4400e8347130a015c47f80dd01d637147f98fed01aa3d0455695690bd657ea8bbc3f50cee19b420e8bb707b20f448bb51af9a0a0fd43368c9b0cee2edc037841d07b20f4480091779caa01248018ff11a9e44349e58864a0032edc1ec83cb2ba618e40d983630ad2081c4a183472baa37fa682c66d193619dc33e8bb700de0f641e5837506e60f448bb90032002477c68290970e5618ea8bbc1830cda326c5db806f07b20f2c1ba83d12136477c68281db256a163c8d7509b8cee2edc20e83d907a239540248d4f2796504a682c66d19362edc03783d906ea0f448ef856906f6211c43483cb07a20f5c91295310a1e015c26c4c9b87b20f4464d4bb787b20f5c1e583d106e201f4b27909b00ee34cc5da8d27176e0fd433e8d4b0cda19dc6a88d4f240a574c67181b3206a074410387c90f8e1f2c9448845204e21a42b4837926d254c468290410b5e34f402b908d0cb212ac84888f6a13701f41b7837122ee17541d896492136078ca5381d31255592603e867d0ce23f72a53c67d1d49426e10991f1128a03bc07d81610366261416882e705c225ec4d1909b12d145deb279177294e0f5c1e896492cae18740bc8d5d06f60de42b496591d823044682844f1d5d59661ec83cb0426470ab2bd6572c92593c8bb94a707b20f44b2c93070f8e19dc9e59002acb335741bc837b0d6a00cc1fd81cf0cee526c9fe8f1910ae1f749bf5657ac9245dca5383711f763a647e092050cee3efab24c3712c9250047785649ac92529cb2ad4011e3559261ec83d12c91594e3e39034a2ef529c03e83d907a20dc47d28fd91fbe45dc752964983a257128bbd64f00fa0dc47d292051fba59243ea87d7108a1f2c1bd93070ad2072c8bb5649a39e3bf28bbc07d06e23e941eb801f002600740d68efd00ae083c38481b3056603548bb54a780fa19049c08c37039619b4b248ea5294e198c7ee54a7803e004c2c994a6aca300140c6564fac9e01f41b78f7d06e23dc41fa80771a3200cc771867726fe3e5c3ea91f10fda036407780fd01f636847c381b3010a123c15a80caac9f0dbc74580771a325004771564d82e63cd60e88f3499374c2464d564b8cfa19b480056499fb2199c7ef5647933611ecb22c9992782239a972c0e125c9590e4d489af134f0dcc1b8847f11d22bcc4d3564186de1162b1fc6c10b4558f62338511136d58ee47f897905be264aa64c417093a5322a39c20328e548d61f49234a15309f48544197832e) (q (ReplayFast.packedGroup 6 0x17d44d144f387b20f2c1ba836f0c7618d4108922482bf0dbc0af940903a22fea156c47d136d08ce124815082bf07445fc4151846605448178881055e23620a8c4f30466054415681e907b20f2c1ba83710be218bc80686390bfe583c3ca836f06e625cc3cc89c702be13e44d7415f812623cc484815f017d18be0f486491b5d17c632481e91b5e08cc15684f302a218740f4836f06e61b5c19f86fd212e0a0c918822d069e01ec5ed44f38c9224a411981e909e625546d744f38c9208cc494815103d20cfc95984f312aa2642279c36f06e61e4c4c584f3131211f44c384f98d8648ca119c649055a07a45b48649282607a20a8c64902a224a4120892282a3192415681e902a213e44ab8233122218ba119c1e90f06258436b83d907a2502414082330cb21e542f8895c89f3054432482ad03d20f641b783d109f21c3c6d786d52812196c60a822118c11c3e1b7801907a21b5c387940900ea305410f8b9a8e1f18741ec836f07a21b5c3ba94090cb20a0c38792308eeb0d0411944f98c920ab40f4836f00320f4460b891103ba01d43ba8c1d13b61e5c3bf89c909f2277a60ec1e920e21e2c3bc84f913b91dd60f4899313221dd43c4899509f2262a0a8c649055a07a40a88b699b4224461ec83cb0bee18d20eed6212bee0884673415183d219240a88257155a2234381828b217a1ae46d7415183ba2da40f482ad0c920f2c1b780131222307402e8151202e5714700834f1285405e49f834912f130760f48c1d03d20dbc761901712ae19fc10f808700f233e280bc1e90f2a09044ae8955855e40ba488cb6907ae0dbc00c83d1003a035c03a9017183a3b0c67c8d85043e255448880c300ae23e260ec3491839405e1b791af202e571449f897905c22592ae2cec303f639aa80bc9430cbf1e544a741dd855a07742c9801f0026197c1099435036137163ca8908976f0d241a78e008e1f0dd41e883710ba617cc11e90172561197e2c983d9079618d2324c2ad07b20f5c1e583730c920a9c32f8bb706be0a2c1408335065e1c3a60bc3d907960f4432c85ed0c692ede6e282ad0c92197c60b82f5054e07a41ec83d707960dccae2836505020cd4387c70f176d57161ec83cb0c6a17dc9e24dc583d20dbc1e886d90dae57ec3358c62982f0f641e5863a8cbf192415382ad03d2197c1af8309235e0f641e586390b26305ca04828303bd305e1b786d717f6305c0fd8dc4a35f0f641e585f70c71197e8d782a7050e077a324c65f127619240f4877b27ca24da918c179189d197e32f864906de004c36b833506be50241848c152a262fe40fd89208cbf19240f4827f04ee0aaca04893706c61e4c32f464983d224e43c387770f1a24dc49d8931055605b4ac742ad83d21924156923105560a9cad2d5c5127148c60f48da12462504e494878f12710ab6324927d06de316462d81e928123c941a4941312520ab44725413854e0aa446c50718f161e444e34649ab4a41c432453699e4a07f476e507183d249f41b78c5918b65024792834907a20f2c1ba83d923ba41c49b489910cd636bc3c98f910dfa262ca09876d232213cc4c3847d13114da693e836f03d20f641e8903b0cb21bb63358f908c9356940f483d907961bb431d863520023684ae3828726d21922ae3c16d06c9197e0b689308c9324d41b7801907a20cc419a8333124624ec32f80750c925882ad2c37506e2213c2e7827b2b4a24e40f486ed2b8b1e1c49b55a58b5e49f41b78c5918b607a4a0495811e4a0d24abf558186ea0dc436c85cf28122c8613d8b20aaff0dd41b8898f109e24a2a53c9d50bbe2732a09c3d906ea0f441b8961ea78b05b480053698342078293ec67b03d148c615786ec989b1b5c37e90bc895312a448245b186de0dc462685b118c518be3178956a44b1aec2d450b792ba1e1c4af46ed87b20f2c83886ed0d7618d2831c1e920fa4f347254537ab4a3dcc29b8e14961b0f641eb82ab161a0d82800d001138e1e1c4e4504792161e1c48450018f1a1e4c4ed4e4b8dfa36ba721c96d0f0a25da6e2c9530ef6253a6d7cdaf0f061e544ee4daf932a1dec4c84da19936264c3c3899099371e543c789da986f1e544e34c1187b20f2cae840c58fda40fc0624c0f934211fc4cc4bb7a12e18d25b2c5db0bba24da4a3c1bd0ba50c0e36281ae83d32edc1eb83cb003a0dc464d8da103d238e47d283031fba0ef46998b6500ae251c0d98363068e23fc06e8dbb01aa0acc3848efc928f40244a34b6586e2326c0f48fa51b420c0c1de8d33006610045db8e390796004c02e8b65265e03d47e592311b752d960f48c9b06063f745db8e3903660d8c1a3820b1285251e75288c31df90c0e5db8c9b03d238e4181821500ae06cc1b18347208d0c0e64d81e9176e38e418181b306c60d1c4a181fd1df90c0e1e5801300ba326c0f48c8b191a2edc71c8da1180e03d4abf8fcb1b7615a417fd063212907a65db83d90796004c18182ff03d20d8c10a957b061618ea17fc303176e0dc417f81f9042608540d983471c5a37ac6ff868380620744131817327890bfe1818da100260bfc60383d907960dbc1b986390c761b0422f8247089a251a17fc079176e0dc40d983471c5a571c17f823904861a0c46842ff87b20f441208249127a571411841e986060f641e5837303d206cc17f91af16ca095c60789432bbe) (ReplayFast.packedGroup 6 0xc4436290850f090c4e0a881e906263684189862f061a19840f484cf0f2f1e6461b47858f0a272c3bf89c68f0b1e5c3c289dc862722041898661061a133c31781e912aa1e64498469b8daa0c341ba83730cbf4ec413b902e8627220435c8661061a133c32f85690c5e01ec0f4836f121a1a6c5fc874706260612486c6b90daa0dd41b78373276242f4b0e87031c86062473582cf12fa1e144c148819102268c486846112712436124862e910318bc379c78f03d1197e317830d0cc201ec0f4865f06ea0dbc26786f329ae270c3cb89ce8de724343cc89c28cbf18bc0f4865f0f1e274232fc1e900f618bc4868c9a8c5f054403d81e906ea0dbc32f86f30b560d9c360862e8de705444c6865f061a19840a8807b03d20dbc37989931b4218847438881125206240c3896712ba250a440c15128811bce267898b0f021e4c4ca89910202587232fc661003e004c32f88810de60c4418981b091032204379c1510cbe07a46d086f323de257a379c01f00261bca440c30d0cc2054403d81e9099e262c3c08793132a58744c8465f861a19840a8807b03d2197c44084cf0d821d1c4c586fd12971e044ca488182a201ec0f4836f0c5e379232fc66102020c36330815100f607a400f80130cbe0c344c9874b06220c4c44081a903621b044188b2091030544186899300f61d2c18989430622259c1b78d73131a062c484430d82a201ec0f4836f165e0c341b3898d27661c547c785d70bc255fa186c36f03d201ec5978881171605444a5890d131a2da44948189030e0c325b4c5fb1309252e0f4871112950c364a1830d12cd2cbe0f4871102a2368438891ef02a201ec1b78de512bf07a400f80130c5e26142fd81ae8cbf07a43c7865e91033a1c38a8e808cbf19840a8807b03d2007c009888112be1d2c18883130cbe06c43608b219c961d1232fc07b0e960c4c0f4865f14db0dbc4848209273524261b789091d0d257e44081e9129705446d049118d9216aa440c661110224442f8894b12bb0c349e6494b8be2252c4ba807b121a27441b7893903123a0447a82b1089226c2486c37506de24322f8c07b06ea0dbc4ae86bb0be2168a4aec01f002647bc0d7894b88c2268a488c881048e2542486c6bb0b5522060f48783110124260ff8e5a9103198403d874b06220c4c00f80130d7224240d887450dfa0dbc4a9897713a6188c440490986ea0dbc2d185ab0bee50c23c8c79903d119860a8807b03d223fc33089111212252c3c887851216243435c86fd0e89252e48288d3122224240a888ff03d2508c3c7890a9223054447f878b8f2a07a2330c15111fe07a46e2815111fe07a43308799120919860a888ff0cc2508c469466183d20f5c1e5836f06e6242c26d878b121213ce35e845c82a313cc0b684f302c2244403d83d707960dbc1b986610e96054426a466189e607a480082ab122201ec1ec836f07a201f4536903b0cb61982488c4f300f607a41eb83cb12220c04183830902ce05b480084d91246234c4a588df1361252e1b784ad0cea3e0a491c3d70d7a5672488c2a909e50c0e00f80130d820c0a182c30520a123661ec83d10ce70cc4a8d466191b219cc3308f7a91b33de43348f949103062c74346ed8c42252a279c07b03d20f5c1b7801d06c613cc9dd82f50612035437683650556411c33a8e1b01b63672376c3d906de00641e88331066a0ccc32d807503ba25843bb895e89e701ec0f483d906ea0dbc00c83d106e213cc1b2828706620cd4199865b00ea07742e9896112b6190c33a8f9489e70d8c0f482ab054e2204ad284f30dda08dc85b48818796004c185805c8ddb0d8c009827904f64cbc3768079045913ce27989508ddb07a41558555200113ce3c3894e85530f2c00984f284672cbc84d415f87960dbc1b89607211240247408ed91a1e3d9c4618f8282a31b0c22e407b83d20dbc93e815f0dda08cc154833124fa057c0a8888106c62c8403d822c91030dbc62c8c5b1822084479846ed8cfe3dda154d27d02a208cc0af82a906de31641ec83cb06ea0f441b886592b02173c798863b04222c82154c15f24fa07a41b786ec847b0cc48c4959482bf08cc1ec83cb02be18d42c7960502be0f641e5863b046608540f4900102da0d8a0afc2330796004c11e815f055209fc13b940906c613ce0b0805c855308cc0a881e9048a08fc4a7893d0f2656540b6894882bf08f40a881cb122208cc1558245047e24f40af903a847b08cc9f2823306122c840a881cb0c624a4c0f483d907960dd400f801307a20dc42ff82a90ba608f4198903b2c0609dcaec91dd110213cc4e9877b139d13ce1b7837303123a0422494fd09e522064b9877b12ed13ce4d7877b13650aa60a8823306120dd41b88335201a0d7c154823f11b908ce44088d9042205440af823309e607a41ec83cb0c5e18d2279c88124fa07a41b78c5b18b250242798da091b308ccaea8150910308cc0a881cb06de22044a188d91222571410381fd1cb5244600f80131e5523661198881128649f41b79368910308cc0a881e907b20f2c1ba836f042608fc4ab80571102259c46c86351b421aec31785a891b30f5c1b7801d0c6219747a0898d12f206249c4488183d20f641ba83d104aa4f346d08daf0c62418c36b91de8e1f021cab88d948c93030c6c24185aa9206140c3896e8c5f26142fa8da08be3)))) (q (q (ReplayFast.packedGroup 6 0x24ea4bbc27f05160d724b9c7810ef6271a27cc36f06e613e24b7c79f1ba925b6361836f06e6134422f49678ef61e4c4e545cb86ea0dc44a385ca8c8b191c322447988f21394487495f851e0a0ca4e495d938a11fc4dd447989be138423c892e923b137c27284e1123a11e44df45d9912a190c2ec495b8c4226c20d3c1a7122125561ec83cb0c6a48f431d49078c42241c16f897e92a3252c0c4862112e9252e3108938928f0f64009801907a200741b881c52bfa19524a1c1650ee60dd41b88621139e25bc09a85d5109e2432491c5db129d24461ba836f1221245e1ba837304aa55ba489c6d50dae1ec2486d4a7120b175c2ed89ce910301247bc45f78bee2202479c225044233aa476c37506e2251a2e7c1bd0be6173a475c27d051a0792474c8ed0f1e23ca46cc8eb11b223a2472c8ed11e611fc47548e387ae0dcc1e8837108e2237e87d80b10a1111e61b98371016211e246cc47b11d90c4e1898165132522061ec83cb06ea0dbc44086bb034218ec2d146ed91a61bb44a848d38c4a188c4e844e389c62702322c64513b1221e321895a91030dd41b792248f230f6c9564361850a0d820afc50f02bd1e3e24089a68b0318542c0478d83fa532a07fc0ff27a91e261b98bba8f0b51d47b147838dae5632173c2e716bd1df63c18b8c8de7038c53446df881652a235fc599269d1ace20692b08cc30f848d2422987d24a4201bc229006d197e35c962689fb10d427e45c9882217220b2c71102c919261f88eba89e710047394461882253fa1b0c27d24410d4e1e786de86670f9c82d431581d24682158c53b18190a5e06d8bec84cb0f6ca2b41b5840e4c720b5c37506e24bfa0b2c1e902d605948004169809201fa0b2c16b02d207a418a81b5066a1b5c132816500f60d8c1b28277084e01fcae983bc84cb05ac4d0878703d106d63c389dc82d705a415586d502ca0c541ba837102d62c341b08281050e0cd419788d9217a47bc4bb89830ba61a9435d82db134a1184132416b82d605a41558165062a0f641e882cd036a0ac423085ef0bea47bc37786a50d16099419a8d592b2a19620c2c185126624940c5892084cb24ec4ec89d312ee188414b818904c906d618a89a502d20aac0b2958e82d705940b482ab03d20c54ac7865e82d30c4c0f4816b11020c4c0b489670d6607a44c282b108c217d42ea85ef125226344c78189036a1884335949a855304540854169a3de22020b2c31302ca07a40b4816b8f1a262a0b4c165062605a20b2c4f305520594186816b23de05460a888d2855313cc18a83d706e60f441b882a905120a0419a8333065e19241a989cb1306247c28486bf08f225dc4e082db1d950aa615484f305560d7c1839603124607a43c6878f1209197e3c689ca89e707a427987890626197c4c5816982d2239232fd3c503d113ce479831302ce264218ac1e9062a13ca324c3d907ae0a2c197959a8c5f0dbc1b9888e89e71dec3bb89da862b07a418683150eee26c218ac44d00f50c4e0f48c9b0de6268c230830f849224e2186c36f06e613ca158c36f06e2109c1d6426f86de0dcc365845e82a3237c474407b86de0c3406c826f0cc21df403d878502a21164189415183d201ec0a8877911ea09bc03d877d12ea0c34158890c82a30c34137877d02a2259c04988e50562261a03dc66102a207a403d830f02bf17c44a5407b80f609bc36a837506e6197c0af807b099209bca11877d061a05440f480d906de2edc94d430f80f609bc18680d907ae0f2c26a82b111d9057e03d826f0d721df436a830d01b205441eb83cb06ea0dcca1184c902b6542413b90bd27621c0c06c801d07ae03441b7929b0c5e1924471407b84de1ae43be8661061a03640a8807b03d20f641e5836f06e60f443a5874514861c0c18a845f02be0c3c0b483130f064a6a187c36f06e609bc35c845f061a1df4187878f92da024c4d4430f86de0dcc13786b908be0c343be81510f220c3a330c77d02a2221c3c78967132609bc18680d900f607a41ba836f06e61e145c5831720da1af4330488784de0c3406c807b07ae0f2c35c86fd189a1d1413b95088f1f07a43c7830d0efa09bc44382b112ea243604989b0910f1bcc47a478587ae0f2c1b7837309e6136a3bfc887201247a23bed1ef04dd0c3e330896685f70dbc1b9845c84df07a40a88da1061a036403d81e907ae0074137877d04aa1b1417d80d5189a24343bf8785130609543628c4d01b20f2c1b7801300ba0c3c3248bb702b6247a486c6c5061a03640a883cb0026017418790c111c91e2e361836f06e6115a3bec1510f16259c3be836f08b2261c23e88e5278226223bec1e900f605441868913121a26543be898b09921982489c36f0cea3172486c6fd0dae42f436186618126261a324c2d30c9118be4898093122d0c4e4d9809312ed09be186815103d226444a1862f099226bc189830d11e61b1406c83cb05464304804826e85f71b1438182fb0e8d18be1b7837329fa01ec3a5830d01b20f2c009862f061e0172317c9af0627024c4b9430d82a207a4330830d0c5e0c4c6d084cf121a250e3cc89c6921b07a43ca862e910336840f4469b86ea0dbca074313862618bc186866100f607a444084cf2c3a17c63cc878313950c4e31781e90d360c4c3c785f086270c4c44383130c5e0c34330815100f607a46d081e9099e) (q (ReplayFast.packedGroup 6 0x18bc39b80bd80fa09dc14280bd1305138e1e887810e72138c39b83d706e60c14471878b0a061c84a4e829120224cb2390c62f00fa1c823c0c1e906461c8c0f445a386ea0dbc2fa85a28eef015c355470384ae1c0c371475783061a6c9f481848eab23dc11f88f88e474f940af472184ee0d7237dd4011de9090e121823712ad1b8e36a86b921791b7618483628d5724fc4bc894112c91a9e0b0896f11d11a6e1ba836f29ad1a1634288fb05a62592342c2e3059e23f2340c45d09a90c0e18182168c5f0064301c36f06e20eba2fbc179180117a61eb83d10ebe140a187c30f132517668b180868baf0d9c34d94308b9703d4abd45c184925752272c8f7049223fa271c28b050252721afc23f0492255a19fc27b050e3d2a0b6c16d13b50cb611f893c86570dd41b9828505221ca2193c27705020d92191c97312ce2772182c5f10f6a07a2168c2bb1396138c48f42bb8576246c27089188577139427489b6855f0f5c1e888e30a050a6e30288ed0bf907864a58932839b0dd41b9899082db18944a740a987ae02a20aac6a70536073437140a98d8e5672047c6c11899006600c89850152266c1ec83d10f3207a404787b3134a1ed419182490482091c4958959128a05ac182865d2c1e19544bd896925d61bec1688295122a1d5c0a0883c811f023c0aa80190152266c4c2879903d21edca7683d1079610a41ec837506e60924120892b12b217dc19f863500924ffc3ae86a30d7a591c4cb4155803202a44cd89850f3207a43db89a307a20f2c21483d9049224ac2fb899d0c6a1884641408f811e00644c280a913361e640f494ed07a20f2c214837506e63134a4e87290d8a25a415782cf18620482047c0a9133600644c2879903d21e6c4d0837506de0dc412a825704ee0a0c348896912f609241208247059e24ac4ac89450b82403409a818303c2023c2fe40198152266c1e5801f002600641e8801d02aa0aec19a879f03d210a40b6825704ee25ec1b2835f0cfe05640b08bbf179224540618900857705544d280a913361e040f487a913420f641e882bb12b2196c323823f047624ac4a285c111da583c4cf8969036e30cc4598895119216e4342832a8577055415d83cb00260c2c184805c860b0dd41b886410c861f444cf42bbac36239a0b6c79f189a07a435c879313410556473815507a202a41e58429066a05b2157caad12f505b61ec83cb02ce442c03f804902c7085431d415581520f5c1e888e30a0626640aa899f134a266c27083d907960f4421486550c863f4429988e702ce39220aac9a51336238c4cc84e107ae0f4428189a307b20f2c0aa84290b9617a44ce86350c423f3c29988e702ce391a0aacc0f133502a60aa82af1342058c0b6829b0532261447389690c5e36fc4cb80a908fa26620b6c9a1134a1dec0f485c1003e004c00c801d057626140b687ab054e268c35386f70dc622cc45a882f119221dc43e895906620d7416687230e4218944a282f5060e25ec480832701c642c215dc9a1134a1dec0f485c106ea0dcc1a187b10d5622cc45a88bb112a20bc464882320f60aec16682d112f6095c381830512d21b14351828b11190c16168897b0e060b344d283d9003e004c00c83d1003a0b8c1708901128a133c32e87eb0cb625644ce88ed209a267a168c2cf05a225a4b07894485770c8c3bd92bd0482091c4ac89452c1e19744b4897b27a61bec9ab82bb21621d5c4558b5107fd058e0aa82af1342170418287730f3a1e944d189850d4e0a6c37188bb20f60cb400f8013003200740b1815b1202245417492ba8b830dd41b885d50bb6213c4cf432d82aa0abc4d083050f4a261447385c1065a227a2e0c5c111cd0cb60dd832c8b83055415789a1060a1e944c285c10bae091c4a245d783424e7a2e0c37506e217f4806832d84822562182c1e90f2a26140b682a720f10abe15789a50f4205944d489a2855f0554157830513461e9c817430582aa05ac4cf86430a1e1c440b287770dee17dc3d6899d130a188435785d706464afc46688cf10ee22a4390871f0d020ba446a4155925605544d08305134605943d685c0860b05544d0942311cd0556495801f00261b742f281550c0a267419689a30bb207a43ca877b130a26940b68335060a25a40d792ee8bb31dcc3ce85e3134a172c45985d9133d0cb64ce85e507b20f2c38881650c4218d419687a50b8309244c2432d934a172c4a3899f0c863ff20aac15503d205943ca877b134626144d286c102da0cd4626827706c9055649586dd07ae0dcc00e83710ee626cc4c2816d0f561e944d189a50d4e055437b88b3116a232443b887d12b20cc42e0853f08e226641228945065a2454038875502623d2c7059544865b0cb427493de8b830cc44d1801f0026006400e89cf0e4218743128049128a015c2e089010d8e4b044cb45c186ea0dbc2d18603045a170411849cf934605b41ec83cb003e004c00c801d059a3d2c14f807f12d20124176863b00ae24024d9c24912551aae37186ab09f2265a4d7c47d2c8926a635c89a7989a265613b93be8b9f0dd41b885ce9323095436286a292830b844a0497f92fe590a4c6c6fd0d7247324c1c8e30f1623623cbc98908f6261a2f8c79713161e4c4c8415f82be17c44c542ad91d2590c9e082ac92ff271c23d89bc855b1204156497d931213844ca447988f2) (ReplayFast.packedGroup 6 0x318c7ca87291e520814770419f888207e405e801900f60f641e5836f0c76067c2fc8c5918b652720cfc3d9079607e431d844b0026067ca89845e833f16bc00c807b07b20dbc1e8808f293a19540cf893a88bf00641b78bf904023052225c01900f61ce41b78c29185652720edc5d5003201ec1ec83cb06ea0dbc1b983d116ca18ec0ed86c10e72068c2259309128e52743cf906d0d5630a2225c01900f6257c2ea85b1293a09dc0f244418baa07a60f480bc88571b240d1959e86d303bc068431382ba136217dc3d70796136414d950682d719144438960817b02f44cb82fb017a265cb23801900f61eb44c2816b0e2626ca0b5c01900f61e9c4d187a10f5a26141ec83cb0c6a2674310831302d626ca189c9a500320f641b783d1133e1954186c6431f290bee4d789a08537006403d836f06e61b0c22f8727217902f61b9836f017a1172127c4ad11e902f636386bd017907867b684671f15067e3218c6282cf00641b78164817b5904127801906de02f40f0816718b6067a127c01900f60f2c1e8940283c302f4b20801900f60f442fe94e30db2067e00c807b06de267431089a30d861c9c85e8165abd2313a05ed641003201ec1ec87c306de0dcc1b88f6d134226742ef8f8f05360ac423894bb1f1500663c0819f017a059418980190f6e17ec186419f82ca1e041b8837303c22bcc17d83690492067a0f0c165017a0c4c3c087b3033e078418686fd0dca0f2c1ec86810c6a244c009837306e2093ca459138849f42f43af847105f623620cfc781017a24e434089330d5e067c487816512520c3418986fd0dca1dcc1ba836f06e600643d985ef20da138c49a8927125e1b442ab824f0df20b549f888c50d0e10ac225419f861a02f40b283130dfa1b941b78373033e1104225c45d125911060cf830d017a059418986fd0dca0dbc1b9845d0d4d0c3e3af90fb050a42f20cfc30f0e4602f40b283130dfa1e8428781e107960f64340863506e60dc4222819f08e214fc29d80491f563f1c69c8f1f2a61067e2258441088a078437e830d0baa1a0405e816506261dcc4df89b913821b3c37b80190e3e17bc46289bb0c86067a391c30f087a078418680bd02ca0c4c37e86e507960f64340863512260f5c1b983710f66134c2228c8f217a1d7c238872193120924497430f888a10f4082878108c6078405e83cb07b21a0431a83d707a20dc426985051f56119c7f142fb861a02f40b283130dfa1b9417d41e1861e078434081652a0107861248681017a0782187c0bd02ca0c3a37ec0bd02ca0c4c31780188d4f09244c34681817a0594189830d003217d4317c32b0f6d17c602b831687f30fe41fd8d068baf0f641e5863b09550c360f4801884670f5c1e584d92c81059605e878104660f5c1e5836f02ca136422c4165817a08cc3c085d702ca0c343d7833500ae05842f8836f00264cbc22c45f186e2586419390a111c90c3618682328baf1e0411980bd07b20f5c00f801307a227242eb89db0d7a0aac00c87f526024fbc3d186f104de275c49c88e313be140c32a85f512ea06bc48e864313a2062475a45d7817a0dcc1b885d7137e2bcc47a45d78f0202f423f89c889c70dcc1b8850108e109be1eb83cb278e136413744ad8c4223ba119c23300320cac1564233817a08cc3d18165066a40ac47a4269853e09a2255c36f0bad12a625489b1121612ac4e444a9895a12a4481447988f23fa43338fee88f3198c3388fea84671e04119432b884e180a119c0190466180a193c27d228d0c8e2fa8634846701f405f88e311b1059e1ba8371121a213c11940bd8c5e02f400c842702ce1b0c156c37306e20ab4b2188e9138e11ec57989bc82cf18bc05e8019084e0dcc1b88167060a313414290fb2c7223920f4c3d907ae0f2c1b79376839b25b4156897e82cf18bc05e801902ce109c0e6879f11c6239480888cb0656442a0b3c62f017a006421381cd0f3e238c0b388e4839b18bc05e8019084e0f5c1b983d106e207a42f883230dfa564c0e68327189907360e6862f017a006421381e90be20c8c36187410d4e541a0e6c62f017a006421381e90be21e2c9a188e882bf0dd41b7963e817b4f9435c89a7017a07a4317872102bd02f60e686d50c5e0dd41b987a70e7602f439442a58ce23d6a0e6c62f07961c8c3d383d10852138cb0e86b907ae238c28181cd10260a9434085610f2625f412484788f27262c12489308d031c0c35c83cb07a210a4409878b11c613941b482d30492249a1b4c79713150a9635c862f07961c8c3d383d10852204c0e683d709c6587447185030b461c0c1b4805705490da6271871106d2007c0098371035e015c0c286ab1cb2048473685611ce2014430583fd088a12242889294839b1ae4271862f07961c8c3d383d10852168c38186d500261c9c37181cd04ee1bc42fd948b0d02015c0c286ab17ed1a0635c83cb0e461e9c1eb836f06e61a02391c4e32c3a07a439187818e4218ba271c62f09c61c8621380188487466412182471251138e27186fd0e42265437147218e4207a427186fd0dae18bc2f895930f02502403e83628f030f5c1b983d106e20c9e142832702b243ec282472189c61bf436b81cd06ea0dcc3cf87370e6241b43c587210d56113402b8685130d1c8639b84e30dae1e6c39c949d0f1630e4222964289c71e0439284e30dc6))) (q (ReplayFast.packedGroup 6 0x6761b780191d0e0dd41b8900d02bf3b7c0fd832d12410546048815503d217fc00c807b06ea0dc40a887b082ab0244009801f035a07a4949801900f60dd41b7837302aa317474387290eae048476f820105b9055604881e92526004c00f81ad003201ec1ba837302aa0954362872904d60a8c12e88da82ab0244009801f035a061417582cd05ee248411f85c1127a586c46d4151a01a090a048c19d011e02444ea80bd084e0dcc1b8895d15e623c2048c08f033a054405e842700320dbc00f80130db2173c0f485eb02be024415681af03422f6c6ed829b02a9068603e819c833f0d643db415f817a067400c807b084e0dd41b8815f201a0c1418387ae82bf04ec05e801900f60f442e783d906ea0dc402b8755033e057c14385d30ec6196a0cfc057033a01e436c80bd084e006403d83d907ae0f2c1ba836f07a200741b8827704f6174c45888b72bba42f4068819f0f6e13641ab953c833f02f42e786d9003201ec1ba83730e520c0a0afc19d017a109c09d85cf00ae1d540af81670f260d7c0a1892882cf0c241ae415f817a109c119816682ab07444a8893282a30dbc1b880191eda01e468a93b909b902461b78373111e0ab2047c19d0032023c04880bd00f6109c3db826f0559023e04882550b5e006403d836f011e054439c949d04fe316c9f38593039a067a047c09104aa1b14626808f02aa16bc00c83d906de0f440af86551f1e3e540d081a7039b583c2ff41a18c86254a0b6c36f08810246048815500ae4d2446d415f86de05542ea890516ca0d9c0d0892282a324142ea81db23622d92048c08f017a006403d83d706ea0dbc1b9801d06e202a462e8c5f1eda0cac17d8f830062010c3e487ed2c8212a4394812101da23ec48180911dbe3d0441f8d9c81530dbc1b980a902a211741ec83cb0d861b1c31a40a9803201ec05e832b01521c943989639268653b485e40a9817a0cac00c807b07b20f2c31d87b70f5e0cd410a9618811f05b405e836f06e2023c2fc83b2811f05b42d780bd00320f641b783d10152057c047865508be53740b58427061a31840e6408f803201ec1b7837306e2023c3cf82851896198c87d8c610ec23154233872088bf02f400c83d906de0f4432a94dd084e0c14183c8e306120cc4b0c88e482bf05b430e80a902aa16bc05e801907b20dbc1e8894f02be023c32a895329ba190c213830d12920a6c3c740a982da18741ba836f015216ac363816703390b762e08920833b180c05e4167817a109c15640a996ca05b430e8155017a006403d836f0152253c2eb89212862057c33185c1061a3d54a6e8427129209bc3c740a9817a006403d83d906de0f44054816729ba4c247aa845e815302f400c807b084e1edc0ce8359060e02fc054419d803201ec05e84270f5e1edc19a961900ae02a605e8427015223a20b6c5af003201ec1b7801f002624140b6819d0dda12b42ff8f2508561ebc3db8335155a12ac0c181af05ba58340b0890689570dbc00c8f2507ae0f2c030805709b212ac7c044ad817a180c05e801900f6109c3d787b7066a01f487842dd920a006403d877313b6274449c86a905b912ae38e81d112710676331819c88bf00641b786771eed06762d7890502da067405e8603017a0c3421381cd85360ab20cec0bd003201ec1ec836f00260dcc1e8837104aa095c1428277050631640b38c61185217fc213865503be43ec3cf9459039a1a140ce416d817a006403d837506de0dcc0b6873b0cc60c343948167084e11065c482ac861b00641ec836f07a24c24631416d920a16bc0b68183003201ec1eb83cb06de0074376830d088210ac3db830706b2035426c8e191b363e0406f9586888302f400c844100f50c3637680bd003201ec186844185ea18ba186c6ed061a17fc00c807b07b20dbc1e885f1054e355c1ac81df0cb20a3422080790a16077446e444180320dbca6e442b865602f2186c0bd003201ec180862e82db0b3448285af017a006403d836f0dda05b403085ff061a0c043db84270cee39fa186c01900f61dcc4a189db026a25d20b6c20f0dd905562d781f902aa067c482816d11a6017217bc01906de08241058e6a84bb0064104890880bb00641b78f8f0bfe29b40e581f9003e004c0d8836f003209741b88f6d006207e41e580131dbe07f402e812101b203d46ce8085008d05b60aa81f9033e006403d837506de0dcc0b68c5d18be1ca49a3416d83f200641b7801f0026082c0ff820905d606c40b68ec285d7006403d837506de0dcc5fc8e6b17f61ca216ec5e30aae2ae42bf419f87b20f2c31c416d83f20f2c009831100b90556122815482bf0dd41b780130d22544c2d5415583f202f400c83d906ea0dbc0098441033e057c0aa869118b256642fc951282ab067c0af844103f202f400c807b0ee60dbc0aa85f908563e3c1b3816d030618944ba820b026905560cf815f088202f400c807b0ee60dd41b78939126e189416e812102aa16ac48886c7124a24b435680930df223dc493832b05ee1eda0aac15f1272189416e812100320dbc62f81f900f61dcc1e580132862245c37a81552bae24a216ec01906de057c49c862518be07e425580bd00f60dd41b982eb05ba249449386c9122241b47aa830d1275057e0fc85af017a006403d83d906ea0dbc009837307a2057c34d85f92a26023c32a893b0c86) (q (ReplayFast.packedGroup 6 0x71e2cc93370562491472341c18026071c0b583f5038240d43e39027071e06f433e866d0cfe076c3088bd9044e16444018e44844f1f0c9fc41db80de076c2c88227266d071e0e0816b037a40d43e3902727fa16bc3e588690f92211440281d107ea19b4210867f0466071c70f861117fa1f0c0fc85691e5a37ba119c0130a1e0dec1bc85692a2e10f4a238e57199a184420c91e32bf5089e5f88d611cad07060de82270cfa19b433f91770e6e0704109859f0c6d07060e080610c222bc2113c67d0cda19fc8bb8737044e084c5fe935d03b5089e0378bd51bb601846f486112ad215a42c1837b030a357465b41bd82d606f433b8f511c7d073e33b866d1ca507360e7901a837b05ac0de8611039a08cc1218227206a19f43e387cb204e21a433f93fd267a39442d78e45049f1d84b14422782d608cc0de81cd044e090e30883f1045216445788215266e07a40098df5206a50043e38cc3204e10649fe8803259a16bc71d922b232108ce0e681bd02d608cc33e841d02be0182119c61107ea48142c88de10a4a4ba4433886521fa409c3248803090e47946f141cd837a05ac0e681e907ea450470a41cd839a089c33e84231c31089e33e8e3c839b0fd49028de125aa376a0dec16b039a06f40f4c3f503c34b6c81a41db8cfa393a0e6c1bd098607020e3c66d1c3907063368de8837b19b472041a787ee4a720cecf3f26790616009861108320fb4afa91de82db089cad690d482d705ac0b681a71c220674009861107e206146ee8be100de08a42c88af1042a4cdc6f886c3280232fc20c9049259a121c21884c10e921a8c71185bb0a4a19543248761209e358c71241a782da18441f881851bba074433f8e2d053a380c10392890ad218d43e187111c46149422284b1219d068634784a4833b19f47134189a80237c20c2c16b0cfa389c902816d8cda38aa0b5c6771c51057e10991eb04520ed20aac1ad002205f436586a282a32ab43da414184a2094c3dc413f837a17b4414413d827e050409e89f4817b1b1c8c140a9874e1f6c2de85c2814b19f403040918fda0ffa047c2a1034650b203dc0130382071c010405d8026468c3e0876c803f2e0c4148b12803b0db424482bc803310241ef83a5073e3cf41ce4013803a004c35280bd00ba006430e85a306de0dcc22e8013003e274435a89b0803f004c35880a48033006403d805d011e1e8400f801d00261a9436a80bd07b20f2c1b7809118aa3e2c85e86350eba17d47c686671f11024600986a50121023e00f801d00261a9402e86d5017a006403d83cb06de0dcc1b8808f084e48c41d690bd0bea16047c5853b08ae3e0c22389b1014b1abc4d5408f803e007400986a500ba02f400c807b07b20f2c1b787b3055e0aac7c583230de1007e00e808f07b20f2c31a836f06e200647b684df00260dcc2388467003e26fa047c0bd00ba0f641eb83cb06de17d49bb401f8d5e26e2009c42b0152007402e80bd003201ec1ec83cb06de07a42fa86e50c6a057c0488013003e05447c58155003a023c1b7837308f6223c4ad80a482a30f2c1ec805d017a07a400e85f50c6a00641eb836f06e205442338f6d011e144428e824f1ece0c4c7084151803201ec02e81e90dca1b5405e85f502be024400990bd0dea17bc2ea801d0ee626fc4db89b91376144431085570e3e15e441d88c4802702a400c836f00260dc412a8c4b291631545fc846702a102460af805d0daa006403d83d706de464c2f490bd012231820afc05d0daa006403d837306e211c418788e28153017405e836f06e217ec1d9401f803a017436a80bd003201ec1ec83cb06de007c00983710bea1b9431a81af217a17a40548e871cfa3a0c2338155937e18844dc40a9803201ec02e86d50dca42f42f480bd0bea0dbc1b9815108ba02a20a8c96b1372062449740a987960f6400e863500320dbc1b880a512a20782052c9c308f626aa048c01d00ba02f400c83d907960dbc13b86910de217d431a866318b9007602e80bd003201ec1ec836f07a21e6c3d382af11c607a42f78655003a0a041418c6118aa05ac16880710469007602e80bd03d217bc35c8813003201ec3d3879b11c60abc38187a90daa0f5c1ba836f06e60074371872905361c9c46c809102d6029416880d71efe36642b080e509ca4e4c3bb4091803201ec02e83d90f360f4405e81e90bde19543d388e3055e0dbc1b88f851ede58f47c6408f939218844e1405d80ba024400c807b08561eda02ec09100ba023c22580a9131e054412a825712e20b3c4c04151811e02a40a889c500ba006403d873107ae0dbc1e8949d189a1b6c87189d91376138462b4151811e02a44ea805d003201ec30e80bd06de109c27c9231135a527436d847d137502a602e801900f61cdc30e80bd06de1b64a4e9231084e05b2048c05d003201ec04887ab0e6e02a436c81508153006403d80910f3e023c4ec805d0e721cdc3d580a902a305b4a4e40a980320f5c1b783d10db6438c4bb8c5702b20aea048c05d07b20f2c31d809100ae02a2048c29f07b20f2c31d830112a9017604780bd012207a42ea81510bf2173c4a689cd0c4601720a8c09102a2023c0f480bd0bd624d405e85eb048a25320a8c1e90122006403d83cb06de007c00985ff035a05543768e87030a054414f819d0f5e057c19895d71e95057e00c836f02bd) (ReplayFast.packedGroup 6 0x33d4334868080171144042804f06da00cc36c91cf00161f548cd84468db31d5c3368ee088a305e416880fd08a21b643918061172a57c433f8ce28db305e4678867f0d011146196808502f21b64030845100162fecaf8867f1d15114622885c08db300cc042804f06da1b641fa87570eaa3b6a3abc033087d1d560e8929c8e53449c18142d1871a0b44220471f8b321d541c542d18cee0b421e2c7bf078a4e1a168c1e905a235ec03b872119551a0e0fe868285a30b441f581e9009e1c7c04287290062593475587030242038433e8fe90b322cec3aac043087a453a394c2d103d21c8401286f90e461ca48eb821300ee33fc15a81fd0cfa34dc90285a7046234ec164822116691ca61f58e7119b2038415a91ad0f921fb481f90310f1a121c1b78eac8e470214027964c8e43087c992471f804a3c0c37c83eb004a021476480e1044e398410991eb083a0e341da82290cda3c12113c1d1206a081c11344cb86da00cc26583c50dc50b4633b94b103d23e0ca5881e91b2e013c0428ed92c9a3a0433e83d1240a3e020f4c1e929620e3422082d109865794298c7030cee048407685308e0703ecb0b46fd81da081c1319651040e098c89046f981f655ea0f4c2d115060e3422081e900ee327a113c263044e1f22168c3f505a24ba237bc173010a0ad441f82630fe6202c40c943f03191bd6a008e868ddb01dc0b546e381c202140278173056a1ef43f7903088a30454ac542fb80660bea0bbd31b0319002e3368033009a0db48e787d50fae2114005885306f20dec0b9817709ba19f422846d9a39e05cca0846cf843e367415a80cd0f1a2b247c58f950c0e0c220e6c67d1aba473c1bc837b0fae1ad43e58853039a4c1a358cedd00c25004689469b8e6e3634af84681973257c467b41e1871a110403b868108460fd40f08cd28d0304ec34d86b10cda1a02364d0d31ad11ac65eb91ce8d3704eca068e5b27021a0634d8680895312a4a9846af9fce337a356c209040e0482050c67f014250049c08f1281435004320804d1e2a0284156933d1e1112a66ae84a8837b10540de46ab871a110234dc6110c821aac99e8a850a561a6c35694011d051ab63088415055a4f2cb298e8a8d57013443280a1203e473c72d46a99d0e500476f44ab89563aaa353d03519bd1a9620a864908f61d242dd916c8d373b6c2798ee28c9310543244687893a0c0a342c71d03650aee01883f50d0a39a475682bb19c11a161fa90350f9621a434294011da63c12342d2e91a751a060188ee11d12345c332d0212069115e33b84568ca7105cab0445788ae0482259c07f0cee107433684b2846f08dc5ae4649893a186418146458c22190e10996008c5f428caa9462984224d42301c0491f0517ee0fe81208be30ed48f545e987e20fac7c145e385220a2c09790e48b5f5384952406f80de10742d744cb8996473a2ebc761294221022e7c0e728d91706733832d1cc516c6037841d02d216be03f85a38c22061420c93088b03098c07395768aff19b46a645218a4203222acd03f0ab1139631584e524fd156667888ab1a91155e33f8f928a1719b433f8f9889f30fbc27bc493082e0c0a272d3372492138e13f828f03be4a4a270c743042a54ca265c1fb043e56ac3ea42bb85764dfa25fc7e3062912ce0248f948963105c24f85a70d1a186c18144ad8e3a43aa255d4011e0512a61bc90351e461f1a23dc415061a0f6222fc67f1fd9115e1a3853307ea1084437912b28cd112e10c9314888f19b47444441a53e05aa215c5bb18310f761a3910283ab01847988f491e0240d4103817303aa1f221ecc4152612410c18143d781d620e492d43d18cda3e121e5c0eb28350f1e265936e875b03840854013802653221cdc0130c510dd6009945e86e7004c8764371802612fa057c013015d02ce00980b28147004c051436f802641221afc01307350d5e0099216866b004c27b432d80262f62195c01325ed0ca600991fc8647004c329431380264daa187c01321b10c3600992cc8613004c95741bf802606fa183c01324850c1600990368333004c0cc430380260f72010c01300410c06108935c838f182c10081c685f74bc48e042f7843e0332175c3ef01ee022c88d42dd88aa165499b42a390f21372066c2b50922045490987d50fda40fc15180cc85a3219c87e8664857b113c25942bba03e219476942af883a19f459142ad8c2213ca151c00503e108d619e909f04690a6e8be90c284df10f431f426b80260fac8248185092a125c2da927e84bb03b431f42538e1a0b22121c4890a2612da119c009078d089e3f088052241075640294ac839f004c1c983e708320e241c3858d085a131caf641c7901a064a0c2c0130c220fc4824841917b20614aed85bb2ad21f0ca2695fa82831c9c7a084530036449c35181f32009018e0188493108214ec0319192814300c41b688650282219405090270da24ff2031c10508c6018c463838e836f1b64a7b41178062570a050c04d00620fd41b6886710ca21a480f90270f96234492893fd071e01140db83290142075413a882d0fee22742dc855910564be42478116838348bc28641bd8ec258b20b5c677038219fc72a81cf037a05ac1fa81c71bce40d43e39027071e200c2318e4703b7124c95041c7837a19dc0e0867d1c9a19fc72a81cf02d600c40e3843f1c35)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f41f2840d2b9a0964308962f0b3a162c36c83030f061b3c8d1471f9a5a34a48df8d0c8d5301e435446f5889e4b8a36cc28710524232354c00b110207e420c800b04b218441f8807706061b3c3548fc50da319ec7e546cf87e218448f892b50e4a0a74984863926fa1ad625081028d5347c406c803100161aa48df86ab90e238ca354ce131efa010c353c7cd21fe2f4a343d12322f51a0e2cf95cc8cd333ac0fe80868ba71f4c468445f8cfa117a03dc07b0ba5180e33f81b28b83116c36186348aff19f47c744e587ce009c03144b3882a124c0ed853b0e761b6c8a944ab8a2653d2254c7d70f9645ea22bc00f2671110630a86868857184ca554423886a11c220dc44909090b1e9e591428283151c1f380f309324a9c26c80ff0281078639287b0839b1b2c22d416d87ce10641c3838908aa1614af0415b8c221f0a050c6111161018e20c8423039d002e0e682c70142002c07b841d02b647c425980a1001603dc0ad91f1058e018c03b845682b70b1c031800b071a078422080a101ee12641f7841d071a01dc0b6841b06060fd421586f902b656f2215d24508550fd607b849907de557426c862d21a63d020f0c1cd071a07841fa41cd839a01dc35541cd8142002c163841d071a073403182c708af19dc2bf42c78142002c163838d00ee05ac07b84a923e24edc22b42c789520b1c03180a1001603dc8f8867729623452254c38d03c20b1c03180a1001603dc24c83ef07ea0d5c050838d08823c9c33f8d1909ce35121fac06301420e34254843d088249146c783f4895319dc68a91bd0d4d119633e86771a8d0b1e050800b01ee0094031849907de107416391f106de301c03f8f270cfe338c0d9868319ed10ae66d8cef0d061582163c2c70d55108e23283b4858f0e3405083ef00160b1c03b8063248a0fd633b8d4082db03dca1284228223006c215406387ea05b403180a1001603dc8f88499071a1104793867f0cda3b040888f9887eb05b4050800b00c6017c20e838d039b126407b8025180e43348f8957907de139403f83030846106a0b6c0a1001603dc0318499071a110479383ef06ae4914390867f1e1d018e02f816d095619dc20e807f0306018c9d7866d039a3c5a031c0a1276e00cc1fa8063095114c6a978f40895705b433b85c0895310fc9228f8a82db017c050800b01ee10741c6807f02da4edc2118677248a4c9410f8f0a8847381429e811f259e02b47a342fd8e4e13620b6c0a1001603dc02f841d00fe433433b84230142002c07b83ef02da381485d8d8f023e4b3c040843d05fa048481193250f9208943f08ebd04c602620b6c1f9006630f47598ff702da3c2a211c67700be107403f838d01420fbc00582c7187a3acca008f0a85a3447c81a42c79c0a0c2429e811f015a432a0f4c6031a710756077807e814319dc16881d501420e3422080ef00ee47c469c91f10e423c0a0eac38d08822a0c33b81d5014207a403b80ef23e2108c68a42bb8116035a0eac0a100160e3422080ef23e214c2050c0a1071a110403b81d5057619dc69c866d0cfe34ec69e829d19da1a0c67f42bb871a02840ea8cd903c301dc22041d58cfa0e34220807703aa028433b81e11a2a0b1c35341d58cfa0e34220807703aa19b415d41d5801602841c684410cee07540778077004a12a437c85791a061a0c67844a987ea4b6c35341d581de01dc0128cdf03aa0182050c6ab0cee0284336805f0575028633e84a901422a0c25544a9895207842e0c6a900be044433444a989523a042dcd4011db112a608881cd1cc10446019811083ab184437c84a88143002c077802502761be42bc81d5014201822bcc611095300941f5859115e20e2c361961108b50a8e151818c88cb0e4c2c385992bc20e2a031c0fd07de018a228c8b91b1d018e6c7841500c60dcc85d42fb8f72450a130c2cd068e0d8c5804251843e3602113d1f123ae167c10984d10c6d002e1c6800b0881044e308953f06dd002e33b82d10016044c113807719622f3c0bc9245264a37241128d8f1172374a113c113004a0b44603807701fa47c40058227193e32843418ca2844f089c3908d6a844f0b44a00903527021f1c6c09027065a404c6be41138016044ca588d9c822719f403b82d101fa47c4005817902262e4465795f10cfe32d2089c113280207346b64113806235d46b58111a71a12a2005c67d05a203f41f7800b004a01dc08893b723e2048404280e10062044c38f8d46822703f48f893b70242038404290cd03f20bec089821f239e0ad43ea87ed207e4f5a089c0fd23e205e46128f0b264a363c11288b91e2d044607e90cd03f201dc1bb8113010a013c0888cdf2c9a33ca088c1110e42399a089c0fd219a07e403b802507de301c042803102261c8c0308591071610f43908cd101c21192089c085004a301c1f78113199e3394070822682270ddc0889245264a17048354111810a013c1fa903503a23cd49c087c90f8e4604128817502e21f8440290270226044426e86d10b72225c44e8861105a09840ca80990d6a15e2005c2d101fa0fbc0058023276e47c403b919f024207e4a588d151dbe473c80c86ce801701dc0058085009e1144340cedf0dea3452228c4510cd3399c0e68cde88a300c4b26938d095233ca005c077010a013c0bc82d101fa114400586692c9a52c4669466999e2) (ReplayFast.packedGroup 6 0x3a6a2f8c02518ea31cc30882150df2172c8cb8e2f1b621d5c1ff8fc289530ab4022800b09521b441c685f08da30184a008ef689530ab401286d107d2011402f800b1e6212a438f808707961f247f3471f8df201fa254c0330802002c72f84a926fd1b4632282ac88f7002c6bc88ad1de90ab6022800b055a3f1423d8e9b0e3e002c15686d11f8911ee00582ad08f63f12156c0450c22002c1568f77088a0de4421902720261fc47e642ad808a00cc005847b0f0239fc33d8f7d055a3dd480988570256412a3c0c045006646fa3afcbd726fd1c7e043820703a63bca368c00b053a1b4237ed4011dad11ee10983f10c2218e42c5859d256a47c4022840100be002c37e8c7308f63f0c03f80ef03b24a746d846fda3e20364109804500be0e3438f83b100fe1bf4124824115be2ce49af90908e3f47c4011804500be002c03f86f901de021c0fe8ed725ca35e2022c61d008906c6475935f03611bf6552816116991a0ea158682852707f414946e19dea3bcc76b8c351be51a5e252856508720082341c697094a1a3c2d445b7905201aa26ec33500b90f2e3f088050df9074e0e9803308024dfc3ea87d7100a214ca9b8f2c852700cc200937f153e1f5c42985dd09b901ae9088658808b01ac149800b1a5e34e46a3807d03b200c402287cd21fe1f243f0800b1a5e3324074867b1a9e02fc9228529296e56ec04f8d412746048465883430a7e03d409e429380d616dc149807d0b6e0f2c3418061006200941f88611081a0c0c1c69303090e4c241b686e10ebe08546578d030dc633c21e5c5b70d06078c01283f10c221034181838d2606121c98486e1042a1d7c08183cb06da336467f8ced0f0232aa1e5c68307e218442068303090e0db438f81d3079632ec65c810b0f0300c437143cb87962a4c2138529152d1d7e1f883030e4712840b3933726aa55a238fccb719a203a4018875f00851b86206861126120fc4ae690cd256a58bc93481670db2509c081468384261a0a149c06b0b6e01f41494687aad2068618681a10e910a4e03582931a6e344c4388cc685270e34149806b0b6e1c8c1f88781042a1a1c7988cd91a1e46b467687c9100a441a343c71f03c60e343c581d30dc203ac3c7879307fa1a1c673817300623cec02146878ae21a1a3c9c8711a211e3e1ab810307662a4a3c5c87119a51e0603585b7071a1c8c149806b0b6e078cae683f1256a1b042d4855b0c220e34b1785690f02074c57185db0f161e6c572478b8cf601ac2db95cd0ad21a1c68c47818d0e334a391c2130e451c7e65e8cb917ea32da370ccf917ea33922dbc00b1a5234b41f886110062076438f917b004a1f243f0880500fe1be404386fd19ae084caff42e98a5203a43708bd305d2106a0b3c5b7060501ae035829300f2059a174c85d0ff9059e0058fd51f8e45ec3e690ff02ce04849d480771c69059e0058fd522f61f243f08881071a059c7508ef9100a3f54ab3950a82cf0fac61695bb1b6d057e04383dd163d01ae1498079071a059c174815f00ee0fc41b781e30c223cc40358755a66e2ee4ab446cf81da3f0a353ca990bbe2a6a035c38d0d4e106430893090016021c01283f106de166c318962d04e22ab402b806b0bb21d52035c06b0b6d1a9e20c861126120fc41b790cd0c7201dc08185b705065624414806d0cb10ba60b3802507e2184420c800b06da0e3410a829d0b96057c17493090c724ad42b4962d0db20c343b69269183656242fb8bc900a200a40e98d6685d3002c1b680611dee36d40e8803100a205ccac8416787e20dbc308841900160e3435380870d9e0ec40f187810f160ba479888bd00ee015c54985d9094644cc57d82d305b20b7c5808af5162e0a7c0b3478b9f8a3ddc03b86aa85d3078c1f88f3105d218c418687490d722e0a367c3f106de184420c821300ee18e495a82590b3a0c34367874885d3078c58b807703c6021c1b1805715260ba458047838aca008421c808c8d4f0fc4308838d042a0ec43c0863907e2085412c829d0c2210641c69309256a58b436c86a7061a1db23c0c1e31e622b7a3bbc3570eda049c83f8763802a033a3afc34709ff13fc3e64755953a2a3c16d8a8c8e0307f41038e5e8d6b07f477946af83fa3b5a356c27705060794a8946a786de004cb12429383f2002c1c682930eaa1a9c35a8d471a72337c35790cd0d5a1f2407a87e12b7632c235ac61107d207e48668025232e1d7c20695cd00fa0c0c98492b52c5e1b642c48701260611ec35194270d691d7e66b807f040e1be404346a78d4e002c03c94be8d4f07e400590cd01b201dc03c875f040e07ec0438ef31dee37cc14e917b0d4e3bf23afc00b1cbe3a6c0308ddf03fa45ec04387cd053a43fc5e98ea48eaf0fa48f28649093649a4351868d266d1d5614987550eae34546a393310d0d1d5e00580310e3e07e4ae685691e6200c43ab8cd303f6339a3abd27906f51d5603c803100163cc43aa8e9b03f63bca3aac0450f9221148678e7f03f63b5a354cbf519d50a4e0fc800b0d520a4c3ab86831a8e34e4866807d01b245ec0f587cd21fe1d523abc07f0e0619a2149c07905251d56123809e852700c4005836d071a0fac0af8ef91f8e01440fe8043010e1f243e38c2d0fda36dc0428d5283630a4c0d846a9806207e4005838d0d521c7c03e87231a2a33244388d388e47)) (q (ReplayFast.packedGroup 6 0x64c2b386c10c7607e441c86328acf0fc490a84a308221844984861d02f2128417190970486357c8f042e38c3a05e412181930822184498483f1242a127cab492a903f20b8c0bf91e10e62480c2b386338cfa3c940768f808acf20e42b8845f01da433c6ae8d0285c71844ab480d907e2485424f84110c3a05e403b80cf0e621b1441d855103c619f41b181d108be03a41a88e0915ee0b8c58342438822184498483f10e4648520c9c4110c224c241f892150942128c24f84870c3a05e40c9863928a215a484b86c10e2247842ad86590432357c121883310720e441038cfe832718740bc81f90326159c2b48633107219f468994011db9159e0c984110c224c241f89215093e18740bc956902fe478439886c32406078c02b867d08be155c0e8844f152905fe20885c50ace05fc035419387e2485424f84110c3a05e4308807700ae064c31880cf0e6215443ce883ba3ea16fc11591a32bf51e760f1845f06a23cc454b40cf88224c24251874923c222f42e28567111a196400d8071019d064e1f8921503f2184430e81792ad215a431988390f3a127c2b4883910764cf443388050326075c73d87ea83273c940c98edc907719f47c448399e624a22121c611261218740bc81670942478484b855b0cb2086441c83fb005601943ea87d721fa1f2c8258f8904863e0241ccd0f1a22359412148338e221bd21dfd0cf077e07ba319c4110c224c242c785830c6620b68f09214899758dc5e48bcb099636d2415c5c50ca9208e5948779165520363f295ba8feb10148c043138c224c241f6830306264c640ad47f387f64ba479f926c833b067493647f180561fae0ce904a8da3335c3688e9c8fb30bdc76b41b58ae206d484a47d18ff61fe43f6901f15011f062b090b9236d1efe0738b9c8f7b098c0738aae8f5b14a443147ab8f5639b40fe8e5c8f57081c0fd8ec48e4b18441a684110d0618d439286978d2e129421a92f4857b42548d382bc8f5319fc6a547a58cfa155a3d1c6bb0de11e7633e8f808daf19f463646938cf23a622f8c67f0b9f19f47dd45c18cf63e92255c67d1a4109fe308930907d247dc934827e88d70fdc1fd8d1e878b219c87e84aa878707f407283c327b220ca156c2b515b509fe24d85c12ae9044607288a681e71844079849904fe04447a0413380a204ca149c3ed09320dba13fc3ed01e612642f88634826705cc15a82010dc602141e241138a46516a022c00b0c220ab48f8920507e2084c01180d9008a4ed499780fd06122ff4043825902662f2c6d9810b1b76044c2919631195104ce156825923e2481402280fd0046084c9978bfd06c6002c0af861107e20c249da8293010e1b6c148827f05161a2434986d717ca31f4099826d231e04245688acb05ae2b4a149c2ad23e2481402280fd0046084c9978bfd06c6002c0af80870c220fc418493b50526044c2358cc082270dbc9b6811288d734ac098866902122b2a149c05f0262002c1499271020e1f6456590ff03fa173c77a4293801638cc1498df2855b0ab4235438d8c92425c82042ad80160fb4156838d09320d5c1b787a319ad1cf61f682710d961cf426d438d855a0fb4005861106120e346008cd71d3a35c42d1806100ee377c8bd80910f910e36156861107da0c243d180770f3a0e323d1c00b1a560b4601882d08f430ad40f1879a8f3b0fb43a1821525690e361c6800b00fe074404382070f3a2f2c5e4810b04d6061407381e307622a4c02b8ade8f3b002c1f6807f010e00c40e8879d06de121c1b686e28f3b35e404280e104c6011a3cdc3b115f51e661a782968ccb147406442ad87da002c1568357248a19923cbc6991ebe022c90d42ad8c220fb4184800b055a199637d8e9c855b0ab433246d18e021b420dad04503691e4e04092988b9f37cc2e78efc8da31b446b8478f842a4f0a368c2f71cbd1996019800b1ae219946bc42a9821e0aa22f8c73d0e56543c7a042ad80660ab22bcc56902b5132e2da815b0cf636ea254c0b308ed11ee2f78a6488d70114005846b08f6481474d94011de50f6632483d888f711ac02284a90be215e4265940108f5132e1f880450c22002c20a864926120c0c3c5849b189e365484b86391dae085426580868be301149028611001639fc2f886d123c915e602284a907e2481400583570be20ee4077878f1dae08a410a85788f1f00cc3c0d02103dd12a690284a8896b03ec04344a9a2ca00cc200800b219e210caf78e5e88d70114308800b08d634a490283f106de3a6c3c58f73206a07443e48805108a47e41f886391de607e410a8173295a021a235c00b095212d4235878f19ae1e04654478f87e20114308800b06da0dbc368878b1b2a00c4027808503a21e3c3e480408f1f466c76b46d1801639fc2f8849b0da11e2e2c8933708621b423c0c1d10eaf0214a67914d009512d6254800b07e20d5c25a80770ead12d61f88357001612d43abd2451a5512d61f88357008a1844005836d08320dbc98484870942128c23585f10da2313c7ba803103a2425cab486391dae1c440fc8e1302e60144074851700821f2487e8805096a52cc8cd46d18b222bc49aa93368be3002c9228e9c8953481402242ada9d6470214dc0e5056a045414d41d387d24102022c00b09523f141568045006610040058ef326fe1f543f686110be2021c35a81d30c86) (q (ReplayFast.packedGroup 6 0x854022819d004a1be42a8835103c6074457081fb0cfa3baa0cec18b005a0a7410a83f1008a18441d881e303a20e6403b82f104c2067468543998aa20d44587418b805a0a741f8921504ba078c0c580250df2154422f80250df20a7410a81d106a243349a48a1a831700b414e83f1242a097422f802d053a0fc490a825d042a18440c580770f4a09868e186390ad24ef433f8d44831700b414e83f1242a09742a8818a84bb104430885bf23a9062e14e835107e2485410a861103c609747988ae103f6062c34180f52b6637ba0c5c21515c207ec1f8863d164a062c57b93e9160e3b8c1a78dee84bb0a741a882150c22074433e8ae103f609742b493bd1e11097610a803d87e218e2016c61d02f209741f88611082a0c0c24d8649005a00f402282612612425cab486a50e620cd614d94010cfe3bc214dc67f1a4d098601e804504c2011401e802d0955098633e825fa8023baa12ec02d007a011412f825d04c20114308829b0b222bc499b8711087a0adc1e2933c8537011414d819d056d0bbe0fc8ed502e6087c96542b785de3ba214dcd0b2876347a12ec25d04c33474a008ee684bb0974235826105e212ac01587eb053636a212ec2b708d607540fc826104ba15a4255802b03a23d5c9bf42f18cfa3ec212ed337087a0974177d4011a3d0ade13094011a162fd4690426199d23bac3f88ee884bf3cbc3f98cfa805b0fc41b7861104be1e2c12f802d007a18740bc80450cfa31b4934927e84bf0fc40168045007a18740bc87ab0c22074412f8f671dce4a245fa85691f5255a435287310cfe3eba12fc1d1008a00f430e81790f5600b412f83f106de126c3248487083218441309309212e55a438886ed01d60d1c296913a84c3078c1d88adf00ee015c0b580eb1525097e1f883570c3a05e43088f2f1e3a3b146c381d102e62fd493d8f330ad255a4352873129f206ca0d2c61d02f20fc403b816704c205aa016c02d007a01140d282ef056e097a177c3f106de18443c542b78dda19f46d48eeb0a423ec2137ca8f00ae2b6a12fc3f106de18443c5867d1e6506960168045007a1eac1f8836f0c22074413781a50cfa1e2c7d441a580ee05ac1f8836f0946121c20c861101d6097c1148af104fe1c440d2425f8c3a05e41f886110cfa4c247d8816704bd09be03b816b07e2106430e8179008a18447978561185e059c99b843d01d218fa130c0eb04bf09bc99b402d84c2011401e8335005a36947738fa7005f1484376402d8c22011401e83f106de1eac1308335090e1bb40168f691daa14846c9402d8a5a03ac1a381d125124b7c2b485770ad6110cab48711096e220c43f904f106e1f2c43582f105de07bc5ba825f005a00bc6d38ee918d20ada19acf2f1e3a15849958d8684c300f403b816b07e20dbc25084a3008a18740bc87ab090e10643088261261209fc84b90412ad21c4419a81d1068e06947d38b750cfe21b47d788210e62092c22591e0834b0d1c075852d096e220c44288212256092c88e8219020a069402b8762866b3cbc7ae8f1c84c300f403b816b07e20dbc25180450f5618440f183b1066a07441a3826115be2c0445e80572c1a53c45498af505b22bea19acf2f1e3a1f0479941c387e2485420886110385064e1f892150942128c20886110b7e4c248ea9097032655a213fcaad27b644ca0c9c73102fe4782067c611117a44fa050c3f1242a1284251944f082218448fa85bf212e08ac95495692bf644cc02b877707e2485402b86110c621cc4067403d807a104430e81790142029e012827e8143064c053803d07e24854208861d02f2184412980a10386078c1db8f3128862c5457d867d08be4bf4295877b161e0cd458c40a18822184498483f1242a126c32480a10ec219540e285c5045a1a8c19887310f621aecab441a18fc654aa049c823160d00f61f88193014e024c0128611242a10443aa859b23a6078c0d0803d00d60e64307934c834310442b38707061a19540e2865b24c608b41af82790662401c37883810f62152c0e88b1a8127029c0c983f1242a104430881c308221844053819307e248540f186832ad24aa418681a1094a1cc421a843104e24bd403584af0ace015c1cc8f3115262bd40498b0a895f00341db9006838747d42df8687038601aa053c4110c3a05e4257802504fe12bc1f89215032600e4012856708220c34383868b0d0e18440e295690aca1e0c13e80a7016601dc88a83810a9a55ca2b3c4110d2d12be1f89215032600e4343861d02f21844257807728f6004c27782c30b72159c0fc8f312a7a2cc42b89288895f0fc490a80390d0e1a0c257805525511a1e20885bf2bf60e8c3838d5a8b7318e484394508acf078c79881f906c6159c2b4928900ae0d8c5478a910cfa2edc97e4567aad21d2435c80570d4e2a3c5488a9b0f2a4bf2277c3f1242a104430887612bf617141ec87312ad21aec3d784ef2b7d12be01c83f1242a104430886830e4a1a1a0eac1d521990b8e07692e0832718740bc82430822184498483f1242a1284251819305c615a484b81e30ace1c8c36086c70c7607e441c8f31095e16e468744af876e2c5c2578b0a8e47159c1f8921508221844984861d02f20b8c8f0855b07e2485424f84110c2212840358633851a11cc97a456787e2485425184110c224c2430e817909420b8c84b85690486) (ReplayFast.packedGroup 6 0x1044308802f0b7e57ec8468111042a0a74820825d2b4613742c782f109363afc22d96390bea2992088c02f07e2485408886870072070a088c4110c2216fc84683f1242a127c2508193014f0a141418c4680df07ec796402f805a3cc4037802f1d3601840538cd70e3e00ac0128110814f00b414e8ea51d3601dc6ef80e922ba2f4a017c06f005a00bc38f8025014d00be037829d1e62078c01c8077005e56241308551017e146c50d402f805a0bbc0378077053a085479881e3005e513c10a83f1242a192424d94330b8a1a8c39f9450814f029ca008ed71ea63bda053c1b51a1900be2a886e103f62b8401785371ef901be016806f1d36021c79881e307e248540538d7101ca35c40438e5f04a61c040c8c2b504dd04468df8e7e814f00b403783f1242a127c74e80a719ae10140158e9b0c3a17dc72f82430ebe39fa053c02d00de0fc490a8e9b0c3a17dc04380771bbe03ac121849f1d3a3a6c03b8ddf0a2e121c9708e7e80df029c03781a51e62078c1f892150822094c0888649093618446828025005a021c1f895b103a607e40d393070f922014a5783cb1de504461f89215034a094c053806f005a3cc40f182550ad2021c12b825f260e1f243f688050222098c0c8425f810e32a467586690559095e0fc81a7260e46143e487ed022109566aa8157266d069e02b81a6822300140b98ef31af2044477a41a79a5232a490e8cea819f2b7c58082e115e9029e016825f00df069403780392b1200b479881e3019e01dc05381030bb20952067c02500ee00e41f89215082200b42b3854d0e0e0c3406781a680df01dc01682ef034a021c79881e3020601bc2ec80a704ab057c1b18a90834b3cc40f181a5056e07540fc83f1242a127c01680870486095412b8281050656a4ac48ba1183631e41168029080a2a7c57582cf15d10bbe30e923118fe2fd460d42b7805a069412fc0871e62097a14dc02b080a4c1c3e9806484bf097c37e8d0c84bf06d498387c9100a21148678fc51de61ad488341b58d5234b20d2c3f1242a00b40438039034a562412141a782be0d8c28d8b06834b01dc24f8f3100dd03ce13180a5829e550c0c6406f80de1b840178f731c2603ac28b8347233900be5fa802e80df3dd47e181b51f9900be3558fc4805b0114308861d02f200b4196802f014a168c3c781a51d223354736806f1ade39743d582f680df0694022802f005a029430e81790b4633545ff86110f1e01bc73e8d5d0b620dec2b480f32ad10696308802d014a1e3c0178045034a1eac30e81790b460cb4235825f0b22056c15b81a70535097e196846b056e07440d38d0b053615e494441a783a250048c081151aed0696022802f005a02940d2806f8c2200b4052878f0c3a05e42c88af100de138c07941a581ee0cb430e81790b4611ac308878f056e07440d28d0b1e3a00ac9ba918105de05ac08290d325cd069630e81790b4603dc24c85b11e4e0cd2052c0a5005a18443c78045005e069433e825f1a41069633e83f106de00b41498253008a00bc0f1861d02f231b47998eeb1b5209ac15a81d10f3500be016832d0c3a05e41f886110822485424a802f04ba4c24195815a831707f417b402f814a00b4308878f0cfa0fc490a8611005a505c30e8179005e094c2088d0503c6125424b832d031607440d286b1004a16d4524815b098e069a0c5c377005a07440f18611282e0fc490a825306a24a242b4815b076e062a0d3c38d19e235fc0d38f08871b0744a008d3f195e352c28f82b515f9062e0e8818b15f5069668194011d9900be1f892150c2200b4a27861d02f2125424b802f004a16d452484c12ad100be33e802f07e24854308802d282e094c0f181d103490d4610381fb1d99069603b8363034a38246fc810b1ca20ad41a48af8834b0f7457c818b8cfe4bf2017c02d0cfa1844a0b832d005e3c947c48edd1b36148403b8e18805f2ff40fc815b0ad220e2016c61d02f20fc4022802d005e08540c58e8f034a018482082f1045215a474893bd1cf9069614e8692831700bc14e82150c3a05e41f8921503160bc412e40a181d20af2017c02d0c3a05e41f880450c2202847478bff1cda062c0178cd5034a3a4420a83570c920c0c6b7849b1cba425c10f82b52ad20f0c35287311d31069601583fb06a24cf2017cbff0c3a05e41f8861106de00bc324849b212e55a435287310cfe3a62017ce5d08323a3c73686111d2206940178d6e834b39b45ff8077034a05ac7ae8e7c86a3219480f937f1cb906763869132814318740bc83f1033a0d5c0c580a10385074e2da81d2814f104405384ee833b18740bc818b032702840c981c281430fc490a803901421a1a0c5c0a5005b067430e8179005a08540c582f1053a01142f8419d8c3a05e4016818b04c208540ce82f187e2184420a830309364c241c6426187e2184420a83030936192410a8025232e1c7ca2785b517890676016829d08be00b414e819d0cfa155c8678d5d0f510676016818b07e2184420a83030936192410a861d02f2513ca1985c50d461cfc31d418b805a0a7410a83f1008a062c0ce8fa71f5e0fdc28f86791f5208a482093291ecd06760c5802d053a08541f88045033a08a4820856904c20adc9de867f1ee1098610a83f120820a74308841906de01dc8ea855106a204fc2f581d1161d06760c5802d053a)))) (q (q (ReplayFast.packedGroup 6 0x528c0f042e187a6475216fc52908350b5e028919a85a7125417540bd8db602f200fcd8b003d0b0e2078360854f0fbc2f4428f8b1610aa145c58314f5095e01393fa83cb36341aa41bd87b64c7a0dbc3a70709066602686088327149446a413fab260ab2022c28f008900b60169205003d033e2358f9d080a346a022c28b045a06da00fc611005a190c016861104b601140c9813f05be0b9c067865f0e721cdc0168611037a007a09fc19305be0b9c067879f0c221064016962d04b5007e01186310ad20ec416982a7003d033e308802d04b61874022819305ee0b9c16f87390e6e00b430881bd019e04fc0f282e1054e47c4308841900ee196412b806d0331095e2c5825702050a9e8f8859f076223ac03f937102ba33720f2c713019f18440c982df037a0114173802d004618c42cf85690e721cdc06784192c5a0ec4169898d003d033e016804503260b9c16f87370e7218440de91f1004618c42cf856907620b4c03f801f01de47a482e81a90ac6033c161417b854e079200fc01f04f605ec903423795de08dc583425b87e2487a067c25b019e17745b882d716d50bde0bc8c64839b073422b42f182d63882177c61107e20f62173c02d042609aa16fc04503260b7c33d867f1f3d0b8636b8c6681270b9c170809285cf2d645a7877916ad0b86577823685bf173c7d242d39f3e3ea47d893bd1ed50b2e2388a648587021c7978561277a3c7215bd077235200ba0c9c02d240a064a156c67302ed064e01682ad0426064c308920a855b00b42ce819307820ab41458281068a560a156c02d0b3a064c1e082ad056e09641a242b7ab06064a156c4110c220a3ca27822d261d0a7e24a845c807b184401e42938526344470b81071b310a4e1548cbd02123292135c3f12569098624d9622832700b40c9821107e2184431c802d032608441f884110c22167c130872d00461ab4984937d242a10d4adf826a84df09245a7426b805a008c38f426187e200b40c982112569097e83b90ad0021070e4758472832700b4308821307e248548f8826101de01dc20880230c3a097c2cf81c30b3a064c31d830d26fa10e48648431086a05749b88a65131a196c11682790de10986016825f0b3a0fc48f883c104b201fca27882d0205097e1f8880f005909760fe8d831dfa1bcc783425b969a2cfc1678b4684af022c12d875d03210956007947e84872d245a082cf169d08a65e0802083a7074c5b98b6105be2db20f0caad27b60b0a0e9cac5156a0b6c55841c382f248c45e4808725ca31ca0dacafd160e2c9c18f8b28834f049c83f41a58db651220c9c411289e34120c8c1e1221e1ec20c2c5e10bbe2c9a09cd429027214040e24177838a08b432d40f3885e0e8a065c0870f6e180a063c7610a821ed2053c6a70bca1784563402f805e2d0c1738b6705ae2dba02dcb7d17021df43c38b7e805f0d0c5b18b42805b184402d878f008a00bc0168c6718ca016c05381850195029e0168045005e3a3405380f31a35029e0168045005e3a347cf81d7010e016c6338c6507e20a4c1b7826b1b46094c3d08ee480b700b4022802f18ca0fc47cd805b014e085414e9041256a08a41788fa50ad21c447b28f9d0a2a4d8a053c045005e00b406380a681e7500477240cb805e00b402280a7814e3b92063c02d010e00bc0228f9b1d1a1c0477281d102e6031c6d182b504c605dc44840c7805a021c022802f1d1a319438083f106de016c7cd8c670c220c1403b84a309423e747109097068e55a4388826307ad016e017802d008a3e7c02d8045005e00b414e85c080b700b4022802f1f363b9402d80a79a3600b4022802f28023a3202dc02d010e01140178e8d1dca08047cf81d707e20dbc0f1805b1b46094c072819080b700b4022802f07e20dbc0438e8d040205cc7cf81d7093e01dc7ce8e2101d60d1c28b80f2805f0fc43088411242a00bc196849500b616fcafd908d014e0c4a02dc02f07e2485424b8611282e016c10a81010e865474061c0c30596030c13c832f20de0c72061c31b06320a7c837405b805a021c0178611282e0cb402d80c30da200bc308805b0186505c0168087019600bc308805b01860fc490a941704a600b4043807f005a00bc79881e307e2485424a8497065a03f454780c70995030e012802d010e00bc79881e307e2485424a84970c22505ca27807717be16d4129815b266e057c1b1842d08aa09c482f405b805a00bc3089417065a0fc490a805b04a6030c7988cd71cbe3a74088c21f0535030e06181108197038406540c3810e3cc40f183b701962bec15a80c319d61fd477a4111810e3cc40f1807f01fa2a3c06580c7856a33ac0638ef4819735e4a008ca880b700b4043802f1e62078c308941707e24854129805b1cbe35c438082b515b6015c5f3405b87e24854308802f282e094c01680871e62078c02d8bfd0e022b6c06582d305b20b7c56e8ad927d22b9a065ca8901fa057c1b18adc80b70fc490a8611005e505c129802d010e3cc40f1848703f2032c02d86910d3e31fc5e48c1b0b5215c415a8afe8197021c6ca8ed70e1e05cc131808501c2063498d80ca80b70fc490a8611005e505c129802d010e3cc40f18111005e1844a0b8f3103c60edc01c85c926e6445454981811782016c0104111876e513c20883f10c224dcc57d91dd05be2c5a017c3f1242a) (q (ReplayFast.packedGroup 6 0x38cc064843d05ba114c22a81ed0932461c6da42dd9c6614742a68fc51dee07fc71980bf06c10326719851d190231fc10d83eb266e15a417e82dd07264edc2c68087068a3bdc06481ed05a636d217ece330a3a15347e280bf22b50b76798806100961f3ca3c8ef684370ed49a6843d0ce238cc10d8f9e84bb34b40a0c8991ded033e0bf83eb019e0e9c35b934d02820bdc12e80fd08a6198c6448c871fbe06de2a381b705fa07ca12ec2eb05ba097401588990cc63bea16ec6631f910b4603f81718d7e0e9c2e14141874e1adc2c283eb0d7e00942e1807e819f05fc0a0817100ee491468d80cf1d6e3b920b8c3eb0b322cec21e8171276e021c18f851d2509086e401846710aa217c132417187d62cec8ed854d04363e6c2888170816f0d1c05b417185e202fc0b8421b87d62cec21e84670435099628e848284370ff41b682650912144410d417186aa41920a0c17f02e20e141b780fd219a07e416e807705a23e946328c671a36033c01586631f4605047728da30c1605cc10f93ac870b0e1413282d100ee3b9468d8369805622620b8c17f06de0da40e883eb017e0c7c1c6937500961f243e68805207e43fc0b89337087a491428e8fa518ca319c68d94b7230e021c6d1873b29ca3b944558fa30832131a0cac0e7255505d681f817305ae1e4c96e4171841217542b485eb0bea17e40c78195143e28840b881751866198c44d438d804a49146328c6700fe05b43318fa2870b3a3474d836d07fa200c24488512476397a1b4c54d04ca02fc18f851106d20dbe9228e8c86d308241b0ca2f06ab015c07489f486a307e410584b521990cd607491b9110621fc40587e320d10c5e1598316863f49141784265a48a3e6a12ec6631a6102e6aee80b884372e1c4da861e82ff086c0bf825d0cfa3fd20bfc335063e099410d800b04ba3fe46418c951f663e2c2a380491a8203f41f78d5d0cda0de41bd8ff7087a15a420892c709ae4a8c24a873302fe0dd21a5c21920150cd618f83e704ca086c005825d1ff2320c64a8fb30a8e06dc1d380fd258e1adc26c84530e4e07ca18fc265043609747f1831f1f160124a068d40863f3f8c1f580771a82002c7d986bf0fe63aca189c20b0ac10bde1d385bf0822399413942eb804a0e9c5ef86b7269a44542c282e78b4e02f214cca87246d099603f80490436099433b8f8a84cb086c00586771f66097e1f58413074e00e41d085bd0d7e00942e1425d8cee086e10d8f7500924fdc695421b84ba3f4c7e7821b04ca01dc695802b04be0a648ff8fd08533158407e90cd00ee34ac16e8c7d18f23f3c0a08db31dea085c15a955f0e123e72132cfcf04ca00941f38c7d18f201fc53880631d3a08240e88c7d18f229c47ce8ef506da00c48d6805102e61f243e387b9100a40fc040954125ba15a41599337085a021494b8db2843709747e7821b04be0a6474e8fcf1f860fac35f8f9d0062166459d843d0ac21c7403b8d2b08023f0c367804322221f2408290fd0fc212e404b8487288a0af60408368853301dc37d8d2a84bf1c0c03b8e9d1dea34ac46186631f3a097c7e8409b8136087692984b884373f0c718821b0ac21c741a380eb05323a7415e821d04c90af67e18e31068e03ac14c8e9d03a234ac27f930685330fac2cc8b3b087a14a46d5421d94e23e7401880eb068e13fc0f7421b80fe087474e821b04c908767188fc30b32083c2a680bf0a52419210dcfc303a2082471885d518ee31ec5388f9d006207bc3e487cf0f9a14a4402903f10be3bd40b9860b28f245bc0c68569043a086c99b843d09061214234829924ce30ca137d4790f9e46b2132c6631fa1097e63e8c790b7e1044ad383a70b9201aa12ecfcf0ce23f320ccc7dd033106d63a68b090b420e2a0a5ce9704c63cda089c59b0c69023e0da808f0ee600b433f825f0226052c043836307ba097424c80f723e21cf433587bd1d45049e07b849907da434c03f874f024e01cc183425d810e00b433585231b72521c1ff414b8ee60972089c25f0a4619fc0478773005a1544132808706960d8c13780eb0e3244145bc83f110f62214845902722562dec5bb87530d721d2418683f3029634c42098fa3071e13a4089426f8cd63f22132c67f04be023c016826f0ee615443358523005a3f241a78489005a32241f8821501d2519415e887b0ad2407431b863907fe1cfc6dc80f504ca537c55e426f8cd63dea12fc67f011e00b43358e3684bb154c1f68eb8836b19fc0da408f80ee023a121c26309221b8c15a80e1206206843f741b5805a19ac7e8408f8cd619fc3b9802d190e023c751802d1a6200ac3c08efa82bb087c78640f18cfe19ec0da408f811e0fc48f89371042619440b080ef01fa417412f81b301e2164c8e5830d262e146c12e824281e3023c8f880fd0ca2423c109826f29fa097c0d980ef02ba03649b880f104ba0ade8338a2e84df475cb0086ff232103c6388802d01e215a4b258fcb1efa58ac7e9425f8ca2023c8f883f1005a03f4847816104264dc48458b770daa1ae49068593102d08de3168302836b19ac7eb40f18d72097a065c0f101a5023e047809384264d72047c08f01fa47c2047c651027600b430e83f123e24dc410994190c7605840778637294616741188093019600bc047851b036a08dc137409390620adc0d99525012506760ce830283c3) (ReplayFast.packedGroup 6 0x386c0a88e0f1b3905467bc800b1eda4edc743873b094e0a9c9fa843d0cda19f47ca8f8f082216fc0e89375009634543e6803910be0e8c231826481ff129c15392c5033e03fc35e829e828305fc031801d00a203747bc812102a2386c0a08d9d0a423b7a0a0cf7900163db43368f95028201fa0a8c12102a2367476f818b272905461428f9681bb19dc06e414189320fbc20980f728de069c18388352926445206ec17f00c6007402880dd00fe3df40a893b71cfe05040e881ed1dae53749228f65057e0864025881129090afe20c80390b7e2b3c1d18657068252020f6c73b02020fbca3794e527ea49147b2841329ba16fc1d184f52ab10546709807f010e05446ca86651dad05467098087068e314458883ef093251bc07b867129ba3ddc20c81a706060c1c007801b011602248cf9127017e085c399859714aa00dc0d594d481bb19dc00e805100c605fc7be80771a1a054406e8d0d02a236542e887d70f9600ac9db81ef1cfd03766ca808704161f62067c0f709320fbc95281ed09b1014602884e702fd01460288168819b147406e4091a66a02443ea405182fe01240288d2f003a03f415f8db70ba21f5c3e5830f276e008c0678087233e3be40fc80cc861f34bc01581ef1d410afe028801d00c63f740a8c3ef093203fc142405180a205a206ec405092203743e8947c819315d4a4b837c80d753c40a84051809201449fb8d3280a30324024836b003a018c0bf854727ee530c66b83ef01fa4edc0438ceb050a01443058ca909220afc68d806b1a62100c889878c80d7161c2df8411061e0d3403584950c650c3e5d18ba125460d4c217944b07450afe1fe8858850b03f41f7854709324a94a0a81ed8e6614c201fc285050600fc18740c9809200740bf80c91a66572c7ec40c98092151c06484052b9600ac77b8a4f1426121c3ea833b258d03263388d2c803b018c0bf801d01923e0c7bc83f703da345403b8e1b25d221a443787cb2256012c12480e9013d07b67bc8f8307ee4e9c97440c9803a05fc06484e71f8d06666ae9014819305fc273817f0092007469784050056033c5eb8064803b19dc00e40338822527a00ec06302fe007401980c900ee3b5c0ff8e131ee6145c2a680b7010e083c9d240c98066018c00e8f7302fe39fc0a081d11dae014430580c91eca537401c84190b7e0e8c231804b18761f32064c4eb2ca500ce031801d1ee605fc686802b11323b5a00ec01d00924fdc694401d82d205fc2448049006600746998ceb0c1607fc3388d2d0192346c86784450a22212c42192df26ca206492b80d90e221c746988087041e0d648048319079e0acc941900a8193182c028937a803b05fc244836b080a07b400e82bf0056066477d90cf1086407c26680c900c90afe20284890c1607fc10f8c430006226200ec03302fe00ac44c8ee5057e021c38e801c857f12240cc802b11323bec07d900907920f3c629419986d606648e341ed82fe0124ae582be806701240198cd703a20824a488cea806705fc019802b077d00ce1b48e5e803b3b94019804d07fa404c00e920125f505c621a843701a905063388f768193181c1a5406382e205040bf80c907ee07b400580631d2a074428c9166855f50047764063801631bc01283e719063bb43908d2300c6086e3368fbc83db05c40a0817f019207b40b5800b228a3eaa0f6c3f700163eac289842110ca407c03b8eed1426348a0dbc865030b407c5094171804a0fac0a08c830192086c0c283a70d6e16140b8807f074e1adc1f5934d08a60bdc07e866d200632640db41858436050464180c902fe0c5c33e8e77055e3ffc0128411192e14641f580bf1c1e37349da81ed03c63cc410b8185143507b6a0b861707d6104424c93b7072607b4af082d2862f01dc33e8d4705fb1c84788421b8282032410d83a7269a0bdc87482eb05a30b443368ebd0fe63532168cd391d564e047f7421b828205fc06483f7043619f41578fe9221a21a443787cb2256012c1248f31013e036407596170241086e0bf80c9028214641fb867d00ee10846a388650056086a12fc7f300c1086e80f937f1e21050633b80c8823b1a2434a40c9819205fc7ee814104363a8471a802507d60744922851d1f42047412f83a70d6e1614168425f87d638d475081d11faa012c3e690ff0f921fb49228fa126ea34bc20981e30a3a320c64280bf296e0ffc50d8667024236dc7ed81858e76131c9fa411d8a9a01fc209803904be3f540f18b0f143606145928381023a1c6c1d19075163506162b48185160a4cda10dce3504360fac35f8fd503b2147402587c90f9a1f8487f82fd29723f1a17ec449189252dc6db8c2d0241050606481411d4201dc69794011df105060bf80c90282086e9228fa082830fac35f8fd503b201dc697829b019f087c77c40c982fe033c06481410ce23b3c7ec82fd0e06021c1a883eb190231fc10d80fd00ee0e4c2a38d2d1dee1014015821f207203341598db5252e1264952843303d90bf69228f9e85bb00fc01042bf9f8a34b41b48ef682830324067817f0ce23f6403b8d2d080a00ac0a080fd219a085c77b8359033e1cec81c93cf062d050601581411f89086e7e28077043600ac696425d84c63a6a10dc07704b9067e2a3873b033d04763478ea88197047415f80ca8193033c0bf83eb043619c47678c7f1902))) (q (ReplayFast.packedGroup 6 0x112c23686e6817b01bc05e868100de054c20e802d088d054e037866d03a2107401681dd07e2345c77083fb00564c9c0fd8173153e1f54402903f031e06348b781f10ad2181c1678639042a3ca205ec06f017a15fc037841d005a018a05ec06f02f202f4743836900de074476f81fb082619fc3368f971f2a012c3b085bf0f92195432b903f0c0e548a05ec0bd00de107401693790cda3a2411481d122cd02f60378077083a00b4336850b1c3a0e448a28f84815302f401280a88273119433e825f02fd03fe2df84111d7e4c1423940a5802a20d48038033076d01be0cc806f083a05a433b806f083a012405284e71a810296037841d06ee19b405281e90092002c18f8d4d0a7a10445d7841d190619fc6a780ff1082076c3b092c508da04e2052c41d0092353405283fd083a012482c867f1a9d029620e80491a9a002c18f833b07fa123c20e8049175e320c33f84651a9e16fc3b085411c0e112c22285250dca55949b2406f883a00b4005806f0326054c05293b709c23a5c42681d126cd02960a9806f03260294005841d005a3cdca52816a82a701bc0c980a520e605aa052c00b083a00b433680a51e6e138403b8d5d1a49029620e802d01fa47c4005866d1d2e0744638861d02f2081c94485711f7257c40a9406f80de19b40528299202a1074016861d108e3574434831916ea350a14cc06f0cda064c07e91f1083a00b433f82990c3a05e420e802d0a8e4a3c34d856902a23cc4ae442999aa20506b2a8ec0814b01bc0c9861d02f21074016807f07da103c24983030c26110407e853d1e4e1e44871829880df064c30e817906ee01bc9db8101042a1d0c3c786372b2e184c363832b0b5101bea27866d032618740bc841d005a0ddc33f806f004647c403b8213276a02942c9935d2ab6096c9cc872b099e06cc216835a814b00e4209841d005a0edc0a0406f832619b433f861d02f21074016837700de39e476881b303a207ec1c892890ac215a41fb83be80df064c336867f0c3a05e420e802d06ee01bc1fb841f014a3b0413180771cae039c20d40a5805a0e4403b8eb51e1a39240e8820704c605cc0738347014901be336867f083a00b40378ec11e360744103817304c60634405949880df064c336867d0c3a05e420e802d077e15a41bd884b1016110c1958f3100c201bc789432b8072104ca27832b085e0ec21dfc73707da1f0c1ed8443087a0de442388690842143c21c84d887231cdca2783ed09f233f4613861300ae18dc1df86c70b510d6e7fd8f1b1cae14846eb4193883a00b41fc835b032619b438f802308060e447564403883a00b4201839183f61074016823b072233d20c9c35b0325100ea068ce086b70fe41ad866d080607e420e802d0cfe09147f9804b2a424d421fcc45707f219b42158215083a00b433f940d02a2354422f935087f3115c0c9c41d005a19b40c98d3b083a00b40cf93248327107401692d503260fe222fc41d005a15a42c9837b1aba2fac67044578cda0d6c201842b842a1074016867d0cfe3fac7f9873926a20c042b48beb1d59100e03b835b0cda107401692d507760fdc20f821508063d7488c92e10216036409486c886b7107401680770cda0d6c72094a51e990d6e03b866d25aa1074016841f1eba0eec1718e0c832703b40c941538cfe3f0209cc1390e661c9c215413989ae1ebc3d982ab02a503fe0ed842f0926151c20a90e30ec2210409181390e6603fa09cc42f20b21d8420a8c6b0f5e0d6c35e91270271112e20a846d0b7e4202221c73708861cdc80784d70f86143c994444387da10e42b4837b108e21a4210850f09a6015ca28443980ae18da21bc3ef01fa42ec6c7853d09261054871837307820ac2216c46d0f2110ae35191271055106e22694fa81bf182c06f44039eba39221fed43b1a810f061f783090c2e104407e8d8f0a7a42ec1a9837308da076a14cc46d06a502f627c8025007201dc1d386b7269a1f6c88a858508a6498c05e846f00421bfc38583c1011902aeac2827d051202ac14c43f382e6501402543d9804a2f0c207849325920e9c35b934d0b0a01fc30d80fd0a7a1bfcaa543d787ce222413983a7001a1b6c1c388b905ed0f2e15992828793539c5134175840605d21e2c64b07450f0e45191bb283d0f069a683eb01ee518cb058cfd252e13d400a8ac0877f104c01c832b08da0ec6a629114832f119c0cb4399959e0a34a44438f88aa114c92483290b121f0a1c6ca630c8e28e20d2c4db2aaa06941a242a98552206a1a8d0a117090b0603b835081bf037c247820505810e169af913686df20d423984a101a10da620e867f00390d868a28e4c82cf0fa42cd8166833b44cc385819c86ab1c543424167a41e059a1a8d14502d50d3658e93368697003c1c442c1858212b21a0d47124a6312219dccb3005a32c218fcd25005a348a18cccc9005a332a18bc3a70d6e16149a683eb04e60bdc32480bc861f34548f88cd285830ad492542bf9ad24b3c045825523da0b04ab74233840a08ca153ced31a290a7e3b9801c850b1f74a88426599e208846a442298a323e320f6c0210d3a06020cfc21f044a3c120bfc67d0cee3fa20bbc67d0cee3eda0a8c66d0cfa35220a0c39f272208a207fd12702ed0376042938480c719b433e8f9080a344b49d1401d82fe018c00e805101ba3e5c7bc814101fe) (q (ReplayFast.packedGroup 6 0x152e0fe8a228a8f19042a3866700c2074402585590f91151e333938100c114de20483a11cea00349ad45338a6a50e2298c28d0b9a4c120f4caed04922d6a0bfc5432a75045e29c960a80cb019408b93f31985045e032807d27e606da032c17f00ca07a408b452d8a7219841b9960a83d307a41d4840929c614ae9f9866b1999045e9f98cbf0a5632fc0f491170756045a295d24519891496330960b0d8641840bb4523a7b21f7a203c66308dd07a69f981e880cb05fc03e80fd00ca06bc259825d2be219ac0c9425d8cc60662032c02b080e010c3e3901f0a3201920bbc1770a09002e005825c8a43002c357451f80161c0228dc00b0d69057e005815e8a33002c479451580161c3a289c00b2b51142e00595288a03002ca5f44ff8016515227ec00b178d13be0058fda89d7002c7eb44e7801631fa272c00b1909021e005808689c7002c71b44e18016322a26ec00b183513360058c868997002c64644c38016322225ac00b17c912ce0058ba2895f002c7ea44ad80163a82255c00b1f41126e0058ef88923002c7e7448380163f72237c00b1c6911ae0058fc688d3002c639446580163f1222fc00b1f95115e0058fd28897002c718444780163de2221c00b1ec910e60058f72885b002c7ba442b80163df2210c00b1eed107e0058e12883b002c686441180163142201c00b1ef50ff60058fd087f7002c7e443f980163f7a1fbc00b1b690fce0058e3887db002c71743d7801636521e8c00b1af10f2e0058ca88783002c6db43bf801636e21d8c00b1ae10e660058bc88723002c6d8438f801636ea1bdc00b1b450da60058e3286c3002c7ec435b801632021a8c00b1de50cee0058ed68657002c77a431f80163bda18cc00b1df90bf60058df285cf002c67542d180163bea167c00b1f450b060058e8c855f002c7cd42a780163e9214cc00b1cfd09ce0058e9c84db002c75242658016377a12fc00b1cbd08a60058e9a844f002c75142258016300210dc00b180507c60058d3083d3002c66041c3801634b20e0c00b19ad06de0058d28835f002c5d04199801634ba0c9c00b1a6505fe0bf866727e6331a0c7c409004a00641d2935b2722114c059911708e505fe03e817e8317002c3338e3282ff002c33393f31a5905e6ad78019004a4d6c34682e682ef1dd4281416d8b2618a20b4c3ef093205a204dc263091e021404d416b8ca603e409483cb28c105a607b84d882b3106409481c11d8d055633a801c82a31424283849b02a1054e9b083a2801719dc0054151893a0d420a5c0fd086e363c85d90ef04ee0dcc0ac86f1018d04e6381807e815704ec03f40a9a29e012a037c273188a0f5a031c3ef0d7e00945ef80a88043169c22d861b08620c0a005c063015604e4037800b00423db46378179083a3bb43908d2309ca086a09cc06f001600840318f6d0156002c0bb800b1d2a10743368139055e0c7a09cc00b1d2a19b47de81d1004a31bc0bc807702da05ac776853303f619fc1b48fbf09f2076c259853b0bae185c3ad821715c102ae005802100c63eac336800b083a3bb4160831f07f606dc769406380de002c010841d005a018c3368f6f004a089c6038e971e6e052c0e8820707e63bba031c41d005a002c010866d1f5a130c0058021083a00b43368fad1d2e107400587f305820c7a019c49f0605008601980ab00c600840bc841d00fe04e473b8369008a114209cc0330156008420e806302f20f5c1ec8368815700cc1f580ab00c6008409c86bf0cfa0bf209cc3eb0d7e1192055c063004204e40198063004205e418b82d080c7107401680210066474c33e8151264a00de1328225043e3c4a010c02106d200cc01b806302f2513c0558393007222240108c0b08da076ca6940ab804200cc01b803900c62224209944f06d205e427c84931172185c99b925922a614eca694063806600dc01080632abe39da031c033006e00840bc80a91ced00de03b8033004200e401b88890cfa0d840bf403785d639da010c0390826513c0198179083a00b401b802523a600843c2859f23ae084c6aa868d017a0e8c21781c302a9008620e802d00ee00948e994770072104ca27815301560e8c41a80212492114c964847309fa2a1c03a4021804a00e40108413289e4cdc0318d0102d2308a055d44f00ee009401c841324c600840c59337249202ac964418b804a474ca3b8413289e340440091d102d303dc1cc4153a3a6078c798841d00ee153486b80bf143502f658187c50b9a06bc0d6827b0d96084413640639492498401040378066474c209944f02f200dc336841d005a19fc33e964b1fd60e3c6134037806619b420e802d23a601dc33e91451c9d00ce05e8033006e0da4019806f017a00dc20e866d1f2a01fc62f817900c63e0c9db83c080c7345476f83fb1426407c43282a6806f008c037841d005a0fc48f882130e3e077403f80fd01de00dc031866d1a2e367c2f38f8c80c7343c76c8f7f1e42062c6cb403780de107401681dd0462103c22082c900c6054c7708f29006e367a0a9c06f187e219480f91c719ce33e406e8ca480c73b647908d97006f07f415a8b34806701bc05e8033017a01bc109841d005a018c336850b26ba1cdc1e8841d005a01dc8a28e1c806719b47ca8039289e05e420e867f26220da47cb8f8f28f6436c3b085870b7e00dc01982c30c92) (ReplayFast.packedGroup 6 0x230c75743138ce219d47f642f7826e1b7c29f86711f52408c880948e826f00941ef8415074a56bc9ad8b530d8e116c3508431085e1e2418b839d0c8e205c3258a5f0a1a143c0828137051b051c0a680d92c2e0f7209bd0df0ff902e61dc809100d24fdc22c83e5017e02e429480e9089227c402b8a2d048e18946d540b981723d9c8d687c7203e473c76c40b9817219d47c340b98a7e3a7c3388f80815f19c4232409180d24fdc02f8091026e02fc14680b919263f8c93b852901d211246e480af024244bc9d440b9826e17e405c92451f550a367c185f91f1504de23585f90921024603493f700be02fc048802500fe04dc146803f05ee14a4074844910c619e42b080af1b4e10048d687c7203e284c6be40af87d6009461680f513e227d408e868d084e1adc36380af08b50bde7d3840120461f1c80f8a131dfd0a3620683eb004a0e94ad7935b0d8e10f434682f70b4a10a4287828d01d2218c33c8561185a159a146c6711fc104de02f806900fe4fdc04880250bf202e401f926b01b20c4c52283ab2b8216149a686c7023a116c05780db248a3692057c43323c23d7c0688339026e0a340c080ae862749043388fa8817300941d295af26b61b1c22d842f200e00a48944091817e017c22c80b907ca0c4c0988293140e11247bf80910bcd0c4e1898f7f0a5203a42248679072f27c407a8560862700ac2fc933524d61f5c07387cb1e42010461681d11d0102e602f842d017210e2034d3f700be02fc1dc840d00d20c4c249853921c6180c76f9277280236743048e868627017c1cb8045026249dc6e48bcd06250e5e8b88f8a80d30ee420680bf27ee017c03484930a72438c1cb8603804a17c602285ab117229748a9933707561b041f083090c2e192429c849309b6230430187468b5700fc1d29116872f0ee41f093f7017e01a429c85ab0be23a7c1cb805f07c20c2432781ff043e1a14343464f8a72124c206864f21664eaa343c53909260f8420686610c720ac42828503215e1d9c1918365147a279c0a18a368be30ee49fb80bf00d216ac0df8397a4ee35d20dfc40d092614e487183e1061202fc02f81ff043e17c45e086390d0a193c88b93ab00a60ecc85780b1067a0e5c0df468580ae288a31cc3e10cc2434408b45f183b637922d5c3e10612185c20684930a72438c05f93f700be03dcabc83c50c124a940b483531d3e0ac43618f5f0b56431c83285351dc65004745406987c2103402f8069004a01142f8806f075600fc31c84288be3017c09885f102e219c499045f180be04c4ada91710acf19c46e343138c72197a022c3e1081a1264abc83030c72185c95280450afd01a602f806902620a4c0b889e101ce036c6cc8d8500564cd49db87d71ada1f2c0f741718202015c3348313140101a61f0840d00be03dc24c83030c0e17c40b880691db6491476a406983fe087c34280e700d23da42b088c30acd01a6015810f080a49140348f1d02e6159e9db85668d0b49ac7498f688be30f842068499060617c43388edc8be3181c0ff821f0be2039c3388f891e4a00ac0878405276e01a40b980608be319c42f846818a72124c89e93aa8cff19d4215467d884e281233cc347296919de33a83188ce70d3c38a8daa8c07517485786f129190f161f7830901ee0f1403f85390c050f1607b80bf082a124c1f7807f0a72198408b92d30e761b0c375906114be140c1e283b28cdb18e496c4669821e197c2a183dd06c6280a32fc51d021e282231cc40d084e18e49a64171881a0ea407f8ebf1d0a05c4a8c836e89b70fbc08093b724b2136a32cd33701ee4a94a35853b24b2585c060465181ce021a2b7c40d07522ef2101c56f0406542a0dac30d03690a163b0853f0509191e01295af2c2a4d6a05cc10f0a9a14a422c844914ce02e456a4643a4524942279c50f0a7e190a142c4f3291e0f6c42b82850a11190e013863f084e419451785a10c4a1d14539463f87be43d41c38a2b26661894530463da66e4d341d5954c8c7301142634633a4ee370a086c68d021918b69c780d68c5308c4226861f817e28ea304c539276e0fbc07b8603819e14b22fcc44901d248b20bcc0250fd256bc0bc935b0b3656e22fbc18f02f117d62948a3c8067102c01945f1a4d63e222f4c5350a52117a2f3c44d1b2d178625084a326fa4aa220dc2630835177e21f84388bbb10fc20f45d9a41209c436593368baf27bc21389f48b9f304c0d945cd87be102c3c49234865709cc455832a8b8720344244595a1260072010c5950b0a00822e0c4492b76494c25d45bd81da025a2dcc663088d16c60ff833a83af15bc0eb94728b4756ec1d8452d881614b20dac0270369165e29493968b1f00b414f4537874a14da170c3db05c10b0e14482c28b0758cc01645658d6600b21abc56506ad15fe22a95e085170a2caef457983fa1bda0e7c027039d073621981cc81770c343a240a3814602ea003c4490e3a03b425c887b10fe1eec3f18007012d15de9b78e108ae3425caef456b8cce01820cbc803089214440cb44b7897249d425b45679cfa4914741456587c600b22b1c40d0059092e1a38207049511ce05984728ab304ec08380db13c208d44f3455787de09c436286cb28d10b5651a8a2905aa289a2a3c54727e64edc09d86410cce340c3318d47042602fc1188cf1006e152a2a8c1d90151))))) (q (q (q (ReplayFast.packedGroup 6 0x135c986843108b903363b682e1050e20a2019c06902ce00942e580cd006602fc0bb817902ba4fcc81187c702e2407c79b91cf1da1057602f823127e63d340ae8f05033e084c2a54177a7e60fec043902302e314a422480e90f921f3487e87e121fe12ec04e82e5013d00ce03483f1019a017c07b91f100fe00cc0b84167819a4fcc02f80bf02ce116411881770b66077407c8a3a82ef017c118845927e603e40cf8a3a82cf033403483f102ce05dc019c0330a720fd20bbc0cd00d203dc8f8817180564fcc8b880431d6a40847864167a7e64fdc20141138a52501ca5b40cd80d2017c308802d07c61034984830309421264066802501aa55d49ad803f02cd03569aa811308b5033606680690c2200b41f1840d06061264243930906ae116403380eb017e17e406a8c55089227c402b85e1145a081c74140d58a520b8a033c06900ce3dfca9c925480cf147408780670ff21efa033c405203e216c03384ed04321d442c140cd80d20d5c06a8171004a172c066417181aa02fc0348611005a0f8c206830309320d5c22c80e90bf211241cb40d580d2184401683e3081a0c0c24c835722e215846168eff28023a9a066c5f90ac101a60b880cd01aa0ee403493f300be040c05f8235068e039c0bb89ed06c6517429f89e113ea041c2948dc2846b4fcc7a687ad1b2105c603480cd02e205dc9f983470772039c11a8fef0a5211242d993a91b563e543fe87190f96400c89a86df1ff908d60b880e700d203340bb849f0772102c05f93f3068e03541058507192200ac21f8f85046a015c51483630a7e1b7c2fb8feb1f5a497c89a4235817e27b41b186df08f105de1a393f302ee141c11a4177a7e605dc7f242358bf23fda0b8c0cd0772035403493f31e9a04842d98f2902e21584205852901d2112433985cf22960a920b8d3f30a4e3b42066c06901aa0be40b893f301ce033445f8dd2819b0ee406a83e5019a01a417c8171068e02fc11a820b0a72124c20588bf04a204149d5850500ae28a41b1879f247e445c2bd8a3084a34fcc0a287f9203e094498542358926045c296836f13d905c69f992771b21033611a806901aa0be406693f30bce017c09883b9017e05c407389e085f30ee41f280d500d2126407b82f9022e14b405f834b068e0dbc07389ec86df198429c840b064e1e7c28191170c720e94850434b87ca14b4090802b27e610fc79486df05490be606a83b900be02fc11a834701ce03dc4f68363064e46342a1836f02d227d44f993e508fe27e211ac0d522e215820bbc51d021e4cd4913814c819b4fcc0908dd3019a3fda0aed3f302ed035606a815d077201a49f982f505f208d4319852908921eb46e986731bae1b7c2f84235a7e601a406a815d017e0bd402f845901f207cc02b8a2d047628ec11a8a07020e4fdc6cf42f9a7e601a417a805f0262179c0a180bf13c2051c02b87f91402407c11d930a85eb03a406d8dc283e7116407c89f082bb03541dc806902ba0f9407a8c2d0066043405f863d27e603e402f823113e228ec074819e82bb03541dc806907ca03d461680bf00be08c49f9817701d217e40ae89e682ef3c14a008eac828714742948fe481f311242268f8481ab0ee408083e100d2017c06a81430816124c29c81170cc2178c39d87410e5e05dc217906101f200940c795af0b5607ca0a1c0d50772040405f93f300d24edc02f81310bce27840a18a0305ea42fc4ff81410cea08fc2ac8dd285eb4fcc39d854309ae197c21e90a51b95050e1a781431412150c0a0c0db1bad03561dc80bf27e601a49db817f02820d3c29a82f50a72294c85480d485eb0ee40bf810100be0be48548f6128c61d3c17a800f265d0be603483b902fe02fc02f823127e60be451b834f22e23fea17cd3f3043e45c478640f9892614e420581770d0247ec85040d582fe03e424c957d07c2102c29c8033022e198487181770e820be421790a10c720dd406a83a50aba0d2a2f8c6711b9d179e083810f1b9505fe1f0817e8a0f03ac29484490cf110d622280c8872b10341b1832728ba1d8429f8b530a0e142421a839521e5174e1b1945d10811616a4687332bf1033608380cc8a4f087c08784050912019c89887d4886750043388060862743f438e862f114106ce23581b3055d0a361bd83d111860ec20d9c351118608a20c2c1c5213905ee17a94f0826f009420684930a72438c2f840b9a49a523a048c43308623d7ca8a830680d301a404880b9077204dc29480e9089206cc05f856702f60a340c2912f17a506167df802b008610043e381851e310a361f28415074a56bc363845b0d4210c42178789062e0e7480386470c9600a428681050a4e0a320bdc6df0a7e27d402b8a2f047609141238a3d1436294c0dd817a836704dc2948863089203a405c806927ee11646ce80bf1dbe27c402b80f50bf628b209bc3b907ca02e4048806927ee3e0c93b8dc1093e3c0c10f813703663eac2e991ac83673fc464783170cf63fa209bc4150a7e1d845a98509074a0414a9a8faa8173024403483b901720f7c32480bf026e14a4074844910c619e418985670ce606cc1d584f3804a27bc02b863e836706cc27989f501ea19c46e844f38d1a13cc213961289e706cc10784f28acf4d342138a66862714fc5a982f793ea299c02b95a120c904de09b82f70626291433a8f071f5e) (q (ReplayFast.packedGroup 6 0x1141848617082a1924196801f00be01a409b8be3096a0bf445c80bf00de578ca00826480df4cdc17e846f0926196426d810b010e528c15a820501c20f22034c045028214e403483ef1d3e124c20a802b003e010c3e487c7108a40542bb4069808a0cb40a08539017e0fbc184849300be0f14034811101b218e408b919300de4f841d98a5e80d3007c034411183b201141968141003e017c1e2810b010a02a42268e1b037e37ba037c493082a438c9a085050ece192c161812e808b044401283ef00be0ee4022806f075600fc3364045803e017c05f83b902220114015813f02ba389420080430f8e407c5098df682bb00ac02187d3055104fe20683a52bd653a409f8be90cf62fca09fc40d004a0e94ad7935b29d2205c229857f098e297c2af84728223007c02f811102ba041c05f93f7027e38620aec01f27ee05040888e191c2e386c9228e11075253a433a8e1e82870ea42b7952c828300ac00f85dc8223050420683ef003e04443088107006647c408581d9260e1f1c80f85d11bc650046fb4111803e050c70b8def03b204420a1c1d92b96391c0888dfa828300ac00f802d083e3d14237410f8ce211ba07cd4831c5501a69fb8e1880671264181401f806601a400f810f01b205040ae8103042a03e40bc81430816017c012803f27e6308431987ad17a2373c6d6913505d21f1c6eb92192a19050e9f985e7028649ac3218fb481f3059c9f980f92149059e9f98dc30b66367a0aec033003e0504034805f02ee0094610818f02ba00fc0b34177a7e600cc00f810f020201a40ae80bf02ee017c0cf843d2149067e1188c2706c60f7451b8a51089a07720bbc05f046236046c8821f03fa1a120aec10f020200cc00f814127e602fc02f81310cd2372c45f856082834fcc93b83be821f007c019806927e6017c08780252af605dc0a080bf00fe057429485d682ef039c8d9414180d2043c012801f00664fcc02f80bf00fe05042d581678816124c29c85e3037a47da0a0c05f0262179c4f0410f803e00cc9f980bf021e0bd40f9410fa7e6007c0348033021e02fc02f8067019a04c42f389e1028214d433e8a08821f4fcc20189fd077d033620583e30926019c29c852480cf0f8c39b854309b2059c946401f806601a402f8611005a0f8c206830300ce009461080a7003e041c081815b042a0a7499b935b059609aa053c0250c2200b41f1840d06064c24249815b266e4d6c9819268803f009405f802d1842191430883e3081a0c0c05382e1003e498c1af80cd02b6153c53240cd805a308400f80250c220f8c2068303092e0a94ab480cd074a4d6c25e8564814f433405f8611005a0f8c2068303014e056c0878631266d043e016802526b655ec610840d0c2255a42cd810f0de209ec2db415b88620352087c025269a4d6c21387b714ca0c9c23b40a7805a056c39b854329d20e0426b406780d2184401683e3081a0c0c984803300be019c249878908b2029c0818215053a00f413586c1017e043c145827705020a0c377819f045a160a087c26b005a00f430883e3081a0c0c984801f033e195411a80230d5a0982053c0690c2200b41f1840d0606019c24984590f121924984803300be02fc0538177021e071481786b904ee1d2410a8570838b00b48f8861107c61e24324840d0606124c02f819f0b06071432a82ab0b7e08b414492d721f656dc302410f805a043c0bbc02d07c6184414e93230a7e1d8412783950bde1ed2053c02d017e47c430883e3081a0c0c24984590c92029c00f8177033e195411a803d042a0ab41ee907d253508d6360855b0b51067e27882e282ef00b4087d1f1017e18441f1826b2ad20854904839507ba4a6a053c02d081a0f8c308829d264614fc3b083950766195408787b50b8a1cc4378827705dd019e0348611005a0f8c20683030066029c03381070206085414e803d0a9e0b842f58564820f184401683e3081a08d4181406780d200b420680a7017e18441f1830300be04fc22c80670a9e0b8412885650bde108c532406780be01a405380bf027e0a740838069005a103430883e30606121c0198066820f017c03480a7005a103405f813f0c220f8c1818487020d04fe308802d07c61034181849502ee0b841288471027e0dc4260847b0ac904fe308826b2ad2015414340a780d2184401683e3081a0c0c019813f08b2029c0818215053a00f4135854f003e0b8416580bf033d029e09f805f006604c40348611005a0f8c2068303090e47c434180bf03c600f4ab48215061a129484780a700cf54f42d9917100ce1582053c0a70f4e4f9409e413f80d2184401683e3081a0c0c09f8235898a015c135413f80d202fc308802d081a05dc00f813f06e208d41d98564827f18443c78177005a0f7402f840d07c60c0c24b813f23e2078c1709263003e09acab4855b0b521b1c02a835f1e6216b2171c4fb14c904f609e89e085571844016840d2612421c3189097055a53ca087c02d081a184432a83e30c6a1ecc3d785eb05561e8a053c9e1014e4c82083c05f006604c44f08107021e0a4c8ac8dbc859758b436c92b2854b00b4206861125920dc411a849509820b2a143c611005a103498483e3060600fc98c42518752118211ac02d081a0f8c308830306e20b84260819fa9de1592066c0cd2c5905de01683e302b61cdc2a1816789b2) (ReplayFast.packedGroup 6 0xb4208fc0b90196001c02f83d91d9d0456113940105a1032e003801700fa165205cc007002e4fcc9fb807d080502be03e84ee800f005c04d8006814700b420683e30c221644b1686d900b9026e03e802c811700b420686110caa4234a134007802e01f4003404d862e12ba003c007009a001c057809b08d6005c02f8139010e03b4051849101160f0424d95bb043e07f429140a3800e02bc64180a2815f001c015843f088d026e003801709ca320c04d84510922028e92284ab062e04dc257409b800e005c641809b0312013602684ac8137001c2488405002e491488884ab020a045405292e707810136a00849a800f005c03e80068013528c1298302800f032c05180b90bb2017c00b81550246021c1f586490592085c86680fd02c202bc01790f90172021c38e80a30196017c091850b000e097c04d83d0800f02e402f80170196028c091850b02aa10dc04383eb0c9200ac102811f062e001c1198009080204cc1604007840a182c38e93f3009a13f41d8837b04c611240e38173080202742b980070fce1f7c245848d1016409c151411f810e0814164814b023e2c241a6414b82ee0ec2091c21703a902e605181550172032a057c46903660c5c05740b980be005c05c802b0246052c0bd819f091e06a412f95bb03a232720d4c02b2802293c1128401062e0b020cfc399062e0a320bdc43307a2038c070414b802e03ec30090592c6a0acc0a583170cee1c24a0082c0829710cc18c866f063d048e114940106a102e620a8493024614f46c790e3117209dc1418513044a58e40ef822d03a2283a051c15501960fac20a801700be1c0c0a581b50146022c00b8703010e1c7428580b902b7123c224821d2b75047e38e82b502b5038618f8449010a154205cc01707a219c433a83f7071e4a042a080b906f5022e38183eb0c921054077811f0c02127cb1a90e51ad22ab4899808b0a1a42ac5c280ad039a0c5c9af40a3802e1c0c1a880870056005c02f80a301c20e42051c08707d6192401280ef023e4164b1a81d51ad2059c22f913302f6006c1a482790146295a0a5c703004a0fac20a8437072600fc940814a82b72d2c02b8ab68197032c015843f0532500419d40cb8056055400b81a90312177c065808727ee0cec076820b0056005c33a842b20b2067cadd81850fbd032e00b8155005606a40c484590bbe017c10780cb02b506a621f8164819703ec80483cf079a4edc22c85df041e161c20a8d050196067c21f833b0892038c0ff8aa6833f10fc1eb418f83b21d5a0adc3b702b607fc2248b54830b087c9ec411b882a1d8445781851161032e08f811b019606ac15f4189a76e10da04dc4490135038615a80e120722b341dd954e82f34914160417787220fdc1e8871d03ad059e38b871d08bd056e19d95cb063d05062168467088504fe1ef8eb0826f076414d821f093504462df853680d342340f2404581fe1a3c8b5401f875217242df91f3205a17f200bd3f3002e007c088806909c6308472781d9008a39040bc8e2b009649143e487c71c9219ec3f0840b1cae56ec29f83c680d34fcc00f801700d104469f9801f002e138c72981111c9e4fdc70e83ab148a37a435b856903a237f410481732a8234247a14111803e4fcc00b86711ca5005e022801f0222103409f80170c2205043228c2100c2074401581371e72389a0a0c017027e04440158611081a011400f81370282412c3e393cb031105060228111027e005c00f8645026e00ac308840d058e377209bc611081a47dc01283df02b64d6a00bc13f0222007c0bb80171bf6393452294011bcd005e00f8111027e005c0bb802b004a011409b814102ce063c6ec8df903de1f1c8138675100637fc36f8df6831f22644618de300c21b7c33a8dea82cf37c47138ddd2b82074410f856929a255020a0c1411be904de00f8111027e005c0bb802b008a29147138df91c7a22647228167026d05de00f86711bf6005c00f8e290802044450987d710a619ec4018e551c8e059e2068284802f044409f8045002e0576ad783a5269a1b1c323845b0d420c5a00bc111027e0e9400b83df008a007c5228df91c9a38f401588991c8a2d4c09bc6751ca1005e088813f008a17543238111027e0f7c20683a52b5e4d3436385d5008a007c2d380bf08b604dc00b8b53102e05740fc90cd01b213cc0f54017822204fc1d283df026e10340228429003e153c00b867103d5005e088840d027e0e949a680452b5e1b1c22d842f073e005c1ce83df08624c4c3268429004a17542e4801f02ba4f3c86286f10f4e307c0d4827903d2015c107819d043e074c6f6415d817e175451580572362083c0488ac301c6042a09fc111081a007c1f293f71bde04fc308830302ce3864902815c82cf087c5ed8bdd03b250046ed825b04c20a6c70b415da802376a09fd3f7003e04fc6f780451c2a044470c84490056011400f8459017e010c52c87c70752407c8e78e10827f007c9fb813e828350046f0413f8ce2386a09bc045003e19c471f41118222007c5f182fd02820c5c74982f08223007c016846f01f319c41b4406f88b202fca964045803e4fcc02284e300de044400f804527e601bc27181371c9e063c07c9134826f011400f93f31c9201bc5f784e3039238ac2fb8111948a37a4a008dfc80df4fcc00f804500d34fdc70e404587de))) (q (ReplayFast.packedGroup 6 0xafe0038d26857b001c6a641c3800e070a15cc00719ed0abe0038d488557001c6a542a9800e344a152c007198d070600381c08547001c670429b800e337a147c007196d0a360038ce28517001c66a4287800e3362142c0071a9d0a0e0038cf284cf001c687425d800e336a0dbc007036d09460038bb28497001c5d44245800e2e920d7c007035d06660038198847b001c5d54235800e2ed20c9c007032508b60038bb0843f001c5cb421d800e2e4a108c493286d083629a946683e7507404340a9800e02a20f7c5a106fe1ca20f6c8ab09dd07ae05681ed21f503c6078801c83d350840178977065103c6078802d0cf619d425741e786d2199c27141e5a9b60ffa0efc61d02a904f6294813c83af001c17341ad800e129c0d641d58bca0b7a0e6c0070ad215d435b841c83930fc42e5819c838f001c01680a8838b10b48c383d6837f1ce410a8636836703a406d839083634c1429880b30d7e498a0d6c641015105ee0bd8302835715d4369837c8353039c1318aaf00ae2cf20bec28f02fa162c0f385c7036206b20cfc54700c905ee3c8817b0a05062e0e8824a830f0ddc09d84a7088a116430f41858d3212740bd88df0a0505ee24e8705060505e634e861b0f11059e14c81fb0675054e88481f482a3499404a414b87c2134a09cc0071a8d04de2f483f2823b0cac1fe40df8a52037a054c0a9023a06dc03f81f1026e0f2c077825d004a07c437c91f1010e07042ec8519046203b41318aaa826f097404280250df2021c9c282e6823b02a40db841d00fe04541e581f101de433c426812b04ba47c49a981c0822b170c86740f3859a0ad400489ea816b14a41a040a980ee02d41fd80a9026d032e0e889e281530fb41fd80cb004a03cc04382152af6172c06c8391010a0d4408a81fb0452475c21e8c4901521f940ec87cd08ca46b417582ae822b0fec1a882210cce0454232822909fe0bac0e88815055e1f2c81940f381ce0d4428d82210c1a199c232859105d64cdc157843d235a038609187c8819702fc1f6843908b211340c580e1042a032c07987390602067a079c5e90aaa299a070c0bf08b20fb421c844d010e039c4f8851b00ae032a05ac077016a01240a580bf02ce03cc294811d07d604e407a8c2d0cc6089c0e8844901d203844f884b10a9904e6079852902720efc09ec449068104e60a580b50092059c0798663023b14a405f80e9030a1f243e687e121fe56ec18a809f27460f040408343020a03d409e8d690a9903ce05a813881c327d49cf8a96816b06a41f4817b0a52052c05f8153082e110410a8025219a03d406c80b501c205442cf91eb23ae0ed421e811d0d1a00e407980bd020a0e8c0a38463298e1ff20a8cf3103c628340fd87570761038607083d0816b06a40a580bf02f614a40a98215219a03d41f48417088216441759351266e155408e8a2f14de061c0bc80b5037e105c54380711b1205420bcc2c12ac6168a0a9c14b02f614a40d480bf0a9a085401281790356167c8f591d723960ed408e85a70d1a00e407980bd02a505e610a854d0a5202fc51790cd01ea0ddc30e82cd0baa1644175935114de4cdc2d391db0ed229ac53a8179030615f44458893105e232440e820d036606fe11d8a3c83674f74038823d149a2824529832521320ae4274834f0eb105e60c3817904e5061e0fd81870eae0f420d5cf3103c6286a0d4c17b0296112422c8529017e299c0c585550e720c040cf82151459067e12382450476294450c8d571475062e1db8a5882f7052c0bd80250b96042cadd87e50f9a44d41b482eb235a0bc20bdc4e30296107c1f890cf1096212440c87e52b76042c61682fd115609920a5c14b009204e4043816702f605c40c2d1ad226a12ac17584ae82f70d1c075852904160c4c8e24167a9ba111a0b0c9f122922aea0a5c14b02c214a40438347017e03ac0a781130ff6059c0bd821323d6475c1da843d26ba1c446d5417b8a52021c0758347029e1ff43e587fb0fc205ec2c89337087a209a0b0c4130072052c04380eb017e0d1c294814f0ff61ff442e816102ce0094175817b0b3e475c21e868d017a45520bdc0870a3e3cc40f18177941a015c4f1416788060cec290844902ed058608980868297138c043816101da11240b3841f02960bc401880430f920bf40bbc60d0442048a0b3c449219e10fc42480010fca16f20b0c1fd05f9052e8e9818a8273101c27141378cc611aa079c02723ae167c108803908262f0c567838525a203cc13341238fc240fc7378096823f036c08489e0822b475c21e809701521f9c0e58819249e3012065c0bf089a55b205cd029060502be016844680bf4df412d402182be0082022c2130bc100ae1b1874b157d0086043874b06c6059c8bc401f803e0ea488b8044802f039c1d6400781724fcc0038115000e4fcc05783fb002e00849fb8403004a1be404380ed0056017c10981d505a20efc02181fd030a1f1a057c00727e604549f9800727ee100c26187850043001c00b93f3015e008405cc07d002d008600393f3022a001c9f9811f07f6112401082cf080200ac05c801700be04e4043871d01da444402181050f921f1c87e87e1204e12dcadd8097090e0af41df40218196103c003811f01720fac09183a7269a008435b4123800e3b3a08fc02b27e6001c08f82cf0802010c3e3901f1426) (q (ReplayFast.packedGroup 6 0x660038055042a07e410d8641003230840ee834b07460f240a892388033085410d83e50c82053c246821f07920ca49c58313081256bc00c83a526b616248f381b12391053e11088ab0cce4154152814f0699001e02b86410462084c10a821b07ca198c1db8227000e30842b542278ad608841d9828f068e089c14583a916b6452451c422787660a3c922811304ba0a1c2058493046e045a10dc641010302040554211828e059a055c0ab00c9025e0e8926f012d0806438834a80df01bc13341f5833e0e12034c549081a0ea474f85bf0b924c141e7806881771b0c05d41e181c61bd20e2c47108ee1a3c13e86f0835b0f8426a830b0295069e3ff91ac82c30a3ca32825c81271124133400b868e02fc16680e713da4fb44f1800b06ba0cc411f89e6801702fc07382cd068e27b49f689e303a209a44f4800b07de3cc403f832706c609e437489f9034e05840d68015077a1cdc4f789fb075e0b6c209819d13d5002e0548093001506b6229806321f60b044f9924508fe09cc29d89f4834f11242268a41090211f41148015074e27d44f9853b08ed062e05f82cd27064fb496b8347059a27b451f82ed05b2295c4468a4a82d728349f68a2882cf08049e4416580b20ec20aac21b044a483c8c384f904e5054e01680870276040c1c8835107f647c41e18228828315fc1f386170065031633182d0815f198c11340a58b76093a049c02d0a0e12b2040c4a70151008600a81ad22a20efc1e5802d0091005601080a901020a640108403002a084c2dc4015883e020414c93b70046005421e919f276a036404981c481130acc316402181020a6401093b708b20052010c01508b20cec043841f00420d1c00a843d0ca202241eb80af038a49cc0624089883e107420c83ef0ca205942088021002a51bc07b8499006602440d383070c2e0d4c044853b017e4724052814113e5008620f8087068e0cec0578205083a1064016801508560d8c38b802107de0dcc87380e7157d008604380af005a107c21c80eb0041020600a8459083e020419d815303a207ec0b98015087a02bc305841d0832012c3e487cd0fc240fc87f8c49207a0f5c10c946f02d601d4216858f020a536421541538676100c4558815100e07ec0e88f2d096e53742b4842b037e111a0a8d055029f207c0c54081883e005421e808700b3098c073820703a2051c04e818d0fca000c8c54015883e005402c80870a42020414c81d104c6051c0c68003000a01048a69546828f202440587e50f9e49bcaa34081810e14842168347052e0f5c07380230676020430e802d04260c3c20193b50c1a10e428b814f0ff61ff43f0903f0f96415c001800502de0542040c155088d016600a81470a9a107c0a3843901d20054216851701020f5c07a8059155227d4107939f2c120a620a3c41f002a10b404083d707de16ba040c3ff0212036c14b8051203a0d3c21c87f90856040439d92ed028d0166216816700464edc21c805107ae172c040833a80a3145c1ff810900a1005600a805903ea1084057801500b207d40f08153020202a20fac41d0252127c290808701ea034419d90d3010307fc2234059883e016404380e7002a02fc0a989e501ee084202cc08100b202bc00a84208103107c00a841d0252127c07a80d1001e02fc9da89e501d210e202cc41f002a0f5c06d80a9020255aa00ac41f002a015c0f0401583f2107420b8129093e015c96780d100b20acc00a80810606194c30382190cba0cec0fa946b102a12fc21c44218b6207840a98101042310e405f917e82a7078420f83d701b6024a06fca27258628a2049c41f010e0d1c1eb833b0a2a148406f84030c1a1e3411094dd0cce41540a984470842207c388818b01260a6206fc0870676107c1a383d7015e084406f8438842302bc04385210a2a0cec1eb841d082e107c1f78009018a041442083632249031606287fb0289078620f83d701b608440f044bb95662a8c02c800883c3107c043834707ae107420b81e129ba111c8f883f10532002419d851503a22acc9f68a8e83c3107c043834707ae107420b80af04160cec0f0851515662a8402c833b010e0f5c8a480f28423107c1eb8211027a10e225bc6750cd602bc201421187de124c10884d5088e14ec33f430f815e100c110833a800f001c18744b3800e4f8a258c0072a4d12960039330893b001c5d6448d800e2e62245c007174d11ee0038d3888f3001c6554473800e12ca08cc007023111a60038d2288c3001c68a4445800e332220ec0070839110e0038d06886f001c6514433800e3292218c0071941103e0038cb2880f001c65343cb800e0f2a202c007171d10060038c9e87eb001c65743e9800e32b21f1c00719fd0f660038ce48793001c67343c7800e33b21e2c0071a390eee0038b9e8773001c66943b7800e333a1d9c00719a10eb60038ccc8747001c65e4397800e32c21c2c0071a6d0dfe0038d3c86fb001c6a1437b800e35421bac00719e90dc60038cca86df001c69d41f1800e07c21afc00719f50d360038d028697001c67c4349800e32ea1a0c00719850cb60038d188657001c68b4329800e33c2192c00719710c4e0038ce88603001c68f42f9800e331217ac00719dd0bbe0038d3e85d3001c68842e7800e34d2171c0071a810b860038d448597001c68542c7800e3482161c007197d) (ReplayFast.packedGroup 6 0xad49d483c6808f10041d983b701b60d1c07981fd229212ea01ec045008e04ec029803d23e215a4904805100ce039c955813b017d019e21b856103a24a1c1238296807b011c09d8053026201140088611007a096c0b680bf00a2065421b811f0ac1014e0228011020e040a028c3b70802097433283b2808f0114008856307e218441818047007a096c0b6825300a1011e02280110ac60fc43088303008e041c24b91f1241209fc028c09b02160d2417c828f064a12cc121826312c5011e008856307e218441818047061a1c34135821300a1011e02280110ac61844023826b042609fc028c045000600dc03e80bf02160d2417c828f064a12cc4708242808f15a40228003006e1c44318807d0206433403340458022158c1f8861106064c240018037042a01f43c7826b007a1c44396856900f6011410e805300cd011603d8011042a00f42b4826b0e5a18443c7829d0ac60fc49848003006e01440228789008e425c438837f0cf60e12023c40505fe0912022c07b00a20ddc0228011042a00f42b4826b0c221e3c14e856307e20c0c243808b0d0617ac2b2850f0142011a03dc011042a09ac39f803d000600dc03e856307e218441819309060a04948f0855b01150146008821504d61cb401e86110f1e158c1f883032612000c01b8051048a099c029c5cd02ae014a028c01100a2029c00880e9042a09ac388829d065a10cc29785c080a3004410a826b0e5a18443c7856307e20c0c0ab805100a7004410a803d053a000c01b802526b6028a022c011042a00f42b4826b0e2218443c7829d000600dc03e856307e20c0c243930923e2008c90286450d5a011406c826100a6019e1a081510745014e02386f500a310cc02882e8808f0b9c1bf879908f100460018037008e01f41b8806706560044080818e8023000c01b80530546084c011801123d2025c0e581d9055e164c2ff95df0c0a47b430983a900f5025e001803700a60a8c03e837108860d1c109804706ea07f400880970c6e16740d1908315b9025ea1a92b705422832033c003006e014c15182130046011c00882510fd2475c2cf82af02fa02f49e781d9165a061c8ec4053808e014c0e8818680a7000c0298371030600442218269273a4e0c0e883471429014e001807d006d011e001803700fa000c01b91f1054600441f8877f06e2011c2218215019a4334869837d0656025c1b7874300ce11341bd876f230e016c20782f3252d011e00180468023000c01b807d06e2067c2218011008f47c415181d104c6051c0b383748023000c0cf8443006e01f402b8011008e0a8c1318207144a4e7c56c4047800600dc02b801100a601f41b8819f08860d1c1f8837503fa053c0d8837d081606fc9da840f0012011a0dfc00300ae00441b78003006e067c221807d06e205c402541b1800600dc02b801100fa0dc40cf844301ce0d1c14b840f01ee0dbc28b919c829f067c001803700ae01f401b8a450656110c1b883470226053c1b74011839607440ec80110545067e0018215033e0a8c8f8818703960764008c0110b260aba0cfc215000600dc03e837103a2061c86690d3065603341be809706de1d0c18d831d065e0d0c0338365052e57743a7840e812f03a4227946510fe1f2c3f18096819b085400190cd065600dc03e8371019a063e438836e819b08548668003019a00da0c3c00301ea0404207875706dd05b6308821504265544904956880cb158c308930904b2017a023c2b5168a05b456d4037805a07c2003c41b051d000e10d8641006e08c4032800300fa001c023828f031e061c143418f80fa0fc43a18101022e06c412e828f0262100406d8a7e800f086c001807d0c8208c4003803707e20884192819f0e86040408b82f5031e10c4098933b01b60a5c11c8a7c831f0884192819f0c8255740bf8427017e1dbc1c6404783a2086c001807d00ca19041188007006e011c192819f0202063c06d84310363557421380bf1471063e4f3939f1515011e0e888ab03f620543e587e3100e3cb42b4863726a219ac3a1837f075a113c074809680070194003821b00fa1904118800307660f640e881fb04422b5c9cf8a22800719041188003044207f4023828f03a2098c56b93831665011e1a38b372292288a001c325076e039c0e8820704c6051c0c68003000a011a0b6d35f21e101968f88007043601f43208231036206fc0b681030032129c2c9955b06c602fc03283dd146d05b610d807d006e4edc0c7816d0a5619ac438837e831f06c410d807d03ba0d04152818f0215077601b88710cce0e120dfc21b00fa00dc1108325037e4edc0cf41bf843601f411083250362001c8f8803702060f641a38547029f164c31b955b017e13441b1814e836347c410d807d006e0ddc07b8459036208840cf832483631904314419f90e20f1a0a8c10b091e078408540378cce0544003821b0c8208c40cf8c2103c63cc401b832900c207ec56b419f8c8208c40a8800703ba0f241dc81fb03a22b5c9d08a2282a3001c10d864100fa08c433380bf0cd605440ee83c905520cb45118593037e07f41a54151843601f43208c2123d607d41528037084e17d20a7c44d14a1001e10d807d000d0066253819e800f001c10d801906ee015c0a783c700ce19ac15c414f800e0c9410a83d902260062003c007115620543e59353000d)))) (q (q (ReplayFast.packedGroup 6 0x7c400b93b70886039c33882af148a49541954017827602fc00182bd05460824a61832b002e110c2ec8580802f000c15e82a329860cac0e881f1002e103c0bf867506f5005e080813b017e07c41f2800301b6002c4f1837d03c61b7c29c801721e90046244801080a304a415d4047881a05fc9528141019d008e03e8022808b000c331839702420374141403d8cce04e2011c0770006066401185410079008e03b80030332008c01ec6750325008e03b821b03e2008c1e683cf0235008e03b80230006066410d81f103ae06bc2398649007a0d6407d90090382074433881c318d6031c3888735086a51cc20e8569039a4cdc2f7824f232a381a01ec077043607c482c83cb0ec2075c001819903fe105401184a7010e0394119871d056a11d41a182ad11ae45a2011c02300ee01f40db40398ce211ea01bc671070900be33a847a804701f403b84930a7a4b1c21e802303f20fbc07e84d90e22000c23981af03ae02ac0cc860b03e2062422881c103561072011c0fd000601f4866919f03ae066420e802301920702010c32d0ce20eac155401787c2102c249817b075206140bc90fb0d020a243b540118a224b82007c45700f20b82005c10903c90026001866305c5001e00180770022001c00a800905fa0f4400587c90fc25302005c009001e000c005807705fa00441e88347010a0b348f8810301b2001c00a8213226a0c7c2c9955b0632488ca05820c8013003c001800b00ee004416691f10206084c004802d077e19ac33383f7071e1cdc9ae4009801e000c005807704260fc4008802d059a0ad400b84e3068e07f414b83fd082e110400480df22922d1200bc00f03fa003c0038003001601dc00a91f101b208849ec94cc801700440168007001e002c010801509c6042c13282fd002e0daca0f82630266068440a402180ee000a005c00f0022001c09d82cd07e200840a9802d007a0d1c28f802f006e25dc1b191490e6e002c02b8a25146a05ac16d8f3101be1a649f5400b8276002a01bc00f0a3e0d1c09d80e7006e015c3b2403782764582017c00f0a3e0d1c00882cd01ce09c4aa88269273a1a2c16489ed00ae0b52008c1c7001e0b3407b91f109321cf40018077000e049c0fc802f00221cdc047815f06c60fcc0d4826c8023000c03b800f059a049c01780f7000e51ac3cb943d002100be001946f093203dc20b81290ca60154069833703910046001807728d605a400782cd01ee47c424c873d2af251bc003802d07e24ae42a98011082600cc04886150c26117435e802f28c21dc40c88343006e4fb407b9461020a000c03b8169017e143c00782cd23e2126439e803922ba053201cc26504c6284201bc00b03a20992017caad29e20642008c2cd075e074c8b99133066e0ce403a83d50f85001e0078007005a02a40088039006e084c017845508a6134421e800300ee00f4022802d096a579c0f3404582ca01640aa403d873208945f184cd0786137201bc007005a02a4008802f08aa114c01c84d1000601dc00782cd07e218dc31d85890b22167c90494a3006e07a2017c007005a02a401c800300ee009400782cd07e24cdc1c391d70b12166c2c89209076a104ca278bdf00120d148fb839b0c5606f401790a7064e0cfc1178c272a3e2b3a01cc007005a02a4012800307e2433401e9337070e16242cd85910c620ed401c8bdf034900f600191f1000e01dc00782cd21ba02fc01e826504c6005c4f4403d8006001c01680a900ee02fc00791f108aa114c21e80e702ca062c06581548023000c003802d015201dc00782cd07e203dc09384992af202fc199803d0022164402291f70c6a13e43e180730e56132436e908b02be034c89982792a122ddc4f680e707e50116003802d015203dc24c833323e255e40018077001e492400584b4807b104ca2790248023001c01680a9000603dc8f88f3103c601dc05f83b5142d003e001800f004a004410a932f00f2071a01bc4cd0cce139a008c0370005003e001800f002200de03c808680230fc4396861502c5003e00183f1006e001c0438215265e4edc0808743001e00f41e983d5285e0044061403d806e001c0438215265e0034007800300ee0fc43a18101276e00f4019946b2aba1d3c30980bf00e213d40f986c70b520114a6283ae808b28ac11d8a38807b021c3a18637010e1d0c0614037800e071a008c30300e60342003c07900070fc400886110ac6011401e83050066000c04d8007069215841f18c350695000e008856307e21844181803d094200cc06a80250022158c1f88611060600f425084a32612000c01b933726b600fc2da40078022158c1f88611060600f425084a300ca001c1f880110ac6184401e8033008e0a1c0e88263028e059c1e34047800e0d1c07380110c220fc401e83050136011c12e83b902c2145c87b4047800e098c02381d1028e059c1e44047889e0162003c0110c220fc401e809b0ac60c0c25084a300664c241a0821d074603b402f8006807b011400883f10c22000c01b803d061201f408191f100a2014c023834102160c942bc828e80a70d2410083e280a3029c008404787e200442b18045000600dc01e807d0c220c2408191f1008e098c028843103a20842028c0e707e200442b18045000600dc01e807d0c220c24081830323e2011c24388a30fbe1f8c80e87fd2062) (q (ReplayFast.packedGroup 6 0x1a8a006c019001e003400b801f004200240129337007e009c21e802d081a0eec18082c30282461c2034027a2f61f243f09245087a00b4206824b05f2050462483e8801f003c0128016801f00b400b800d001e150c40b8027084e46d2013c02d002e002401080270a861514206845308aa476c1c084c9097a4b2430c8617096200a4263824b08ce296a014c02d0012103401083e104ee0a0411a836500b5009e2a280be801f000c0068021002e0024016840d00a60e041c1803f004e0f6c30b92a302964d2492c800f03de0a4436a932c801f00240138617000600b400b840d00a60e041ed814b24b200841f092a3269218640068029007603040d6800f16ee01741449494801f003c15f403b805a005c004840d00a60e0c1c080210e7601ac53284a924ba05bc0cd82b70076491401583e880770d7c2348205062500ae042804f06da00c417d4029a4b21c4c9e781c50876015c12a4027805a005c004840d00a600341c1803f07020f84001930900664b2424a8497170a009c35d85a50de2157c13e827b011a0b72013c021001a108c016801700121034029838100fa4d1200cc00d00420b1c92282ee801b000c0068017005a0e948d5858d004e4d6c00494e9081a57ac2bf8235093a19bc11e400d802e00b41d28021001210341f0934d0032003401d83892392455c2e2839c803357ac1cf83a1188a17142bf4009802e00b400483a5081200ac001866329c60152004c02b0cce00ac25381f50056008400c9245001100660158017005a0eac35b85910cc611a2007c021248a003a00bc017003200b403e83a28033005c0018019088a007e03e802c8033005c016807d004200b4331837100320d2417c844d0ce20a9480a88431092409c3f28803216a0b0c08583a90ade0b4c07f40198cc60dc49db8101051e15d40e883250ce251cca8280c9054a1c449238219087a0b0c807900a802f0084016801f002e000c00c866300124914234866b08120ea4a718284803f04ec05f801f004200b403080290a8605fc0674029800600b4033800f050a491421f8671057e00a49e882aa80cf000c016867b0cea04e41719245028611a2030c0610a3a0b142268003072e0de442490ff296e530c21b93b7080101864fe83e8803f007c023c00308c1007e01082e90a3a0184154861d027600b405f86630656011c073834b276e007c92282ca808f00b402380f713ea150c33a832c80c3175430e802105d204ec28e80bf00c2039c1a593b7094a0d9c0f18f3114390186016804701ee175a023c2e9027610cc0988293010a0ffc4f08a090fde407408084cf0fc61fe41a58a0b012a0b940a4402180b200b488b8067005a000c023853908c20f8401082cb1d3e19c41544021808e000c1e4846106da00c48d687c90f9a43fc010834b276e04041dc82d702ea02142194021808e0184016800308c2039c1a3933f028a49cc0104067892600b41f0840b0606185c32485390006438c0118025027e16ac8a9857f0cc24cdc95281010d82174c060858511810186023802309be019c0308065854a000c338844480c300b429c813f00b1011e0118047005a14e41f08003088a198c1b88671054a3a7ca5882c2808f018401685390926008c1f08059008e4b6405f91ad0f9a43fc03280d901ee040402b839500f6076c3b08841291a02c42f7812f067a195a03dc02d08160f740a28a29020a1424191823b146d01960168061235a1f2442291750cc1018602c802d0a720ddc00183e1008e3a7c23494c313fa0a2c3048406808f0ddc0238003005a04e4a6189fd00c218241fa4047800600b420585390926438c032849d00b2113489a87c90f9a1f8442f94c10a660e5c023828480cb175401683e100060ddc011856d00b2495406c80bf0cc2045c31c9053104a1b0c0ed884d0dd604ac53b85e5009500b6016802300fd00b6032802d03be066202dc05d00b501ce226809280cf0e8c01182e880b301642ea803d0056000c331801908f5016602c8065810200aa02cc03d00560164001805f8cc611ea02cc05900be0eac88b405f803200aa02cc03d005607d401580030cc600f4015847b08c2008c222840b00aa538c1d48469235a1f243f080bf29820e5c0bf80f70c12155c090819505350156335828480a70f9421440458382097414680610dbe0ee201ec02b0006198c0228053007a000c331821b004a43340fc8a452b820a6c2b481d12a060a0a029c02b008a000c3318461089e129c22c90cf1086014c22280bf2979014e33180030046002492b8282808b00ac02a80ef00a6011202ac02b00a6036402a80030cc6495423040558056198c00184450242086c2248059053605c489a8a450271014e06c8663000603ec07a83970cc6000c222821b08924544add918708c21f943f180090f9a1ff45e99135050a1b7c09c402b802e0dbc224802b00a6110c07d80f506e202d4207405381b2000c15e871d02b6103c077850706e100ae00b800303e2014c03e802a80a707c40298003057a005c1b781f107ca4024151820903a201942248251045a04ec294813d01d2530c05f840f00be0cac4fa89f100aa5704212810d017100ae1b8836f057a07c4221871d068e044c07580b70ce200ac195837d0dbe0aba032c2af000619c415e405f93ca2a2403e939e802f07c400b805380fa0dc200bc003057a) (ReplayFast.packedGroup 6 0x36004801f005204ec00a83eb21d2166435f928b017e0ac40d9800d020606d4007400d83061dcc166820f2c2e28c418587350622011c409800c8003000c0628031004e000c014813b002a00e402086631d9e0fac35f928b01520b3c21e93b70096491404387c90f9a0ff41a380e70fc243fc00880010a7605146248017020a0efc0ce9462808300a409d801507d600940e581d90cc613ac2cc86bf251602a4167843d276e49148d6808707fa1f243e680e709261f8481f90ff013a310462490e125ba02241df4031800603140018039005204ec00a8027006202bc1f5802502e6198c02587c9100a40fc1019541031a13ac2b482630712021c1d380a9059e1cec080924519fa0472018c1d1015d009e33a8039000600a409d80150632009c018866307f100c627084cb005204ec00a83eb003e00c40ec8361251600dc05f8555026e02ec22f8a73145e083c1aa403189c2132c0ef867106c200dc004845f0eae0e3a013c26d03a205cc33183f900920a9c1b6803100821f2481f82d7290a4b74042821905660e3c01381de8093138418b867106c100e600181f9005200e4105820903fe021c12f833b00364edc86682fd06a203d409e83d0807307e401c8c830936140486681fd02424edc07a846b01520f04add87e50f9a46b489a804d0955011e51482491419001600f800480170814005404581c6056a021c01f028100de00f95e2806b00dc01a403f80221432003c003000d005e14480172142432a01ec1010e76582a01dc617014900e60148446800313dc000403780c6000201ac2eb000100be0e78000805b29c4000402980920002013d453000100860368000803f1064000401b80ee000200cc1290001005e0968000802701c40004011882e0002005c48f0015003e4fb862113f5003600781350019003e53b8623146500365128623148d002e38e860b056a07dc45288850c4e428c25c4009800201e40008357082e127c09490e52696008c024801500120504005802528d6518c32e93b480170004094841728de01d2004c00100460d5c0248015093e04a420b815907d600940048a71015a555c06b80f5033a2ab4144822b214200149a640098002008c24f815906ae012400a8129082e002403a8acf006a0ed4850934c8013000424f841700460d5c024801507d60c0c30b8013025243949a5822b001207e486680f5010e0674105805101ae140400d82568013000410c849f082e008c1ab8049002a0fac181860702b2118c005836908ca002418f400b86ae008c08780010432127c20b802306ae012400a83eb0606181c33881d9093611ac02580e908920382004c0e90892165c0918874800b196c32b83cf0bd60e2a001c079000300240008003001a0e12001c009000200b400580050dbe0dfc001802e800b002c016800900460004133806f202a0ea442683c5025646b2000c00b0046003c032800b001e0004002813900b200b41f286490a52112401180bf01d2495415480110ace14fc7a7933305561c5453c87951b5500160078001001601641ab813d07e9000600584df00021f943f087cd10ea075402540018a5203a42248f590ffa4e8c04f8321049a56ec18a8827013a001400080830f9e1f3414a811910be1fdc16f86cd0492176c12081b904e90046016800b0816002417b8052801f00b400580230012016405f83e5001e04fc74f845922be0b0ca5883a2801f002c02c802d07ca19240018023017e1754004853f002e11649998377148a0eac00786b70ad20044016853f09be03a400c8285008a0afc13782b880334d6423481a7267d005e016800b004602fc00b80e90a7e143c0018449003219d499f85670ff64bcc2304019889203a4016856724aa0cb200bc02d001614fc001802300230eb433a8444801700640058017089a007c00885110912175400180ed01d200f48678197109257cc42f8485004e1e1c010802d000601f422240278e220a0c38a802d05720c4c192821f00d1008686788490fca10d409a8099000210fa00fc02d07ca000c171811507d221cc0768561185a0bd421a825c8033002c00b800300320084008801e80430044171401981d200b403e8064802f00b40048017070a0b9c0058377202a210c8138803078a0ea403e806e802f0024006c0030071002e004800b001a00240058267005a000c23d8017078a044401b4017a48a0b9a005c017007a000c004802d0032009400595af26b61b1c307400b8042065c234802d004e0eac005934c804300b401083ab00510066016801907560e940138029803e0b8a013c19708d219c41634019805a10341ef8303269a008435b8511003200b420680090d8e116c217800b08d204441ce813900fa192c0ec8445017e298c52d80e909d2088a005c0190042112400486b70d1a15a401683df00fa19c40139157054a03a4283800b069a30b41fa4027805a0444522831305860a2c0ff81d10669008600c802d06020b8c088801f8ce20bba00cc02d0062065c17a82e300320bbc522825d00861f3c35b856928f100660cb867105c5005e1748047003e002422c8073074603a48dc887b203a0ffc21980170a0e0d2a00bc0f5017e27c2007c009005a000c0ae400d8006017c1b740098042005c004800d005a0eac09f8111269a00b4206845308aa12f496486190c2e12c4922848b0496))) (q (ReplayFast.packedGroup 4 0x14000800300720034011800905fa042c00783ed01c6002c043820f017e56ec02287e50e221f3489a83690b3228c2007c02317c612d401b80f8801b000c0ef80058002000c00d846e8003000c01c80010936001400684ad02e600a409d8015006a12ac92291ad005612443e483c1207e00240f6400d805204ec00a83eb0d7e4a2c255843d235a49143e484910fc240fc62483c10012006427780a91812518a002c003000212bc002866709dd001609d80bf000600e4000800503c6007c25781d909ca320c014813b002a0fac0128177141a03a406d821708d60f0424c80330086185c26d838a800b12bc0ec8029027600541f58005226a1f3487f800d010e0d1c07393a9028a03c4939846a801b4edc616846b0eae0f02002c4af0cf6120a000c039000600a409d8015004e0004006829f001e002409d80bf000a06cc008817703a20ec409e8228802300ec016876107d60094008824f0cae0f6c0dd81810042004c01f80b303d500462f985ed071100160168761004a21041588013000a4d32007c001004e00e4001802902760054006829f00120fac79881e3001e14ec01e8217017e2832007c1e31e6204ec0d980bf02ed00360018039004e00043b9801d0ce200a409d8015001a00241fb835b09ce04f42328393005e076c605846d0769) (q (ReplayFast.packedGroup 1 0x1400080030016006c17e826502e6198c271800d05e200ac922810b0012112a006c66309c62f8c18b80f880170004001800b000a006c33184e28017) (ReplayFast.packedGroup 0 0x380030052000400d80148003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39140 : (runProg 6 (evenMask 217) (s39140,get4 s39140 0) p39140).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1047 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1060 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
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
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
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
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4075 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4423 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 46] [58] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h4 h8 h10 h24 h36 h38 h44 h56 h68 h70 h72 h74 h85 h108
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u10 (R u4 (R u1 Z37 1) 4) 10)
  have u6 := (R u70 Z247 70)
  have u12 := (R u44 (R u10 (R u4 Z580 4) 10) 44)
  have u88 := (R u24 Z1201 24)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u70 (R u65 Z227 65) 70) 101)
  have good : Claims4 f s39140 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3475,Z7851,(R u1 Z9 1)⟩,⟨Z1100,(R Z4922 u12 12),Z1100,Z1100⟩,⟨(R u37 Z1971 37),Z6370,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R Z2696 u120 120),Z7434,(R Z2696 u120 120),(R Z2696 u120 120)⟩⟩,⟨⟨Z406,Z3746,Z406,Z406⟩,⟨(R u91 Z1383 91),Z5060,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u44 Z2235 44),Z6616,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u56 Z2880 56),Z7525,(R u56 Z2880 56),(R u56 Z2880 56)⟩⟩,⟨⟨(R u70 Z717 70),(R Z4152 u36 36),(R u70 Z717 70),(R u70 Z717 70)⟩,⟨Z1537,(R Z5363 u36 36),Z1537,Z1537⟩,⟨Z2427,Z7123,Z2427,Z2427⟩,⟨(R u121 Z3137 121),(R Z7619 u85 85),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R Z878 u85 85),Z4496,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1752,Z5752,Z1752,Z1752⟩,⟨Z2567,(R Z7330 u85 85),Z2567,Z2567⟩,⟨(R u56 Z3272 56),Z7755,(R u56 Z3272 56),(R u56 Z3272 56)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3550,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u24 Z1152 24),(R Z4949 u12 12),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R Z6434 u85 85),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R u56 Z2764 56),Z7453,(R u56 Z2764 56),(R u56 Z2764 56)⟩⟩,⟨⟨(R u27 Z531 27),Z3811,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1422 91),Z5090,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u101 Z2320 101),(R Z7055 u85 85),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z2944 121),Z7543,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z759,Z4256,Z759,Z759⟩,⟨(R u27 Z1559 27),Z5390,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2444,Z7141,Z2444,Z2444⟩,⟨Z3180,Z7691,Z3180,Z3180⟩⟩,⟨⟨Z922,(R Z4580 u36 36),Z922,Z922⟩,⟨Z1814,Z6138,Z1814,Z1814⟩,⟨Z2587,Z7361,Z2587,Z2587⟩,⟨Z3296,Z7773,Z3296,Z3296⟩⟩⟩,⟨⟨⟨(R (R (R u4 (R Z162 u2 2) 4) u8 8) u12 12),Z3620,(R (R (R u4 (R Z162 u2 2) 4) u8 8) u12 12),(R (R (R u4 (R Z162 u2 2) 4) u8 8) u12 12)⟩,⟨(R u56 (R u24 Z1210 24) 56),(R (R Z4981 u12 12) u36 36),(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨(R u44 Z2119 44),Z6522,(R u44 Z2119 44),(R u44 Z2119 44)⟩,⟨Z2806,Z7477,Z2806,Z2806⟩⟩,⟨⟨Z618,Z3874,Z618,Z618⟩,⟨Z1483,(R Z5149 u36 36),Z1483,Z1483⟩,⟨Z2361,Z7074,Z2361,Z2361⟩,⟨(R u121 Z2977 121),Z7566,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z787,Z4324,Z787,Z787⟩,⟨(R u91 Z1598 91),Z5436,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2471,Z7164,Z2471,Z2471⟩,⟨Z3203,Z7709,Z3203,Z3203⟩⟩,⟨⟨(R u91 Z977 91),Z4648,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1882 37),(R Z6242 u85 85),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2627,Z7385,Z2627,Z2627⟩,⟨Z3326,Z7796,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R Z321 u8 8),Z3668,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u10 Z1321 10),(R (R Z5019 u12 12) u36 36),(R u10 Z1321 10),(R u10 Z1321 10)⟩,⟨(R (R Z2169 u74 74) u108 108),Z6562,(R (R Z2169 u74 74) u108 108),(R (R Z2169 u74 74) u108 108)⟩,⟨(R u56 Z2861 56),(R Z7495 u85 85),(R u56 Z2861 56),(R u56 Z2861 56)⟩⟩,⟨⟨(R u10 Z677 10),(R Z4075 u12 12),(R u10 Z677 10),(R u10 Z677 10)⟩,⟨Z1511,Z5320,Z1511,Z1511⟩,⟨Z2388,Z7093,Z2388,Z2388⟩,⟨(R u44 Z3069 44),(R Z7595 u85 85),(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨(R u72 Z817 72),Z4420,(R u72 Z817 72),(R u72 Z817 72)⟩,⟨Z1655,(R Z5588 u36 36),Z1655,Z1655⟩,⟨(R u121 Z2525 121),Z7302,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3245,Z7731,Z3245,Z3245⟩⟩,⟨⟨(R Z1037 u88 88),(R Z4904 u12 12),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u101 Z1933 101),Z6316,(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨(R u56 Z2660 56),Z7405,(R u56 Z2660 56),(R u56 Z2660 56)⟩,⟨Z3413,Z7833,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3493,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u24 Z1108 24),(R Z4930 u12 12),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u101 Z1985 101),Z6388,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨(R u37 Z2703 37),Z7440,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u65 Z443 65),Z3756,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1388 91),Z5073,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u37 Z2278 37),Z6624,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2930 121),Z7529,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z728,Z4180,Z728,Z728⟩,⟨Z1541,Z5370,Z1541,Z1541⟩,⟨Z2432,Z7127,Z2432,Z2432⟩,⟨(R u121 Z3144 121),(R Z7623 u85 85),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z898,Z4524,Z898,Z898⟩,⟨Z1761,Z5851,Z1761,Z1761⟩,⟨Z2573,Z7345,Z2573,Z2573⟩,⟨Z3276,Z7759,Z3276,Z3276⟩⟩⟩,⟨⟨⟨Z88,Z3574,Z88,Z88⟩,⟨Z1193,(R Z4955 u12 12),Z1193,Z1193⟩,⟨(R Z2058 u120 120),Z6494,(R Z2058 u120 120),(R Z2058 u120 120)⟩,⟨Z2784,Z7458,Z2784,Z2784⟩⟩,⟨⟨(R u91 Z548 91),Z3829,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1426 91),Z5095,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2341,Z7060,Z2341,Z2341⟩,⟨(R u57 Z2948 57),Z7553,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z765,Z4272,Z765,Z765⟩,⟨(R u27 Z1570 27),Z5401,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u44 Z2448 44),Z7146,(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3188,Z7695,Z3188,Z3188⟩⟩,⟨⟨Z930,Z4596,Z930,Z930⟩,⟨Z1850,Z6152,Z1850,Z1850⟩,⟨Z2591,Z7366,Z2591,Z2591⟩,⟨Z3303,Z7783,Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R (R (R (R u4 Z166 4) u8 8) u12 12) u36 36),Z3637,(R (R (R (R u4 Z166 4) u8 8) u12 12) u36 36),(R (R (R (R u4 Z166 4) u8 8) u12 12) u36 36)⟩,⟨(R u56 (R u24 Z1219 24) 56),(R Z4988 u12 12),(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,⟨(R u44 (R u10 Z2130 10) 44),Z6532,(R u44 (R u10 Z2130 10) 44),(R u44 (R u10 Z2130 10) 44)⟩,⟨Z2824,Z7481,Z2824,Z2824⟩⟩,⟨⟨Z642,Z3880,Z642,Z642⟩,⟨(R Z1498 u85 85),Z5210,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2367,Z7079,Z2367,Z2367⟩,⟨(R u121 Z2981 121),(R Z7582 u85 85),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z800 u12 12),Z4344,(R Z800 u12 12),(R Z800 u12 12)⟩,⟨(R u24 Z1621 24),Z5447,(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨Z2481,Z7168,Z2481,Z2481⟩,⟨Z3207,Z7719,Z3207,Z3207⟩⟩,⟨⟨Z985,Z4668,Z985,Z985⟩,⟨(R u101 Z1889 101),Z6262,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2639,Z7389,Z2639,Z2639⟩,⟨Z3352,Z7806,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z326,Z3691,Z326,Z326⟩,⟨(R Z1354 u74 74),(R Z5026 u12 12),(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R u44 Z2179 44),Z6583,(R u44 Z2179 44),(R u44 Z2179 44)⟩,⟨(R u56 Z2867 56),(R Z7499 u85 85),(R u56 Z2867 56),(R u56 Z2867 56)⟩⟩,⟨⟨(R u10 Z684 10),(R Z4088 u12 12),(R u10 Z684 10),(R u10 Z684 10)⟩,⟨Z1516,Z5327,Z1516,Z1516⟩,⟨Z2401,(R Z7098 u85 85),Z2401,Z2401⟩,⟨Z3096,(R Z7600 u85 85),Z3096,Z3096⟩⟩,⟨⟨(R u72 Z821 72),(R Z4432 u36 36),(R u72 Z821 72),(R u72 Z821 72)⟩,⟨Z1659,Z5607,Z1659,Z1659⟩,⟨Z2541,Z7306,Z2541,Z2541⟩,⟨Z3258,Z7736,Z3258,Z3258⟩⟩,⟨⟨Z1044,(R Z4908 u12 12),Z1044,Z1044⟩,⟨(R u101 Z1937 101),Z6334,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2675,Z7409,Z2675,Z2675⟩,⟨Z3420,Z7837,Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3517,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1139,(R Z4939 u12 12),Z1139,Z1139⟩,⟨(R u101 Z1996 101),Z6400,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u101 Z2729 101),Z7444,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u10 Z469 10),Z3780,(R u10 Z469 10),(R u10 Z469 10)⟩,⟨(R u91 Z1392 91),Z5077,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u37 Z2291 37),Z6666,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2934 121),Z7534,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z735,Z4200,Z735,Z735⟩,⟨Z1545,(R Z5376 u36 36),Z1545,Z1545⟩,⟨(R u44 Z2436 44),Z7132,(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3158,(R Z7627 u85 85),Z3158,Z3158⟩⟩,⟨⟨(R Z907 u2 2),Z4544,(R Z907 u2 2),(R Z907 u2 2)⟩,⟨(R Z1788 u36 36),Z6108,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2579,Z7351,Z2579,Z2579⟩,⟨Z3280,Z7764,Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3591,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R (R Z1197 u85 85) u88 88),(R Z4960 u12 12),(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨(R u121 Z2096 121),Z6501,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2797,Z7463,Z2797,Z2797⟩⟩,⟨⟨(R u91 Z557 91),Z3854,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1430 91),(R Z5117 u36 36),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2350 u38 38),Z7065,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u57 Z2952 57),Z7557,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z772,Z4288,Z772,Z772⟩,⟨(R u91 Z1584 91),Z5409,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u44 Z2452 44),Z7150,(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3195,Z7700,Z3195,Z3195⟩⟩,⟨⟨Z934,Z4616,Z934,Z934⟩,⟨(R Z1867 u68 68),Z6162,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨Z2600,Z7371,Z2600,Z2600⟩,⟨(R Z3312 u120 120),Z7787,(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z213 1) 37),Z3644,(R u37 (R u1 Z213 1) 37),(R u37 (R u1 Z213 1) 37)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5003 u12 12),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u10 Z2137 10),Z6540,(R u10 Z2137 10),(R u10 Z2137 10)⟩,⟨Z2850,Z7485,Z2850,Z2850⟩⟩,⟨⟨(R Z666 u69 69),Z3886,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1502,Z5236,Z1502,Z1502⟩,⟨Z2374,Z7084,Z2374,Z2374⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7586 u85 85),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u72 Z805 72),Z4364,(R u72 Z805 72),(R u72 Z805 72)⟩,⟨Z1629,Z5461,Z1629,Z1629⟩,⟨Z2485,Z7172,Z2485,Z2485⟩,⟨Z3211,Z7723,Z3211,Z3211⟩⟩,⟨⟨(R u24 (R u4 Z1001 4) 24),Z4688,(R u24 (R u4 Z1001 4) 24),(R u24 (R u4 Z1001 4) 24)⟩,⟨(R u101 Z1894 101),Z6288,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2645,Z7394,Z2645,Z2645⟩,⟨Z3359,Z7810,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u72 Z334 72),Z3718,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R Z1358 u74 74),(R Z5039 u12 12),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R Z2217 u108 108),Z6596,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u56 (R u24 Z2872 24) 56),Z7516,(R u56 (R u24 Z2872 24) 56),(R u56 (R u24 Z2872 24) 56)⟩⟩,⟨⟨Z700,(R Z4104 u12 12),Z700,Z700⟩,⟨Z1526,Z5340,Z1526,Z1526⟩,⟨Z2411,(R Z7103 u85 85),Z2411,Z2411⟩,⟨(R Z3102 u108 108),(R Z7604 u85 85),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u1 Z833 1),Z4452,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5667 u36 36),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2557,Z7312,Z2557,Z2557⟩,⟨Z3263,Z7740,Z3263,Z3263⟩⟩,⟨⟨Z1063,(R Z4912 u12 12),Z1063,Z1063⟩,⟨(R u101 (R u70 Z1941 70) 101),Z6344,(R u101 (R u70 Z1941 70) 101),(R u101 (R u70 Z1941 70) 101)⟩,⟨Z2682,(R Z7414 u85 85),Z2682,Z2682⟩,⟨Z3446,Z7841,Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3524,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1148,(R Z4943 u12 12),Z1148,Z1148⟩,⟨(R u101 Z2000 101),(R Z6414 u85 85),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u101 Z2740 101),Z7449,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R (R u10 (R Z483 u2 2) 10) u12 12),Z3787,(R (R u10 (R Z483 u2 2) 10) u12 12),(R (R u10 (R Z483 u2 2) 10) u12 12)⟩,⟨(R u27 Z1398 27),Z5082,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u101 Z2311 101),Z6704,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z2940 121),Z7538,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z750,Z4224,Z750,Z750⟩,⟨Z1550,(R Z5381 u36 36),Z1550,Z1550⟩,⟨(R u44 Z2440 44),Z7136,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3174,(R Z7631 u85 85),Z3174,Z3174⟩⟩,⟨⟨Z913,(R Z4560 u36 36),Z913,Z913⟩,⟨Z1801,(R Z6120 u85 85),Z1801,Z1801⟩,⟨Z2583,Z7357,Z2583,Z2583⟩,⟨(R u56 Z3284 56),Z7768,(R u56 Z3284 56),(R u56 Z3284 56)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3604,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 Z1203 24),(R (R Z4969 u12 12) u36 36),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u121 Z2109 121),Z6510,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R Z2802 u120 120),Z7467,(R Z2802 u120 120),(R Z2802 u120 120)⟩⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z3862,(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨Z1467,(R Z5138 u36 36),Z1467,Z1467⟩,⟨(R Z2354 u38 38),(R Z7069 u85 85),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u121 Z2973 121),Z7562,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z776,Z4308,Z776,Z776⟩,⟨(R u91 Z1591 91),(R Z5421 u36 36),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2463,Z7160,Z2463,Z2463⟩,⟨Z3199,Z7704,Z3199,Z3199⟩⟩,⟨⟨Z959,Z4628,Z959,Z959⟩,⟨(R u37 Z1878 37),Z6233,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2616,Z7375,Z2616,Z2616⟩,⟨Z3317,Z7792,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u72 (R u70 Z289 70) 72),Z3661,(R u72 (R u70 Z289 70) 72),(R u72 (R u70 Z289 70) 72)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z5012 u12 12) u36 36),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R (R Z2165 u74 74) u108 108),Z6554,(R (R Z2165 u74 74) u108 108),(R (R Z2165 u74 74) u108 108)⟩,⟨(R Z2855 u120 120),(R Z7490 u85 85),(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨Z671,(R Z4060 u12 12),Z671,Z671⟩,⟨Z1506,Z5314,Z1506,Z1506⟩,⟨Z2379,Z7089,Z2379,Z2379⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7591 u85 85),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u72 Z811 72),(R Z4384 u36 36),(R u72 Z811 72),(R u72 Z811 72)⟩,⟨Z1648,Z5493,Z1648,Z1648⟩,⟨(R u57 Z2499 57),Z7297,(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3234,Z7727,Z3234,Z3234⟩⟩,⟨⟨(R u24 (R u4 Z1008 4) 24),Z4708,(R u24 (R u4 Z1008 4) 24),(R u24 (R u4 Z1008 4) 24)⟩,⟨(R u101 Z1899 101),Z6306,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2651,(R Z7398 u85 85),Z2651,Z2651⟩,⟨Z3386,Z7814,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u72 (R u70 Z383 70) 72),Z3729,(R u72 (R u70 Z383 70) 72),(R u72 (R u70 Z383 70) 72)⟩,⟨(R u91 Z1379 91),(R Z5054 u12 12),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2222,Z6610,Z2222,Z2222⟩,⟨(R u56 Z2876 56),Z7520,(R u56 Z2876 56),(R u56 Z2876 56)⟩⟩,⟨⟨Z707,Z4136,Z707,Z707⟩,⟨Z1530,Z5352,Z1530,Z1530⟩,⟨Z2418,Z7118,Z2418,Z2418⟩,⟨(R u57 Z3112 57),(R Z7609 u85 85),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u1 Z849 1),Z4472,(R u1 Z849 1),(R u1 Z849 1)⟩,⟨(R (R (R Z1734 u2 2) u36 36) u38 38),Z5736,(R (R (R Z1734 u2 2) u36 36) u38 38),(R (R (R Z1734 u2 2) u36 36) u38 38)⟩,⟨Z2562,(R Z7324 u85 85),Z2562,Z2562⟩,⟨Z3268,Z7745,Z3268,Z3268⟩⟩,⟨⟨Z1095,(R Z4918 u12 12),Z1095,Z1095⟩,⟨(R u37 Z1961 37),Z6362,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2689,(R Z7419 u85 85),Z2689,Z2689⟩,⟨Z3469,Z7847,Z3469,Z3469⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3488,Z7852,(R u1 Z10 1)⟩,⟨Z1102,(R Z4926 u12 12),Z1102,Z1102⟩,⟨(R u37 Z1972 37),Z6372,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R Z2698 u120 120),Z7435,(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z3747,(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨(R u91 Z1384 91),Z5062,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u44 (R (R Z2245 u12 12) u36 36) 44),Z6618,(R u44 (R (R Z2245 u12 12) u36 36) 44),(R u44 (R (R Z2245 u12 12) u36 36) 44)⟩,⟨(R u57 Z2916 57),Z7526,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z720 u74 74),Z4156,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1538,Z5364,Z1538,Z1538⟩,⟨Z2429,Z7124,Z2429,Z2429⟩,⟨(R u121 Z3138 121),(R Z7620 u85 85),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z883,Z4512,Z883,Z883⟩,⟨Z1754,(R Z5776 u36 36),Z1754,Z1754⟩,⟨Z2568,(R Z7331 u85 85),Z2568,Z2568⟩,⟨(R u56 Z3273 56),Z7756,(R u56 Z3273 56),(R u56 Z3273 56)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3564,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u24 Z1155 24),(R Z4952 u12 12),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u72 Z2044 72),(R Z6438 u85 85),(R u72 Z2044 72),(R u72 Z2044 72)⟩,⟨(R u56 Z2766 56),Z7455,(R u56 Z2766 56),(R u56 Z2766 56)⟩⟩,⟨⟨(R u91 Z541 91),Z3813,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1423 91),Z5091,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u101 Z2322 101),Z7057,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z2945 121),Z7544,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z760,Z4260,Z760,Z760⟩,⟨(R u27 Z1560 27),Z5394,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2445,Z7142,Z2445,Z2445⟩,⟨Z3181,Z7692,Z3181,Z3181⟩⟩,⟨⟨Z924,(R Z4584 u36 36),Z924,Z924⟩,⟨Z1817,Z6140,Z1817,Z1817⟩,⟨Z2588,Z7362,Z2588,Z2588⟩,⟨Z3297,Z7774,Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R (R (R (R u4 (R Z163 u2 2) 4) u8 8) u12 12) u36 36),Z3632,(R (R (R (R u4 (R Z163 u2 2) 4) u8 8) u12 12) u36 36),(R (R (R (R u4 (R Z163 u2 2) 4) u8 8) u12 12) u36 36)⟩,⟨(R u24 Z1212 24),(R Z4982 u12 12),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2122,Z6524,Z2122,Z2122⟩,⟨(R u56 Z2811 56),Z7478,(R u56 Z2811 56),(R u56 Z2811 56)⟩⟩,⟨⟨Z621,Z3875,Z621,Z621⟩,⟨(R Z1494 u85 85),(R Z5154 u36 36),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2362,Z7076,Z2362,Z2362⟩,⟨(R u121 Z2978 121),(R Z7578 u85 85),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z793,Z4328,Z793,Z793⟩,⟨Z1606,Z5441,Z1606,Z1606⟩,⟨Z2475,Z7165,Z2475,Z2475⟩,⟨Z3204,Z7710,Z3204,Z3204⟩⟩,⟨⟨(R u91 Z979 91),Z4652,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 Z1883 37),Z6250,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2630,Z7386,Z2630,Z2630⟩,⟨Z3327,Z7803,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R Z322 u8 8),Z3670,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u10 Z1324 10),(R (R Z5020 u12 12) u36 36),(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨Z2170,Z6564,Z2170,Z2170⟩,⟨(R u56 (R u24 Z2863 24) 56),(R Z7496 u85 85),(R u56 (R u24 Z2863 24) 56),(R u56 (R u24 Z2863 24) 56)⟩⟩,⟨⟨(R u10 Z678 10),(R Z4076 u12 12),(R u10 Z678 10),(R u10 Z678 10)⟩,⟨Z1512,Z5322,Z1512,Z1512⟩,⟨Z2389,Z7094,Z2389,Z2389⟩,⟨Z3074,(R Z7596 u85 85),Z3074,Z3074⟩⟩,⟨⟨(R u72 Z818 72),Z4423,(R u72 Z818 72),(R u72 Z818 72)⟩,⟨(R Z1656 u88 88),Z5596,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u121 Z2529 121),Z7303,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3246,Z7732,Z3246,Z3246⟩⟩,⟨⟨(R (R Z1038 u68 68) u88 88),(R Z4905 u12 12),(R (R Z1038 u68 68) u88 88),(R (R Z1038 u68 68) u88 88)⟩,⟨(R u101 Z1934 101),Z6318,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨Z2662,Z7406,Z2662,Z2662⟩,⟨Z3415,Z7834,Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3495,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,⟨(R u24 Z1110 24),(R Z4935 u12 12),(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨(R u101 Z1986 101),Z6390,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨(R u37 Z2710 37),Z7441,(R u37 Z2710 37),(R u37 Z2710 37)⟩⟩,⟨⟨(R u65 Z450 65),Z3775,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1389 91),Z5074,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u37 Z2281 37),Z6626,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 Z2931 121),Z7530,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z729,Z4184,Z729,Z729⟩,⟨Z1542,(R Z5373 u36 36),Z1542,Z1542⟩,⟨Z2433,Z7128,Z2433,Z2433⟩,⟨(R u121 Z3149 121),(R Z7624 u85 85),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z901,Z4528,Z901,Z901⟩,⟨Z1763,Z5854,Z1763,Z1763⟩,⟨Z2574,Z7348,Z2574,Z2574⟩,⟨Z3277,Z7760,Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3575,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1194,(R (R Z4956 u12 12) u36 36),Z1194,Z1194⟩,⟨(R u57 Z2067 57),Z6496,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2786,Z7459,Z2786,Z2786⟩⟩,⟨⟨(R u91 Z550 91),Z3830,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1427 91),Z5102,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2342,Z7062,Z2342,Z2342⟩,⟨(R u57 Z2949 57),Z7554,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z768,(R Z4276 u36 36),Z768,Z768⟩,⟨(R u27 Z1571 27),Z5402,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2449,Z7147,Z2449,Z2449⟩,⟨Z3192,Z7696,Z3192,Z3192⟩⟩,⟨⟨Z931,Z4600,Z931,Z931⟩,⟨Z1856,Z6154,Z1856,Z1856⟩,⟨Z2592,Z7367,Z2592,Z2592⟩,⟨Z3306,Z7784,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R (R (R (R u4 (R Z167 u2 2) 4) u8 8) u12 12) u36 36),Z3639,(R (R (R (R u4 (R Z167 u2 2) 4) u8 8) u12 12) u36 36),(R (R (R (R u4 (R Z167 u2 2) 4) u8 8) u12 12) u36 36)⟩,⟨(R u24 (R Z1222 u8 8) 24),(R Z4991 u12 12),(R u24 (R Z1222 u8 8) 24),(R u24 (R Z1222 u8 8) 24)⟩,⟨(R u44 Z2131 44),Z6534,(R u44 Z2131 44),(R u44 Z2131 44)⟩,⟨Z2843,Z7482,Z2843,Z2843⟩⟩,⟨⟨Z643,Z3881,Z643,Z643⟩,⟨(R Z1499 u85 85),Z5211,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2368,Z7080,Z2368,Z2368⟩,⟨(R u121 Z2982 121),(R Z7583 u85 85),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z801 u8 8),Z4348,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1622,Z5452,Z1622,Z1622⟩,⟨(R Z2482 u108 108),Z7169,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3208,Z7720,Z3208,Z3208⟩⟩,⟨⟨Z989,Z4672,Z989,Z989⟩,⟨(R u101 Z1890 101),Z6264,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2641,Z7390,Z2641,Z2641⟩,⟨Z3353,Z7807,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u72 Z331 72),Z3692,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1355,(R Z5029 u12 12),Z1355,Z1355⟩,⟨Z2196,Z6586,Z2196,Z2196⟩,⟨(R u56 (R u24 Z2868 24) 56),Z7512,(R u56 (R u24 Z2868 24) 56),(R u56 (R u24 Z2868 24) 56)⟩⟩,⟨⟨Z687,(R Z4092 u12 12),Z687,Z687⟩,⟨Z1518,Z5328,Z1518,Z1518⟩,⟨Z2404,(R Z7099 u85 85),Z2404,Z2404⟩,⟨(R Z3099 u108 108),(R Z7601 u85 85),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z822,Z4440,Z822,Z822⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5612 u36 36),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2551,(R Z7307 u85 85),Z2551,Z2551⟩,⟨Z3259,Z7737,Z3259,Z3259⟩⟩,⟨⟨Z1047,(R Z4909 u12 12),Z1047,Z1047⟩,⟨(R u101 (R u70 Z1938 70) 101),Z6338,(R u101 (R u70 Z1938 70) 101),(R u101 (R u70 Z1938 70) 101)⟩,⟨Z2676,Z7410,Z2676,Z2676⟩,⟨Z3441,Z7838,Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3519,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u70 Z1140 70),(R Z4940 u12 12),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R u101 Z1997 101),(R Z6406 u85 85),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u101 Z2732 101),Z7445,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u10 Z478 10),Z3783,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R u91 Z1393 91),(R Z5078 u36 36),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u101 Z2304 101),Z6678,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z2935 121),Z7535,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z738,Z4204,Z738,Z738⟩,⟨Z1546,(R Z5377 u36 36),Z1546,Z1546⟩,⟨Z2437,Z7133,Z2437,Z2437⟩,⟨Z3166,(R Z7628 u85 85),Z3166,Z3166⟩⟩,⟨⟨(R Z908 u2 2),Z4548,(R Z908 u2 2),(R Z908 u2 2)⟩,⟨(R Z1789 u36 36),Z6110,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2580,Z7353,Z2580,Z2580⟩,⟨(R u56 Z3281 56),Z7765,(R u56 Z3281 56),(R u56 Z3281 56)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3598,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z1198 u85 85) u88 88),(R Z4963 u12 12),(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨(R u121 Z2100 121),Z6502,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2798,Z7464,Z2798,Z2798⟩⟩,⟨⟨(R u91 Z558 91),Z3858,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1447,Z5127,Z1447,Z1447⟩,⟨(R Z2351 u38 38),Z7066,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u57 Z2953 57),Z7558,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z773,Z4292,Z773,Z773⟩,⟨(R u91 Z1585 91),Z5418,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u44 Z2453 44),Z7151,(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨Z3196,Z7701,Z3196,Z3196⟩⟩,⟨⟨Z935,Z4620,Z935,Z935⟩,⟨(R (R Z1868 u68 68) u108 108),Z6164,(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨Z2601,Z7372,Z2601,Z2601⟩,⟨(R Z3314 u120 120),Z7788,(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩⟩,⟨⟨⟨(R u72 (R u70 Z284 70) 72),Z3645,(R u72 (R u70 Z284 70) 72),(R u72 (R u70 Z284 70) 72)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5005 u12 12),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2148,Z6546,Z2148,Z2148⟩,⟨Z2852,Z7486,Z2852,Z2852⟩⟩,⟨⟨(R Z668 u69 69),(R Z4052 u12 12),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1503,Z5247,Z1503,Z1503⟩,⟨Z2376,Z7085,Z2376,Z2376⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7587 u85 85),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z806,Z4368,Z806,Z806⟩,⟨Z1635,Z5462,Z1635,Z1635⟩,⟨(R Z2486 u108 108),Z7293,(R Z2486 u108 108),(R Z2486 u108 108)⟩,⟨Z3219,Z7724,Z3219,Z3219⟩⟩,⟨⟨(R u24 Z1002 24),Z4692,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u101 Z1895 101),Z6294,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2646,Z7395,Z2646,Z2646⟩,⟨Z3382,Z7811,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u72 Z335 72),Z3724,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R u27 Z1368 27),(R Z5040 u12 12),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R Z2219 u108 108),Z6606,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u56 Z2873 56),Z7517,(R u56 Z2873 56),(R u56 Z2873 56)⟩⟩,⟨⟨Z701,(R Z4112 u12 12),Z701,Z701⟩,⟨Z1527,Z5341,Z1527,Z1527⟩,⟨Z2414,(R Z7104 u85 85),Z2414,Z2414⟩,⟨(R Z3103 u108 108),(R Z7606 u85 85),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R u1 Z836 1),Z4460,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5670 u36 36),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2559,Z7316,Z2559,Z2559⟩,⟨Z3264,Z7742,Z3264,Z3264⟩⟩,⟨⟨Z1065,(R Z4913 u12 12),Z1065,Z1065⟩,⟨Z1958,Z6346,Z1958,Z1958⟩,⟨Z2683,(R Z7415 u85 85),Z2683,Z2683⟩,⟨Z3447,Z7842,Z3447,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3525,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u24 Z1149 24),(R Z4945 u12 12),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z2009,(R Z6418 u85 85),Z2009,Z2009⟩,⟨(R Z2748 u85 85),Z7450,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R u10 (R Z484 u2 2) 10),Z3789,(R u10 (R Z484 u2 2) 10),(R u10 (R Z484 u2 2) 10)⟩,⟨(R u27 Z1401 27),Z5085,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u101 Z2313 101),Z6712,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z2941 121),Z7540,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z751,Z4228,Z751,Z751⟩,⟨Z1551,Z5382,Z1551,Z1551⟩,⟨(R u44 Z2441 44),Z7137,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3175,(R Z7632 u85 85),Z3175,Z3175⟩⟩,⟨⟨Z916,(R Z4564 u36 36),Z916,Z916⟩,⟨Z1811,Z6130,Z1811,Z1811⟩,⟨Z2584,Z7358,Z2584,Z2584⟩,⟨Z3291,Z7770,Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3613,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u56 (R u24 Z1205 24) 56),(R Z4970 u12 12),(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨Z2112,Z6514,Z2112,Z2112⟩,⟨(R Z2803 u120 120),Z7474,(R Z2803 u120 120),(R Z2803 u120 120)⟩⟩,⟨⟨(R (R (R Z615 u68 68) u74 74) u108 108),Z3864,(R (R (R Z615 u68 68) u74 74) u108 108),(R (R (R Z615 u68 68) u74 74) u108 108)⟩,⟨Z1469,Z5139,Z1469,Z1469⟩,⟨(R Z2355 u38 38),Z7071,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u121 Z2974 121),Z7563,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z777,Z4312,Z777,Z777⟩,⟨(R u91 Z1592 91),Z5431,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2464,Z7161,Z2464,Z2464⟩,⟨Z3200,Z7706,Z3200,Z3200⟩⟩,⟨⟨(R u91 Z967 91),Z4632,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 Z1879 37),Z6234,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2621,Z7376,Z2621,Z2621⟩,⟨Z3319,Z7793,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u70 Z290 70),Z3663,(R u70 Z290 70),(R u70 Z290 70)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z5013 u12 12) u36 36),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R (R Z2166 u74 74) u108 108),Z6556,(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,⟨(R Z2856 u120 120),(R Z7491 u85 85),(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨(R u10 Z672 10),(R Z4064 u12 12),(R u10 Z672 10),(R u10 Z672 10)⟩,⟨Z1507,Z5315,Z1507,Z1507⟩,⟨Z2380,Z7090,Z2380,Z2380⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7592 u85 85),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u72 Z812 72),Z4404,(R u72 Z812 72),(R u72 Z812 72)⟩,⟨Z1651,(R Z5532 u36 36),Z1651,Z1651⟩,⟨(R u121 Z2516 121),Z7298,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3236,Z7728,Z3236,Z3236⟩⟩,⟨⟨Z1019,Z4724,Z1019,Z1019⟩,⟨(R u101 Z1901 101),Z6310,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u56 Z2652 56),Z7401,(R u56 Z2652 56),(R u56 Z2652 56)⟩,⟨Z3388,Z7815,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u72 Z388 72),Z3742,(R u72 Z388 72),(R u72 Z388 72)⟩,⟨(R u91 Z1380 91),Z5057,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u44 Z2224 44),Z6611,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u56 (R u24 Z2877 24) 56),Z7521,(R u56 (R u24 Z2877 24) 56),(R u56 (R u24 Z2877 24) 56)⟩⟩,⟨⟨(R u70 Z711 70),Z4140,(R u70 Z711 70),(R u70 Z711 70)⟩,⟨Z1533,(R Z5353 u36 36),Z1533,Z1533⟩,⟨Z2420,Z7119,Z2420,Z2420⟩,⟨(R u57 Z3118 57),(R Z7610 u85 85),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u65 Z859 65),(R Z4476 u36 36),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R (R (R Z1735 u2 2) u36 36) u38 38),Z5737,(R (R (R Z1735 u2 2) u36 36) u38 38),(R (R (R Z1735 u2 2) u36 36) u38 38)⟩,⟨Z2563,(R Z7326 u85 85),Z2563,Z2563⟩,⟨(R u56 Z3269 56),Z7746,(R u56 Z3269 56),(R u56 Z3269 56)⟩⟩,⟨⟨(R u24 Z1096 24),(R Z4919 u12 12),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R u37 Z1962 37),Z6364,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2693,(R Z7420 u85 85),Z2693,Z2693⟩,⟨Z3470,Z7848,Z3470,Z3470⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3489,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1104,(R (R Z4927 u12 12) u36 36),Z1104,Z1104⟩,⟨(R u37 Z1973 37),Z6378,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R Z2699 u120 120),Z7436,(R Z2699 u120 120),(R Z2699 u120 120)⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z3749,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨(R u91 Z1385 91),Z5067,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u44 (R (R Z2249 u12 12) u36 36) 44),Z6620,(R u44 (R (R Z2249 u12 12) u36 36) 44),(R u44 (R (R Z2249 u12 12) u36 36) 44)⟩,⟨(R u57 Z2923 57),Z7527,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z724,Z4164,Z724,Z724⟩,⟨Z1539,Z5365,Z1539,Z1539⟩,⟨Z2430,Z7125,Z2430,Z2430⟩,⟨(R u121 Z3142 121),(R Z7621 u85 85),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z894,(R Z4516 u36 36),Z894,Z894⟩,⟨Z1759,(R Z5780 u36 36),Z1759,Z1759⟩,⟨Z2570,Z7343,Z2570,Z2570⟩,⟨Z3274,Z7757,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3568,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u24 Z1158 24),(R Z4953 u12 12),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u72 Z2046 72),(R Z6440 u85 85),(R u72 Z2046 72),(R u72 Z2046 72)⟩,⟨(R u56 Z2768 56),Z7456,(R u56 Z2768 56),(R u56 Z2768 56)⟩⟩,⟨⟨(R u91 Z544 91),Z3817,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1424 91),(R Z5092 u36 36),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2325,Z7058,Z2325,Z2325⟩,⟨Z2946,Z7545,Z2946,Z2946⟩⟩,⟨⟨Z761,Z4264,Z761,Z761⟩,⟨(R u27 Z1565 27),Z5397,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u44 Z2446 44),Z7143,(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3186,Z7693,Z3186,Z3186⟩⟩,⟨⟨Z925,(R Z4588 u36 36),Z925,Z925⟩,⟨Z1845,Z6146,Z1845,Z1845⟩,⟨Z2589,Z7364,Z2589,Z2589⟩,⟨Z3300,Z7775,Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R (R (R u4 (R Z164 u2 2) 4) u8 8) u36 36),Z3633,(R (R (R u4 (R Z164 u2 2) 4) u8 8) u36 36),(R (R (R u4 (R Z164 u2 2) 4) u8 8) u36 36)⟩,⟨(R u56 (R u24 Z1214 24) 56),(R Z4984 u12 12),(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨(R u44 Z2128 44),Z6526,(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨(R u56 Z2813 56),Z7479,(R u56 Z2813 56),(R u56 Z2813 56)⟩⟩,⟨⟨Z639,Z3876,Z639,Z639⟩,⟨(R Z1495 u85 85),(R Z5155 u36 36),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2365,Z7077,Z2365,Z2365⟩,⟨(R u121 Z2979 121),(R Z7579 u85 85),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R (R Z798 u8 8) u12 12),(R Z4332 u36 36),(R (R Z798 u8 8) u12 12),(R (R Z798 u8 8) u12 12)⟩,⟨(R u24 Z1614 24),Z5443,(R u24 Z1614 24),(R u24 Z1614 24)⟩,⟨Z2476,Z7166,Z2476,Z2476⟩,⟨Z3205,Z7711,Z3205,Z3205⟩⟩,⟨⟨(R u91 Z980 91),Z4656,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1885 37),Z6254,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2632,Z7387,Z2632,Z2632⟩,⟨Z3339,Z7804,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R Z323 u8 8),Z3689,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1329,(R Z5021 u12 12),Z1329,Z1329⟩,⟨(R u44 Z2172 44),Z6570,(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨(R u56 Z2865 56),(R Z7497 u85 85),(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨Z681,(R Z4080 u12 12),Z681,Z681⟩,⟨Z1513,Z5324,Z1513,Z1513⟩,⟨Z2392,(R Z7096 u85 85),Z2392,Z2392⟩,⟨Z3089,(R Z7597 u85 85),Z3089,Z3089⟩⟩,⟨⟨Z819,Z4424,Z819,Z819⟩,⟨(R Z1657 u88 88),Z5600,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u121 Z2532 121),Z7304,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3251,Z7733,Z3251,Z3251⟩⟩,⟨⟨(R (R Z1040 u68 68) u88 88),(R Z4906 u12 12),(R (R Z1040 u68 68) u88 88),(R (R Z1040 u68 68) u88 88)⟩,⟨(R u101 (R u70 Z1935 70) 101),Z6320,(R u101 (R u70 Z1935 70) 101),(R u101 (R u70 Z1935 70) 101)⟩,⟨(R u56 Z2665 56),Z7407,(R u56 Z2665 56),(R u56 Z2665 56)⟩,⟨Z3417,Z7835,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3496,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1120 u6 6),(R Z4937 u12 12),(R Z1120 u6 6),(R Z1120 u6 6)⟩,⟨(R u101 Z1987 101),Z6394,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨(R u37 Z2716 37),Z7442,(R u37 Z2716 37),(R u37 Z2716 37)⟩⟩,⟨⟨(R Z455 u74 74),Z3776,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u91 Z1390 91),Z5075,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u37 Z2284 37),Z6628,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z2932 121),Z7531,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z732,Z4188,Z732,Z732⟩,⟨Z1543,(R Z5374 u36 36),Z1543,Z1543⟩,⟨Z2434,Z7129,Z2434,Z2434⟩,⟨(R u121 Z3150 121),(R Z7625 u85 85),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R Z904 u2 2),Z4532,(R Z904 u2 2),(R Z904 u2 2)⟩,⟨Z1765,Z5872,Z1765,Z1765⟩,⟨Z2577,Z7349,Z2577,Z2577⟩,⟨(R u56 Z3278 56),Z7761,(R u56 Z3278 56),(R u56 Z3278 56)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3579,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R (R Z1195 u85 85) u88 88),(R Z4957 u12 12),(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R u57 Z2074 57),Z6498,(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨Z2788,Z7460,Z2788,Z2788⟩⟩,⟨⟨(R u91 Z554 91),Z3835,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1428 91),Z5113,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2345,Z7063,Z2345,Z2345⟩,⟨(R u57 Z2950 57),Z7555,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z770,Z4280,Z770,Z770⟩,⟨(R u27 Z1572 27),Z5403,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2450,Z7148,Z2450,Z2450⟩,⟨Z3193,Z7697,Z3193,Z3193⟩⟩,⟨⟨Z932,Z4604,Z932,Z932⟩,⟨(R Z1865 u108 108),Z6158,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2593,Z7368,Z2593,Z2593⟩,⟨Z3309,Z7785,Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3641,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z4995 u12 12),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u44 (R u10 Z2132 10) 44),Z6536,(R u44 (R u10 Z2132 10) 44),(R u44 (R u10 Z2132 10) 44)⟩,⟨Z2845,Z7483,Z2845,Z2845⟩⟩,⟨⟨Z644,Z3882,Z644,Z644⟩,⟨Z1500,Z5220,Z1500,Z1500⟩,⟨Z2369,Z7081,Z2369,Z2369⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7584 u85 85),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R (R Z802 u8 8) u12 12),Z4352,(R (R Z802 u8 8) u12 12),(R (R Z802 u8 8) u12 12)⟩,⟨(R u24 Z1623 24),(R Z5454 u36 36),(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨(R Z2483 u108 108),Z7170,(R Z2483 u108 108),(R Z2483 u108 108)⟩,⟨Z3209,Z7721,Z3209,Z3209⟩⟩,⟨⟨Z993,Z4676,Z993,Z993⟩,⟨(R u101 Z1891 101),Z6282,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2642,Z7392,Z2642,Z2642⟩,⟨Z3355,Z7808,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u72 Z332 72),Z3694,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R Z1356 u74 74),(R Z5033 u12 12),(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2207,Z6588,Z2207,Z2207⟩,⟨(R u56 (R u24 Z2869 24) 56),Z7513,(R u56 (R u24 Z2869 24) 56),(R u56 (R u24 Z2869 24) 56)⟩⟩,⟨⟨(R u10 Z690 10),(R Z4096 u12 12),(R u10 Z690 10),(R u10 Z690 10)⟩,⟨Z1519,(R Z5330 u36 36),Z1519,Z1519⟩,⟨Z2406,(R Z7101 u85 85),Z2406,Z2406⟩,⟨Z3100,(R Z7602 u85 85),Z3100,Z3100⟩⟩,⟨⟨(R u72 Z823 72),Z4444,(R u72 Z823 72),(R u72 Z823 72)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5615 u36 36),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2553,Z7310,Z2553,Z2553⟩,⟨Z3260,Z7738,Z3260,Z3260⟩⟩,⟨⟨Z1053,(R Z4910 u12 12),Z1053,Z1053⟩,⟨(R u101 Z1939 101),Z6340,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2677,(R Z7412 u85 85),Z2677,Z2677⟩,⟨Z3443,Z7839,Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3521,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u70 Z1141 70),(R Z4941 u12 12),(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨(R u101 Z1998 101),(R Z6410 u85 85),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u101 Z2734 101),Z7447,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R (R u10 (R Z480 u2 2) 10) u12 12),Z3784,(R (R u10 (R Z480 u2 2) 10) u12 12),(R (R u10 (R Z480 u2 2) 10) u12 12)⟩,⟨(R u27 Z1395 27),Z5079,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u101 Z2307 101),Z6680,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2937 121),Z7536,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z739,(R Z4216 u36 36),Z739,Z739⟩,⟨Z1547,(R Z5379 u36 36),Z1547,Z1547⟩,⟨Z2438,Z7134,Z2438,Z2438⟩,⟨Z3172,(R Z7629 u85 85),Z3172,Z3172⟩⟩,⟨⟨(R Z909 u2 2),Z4552,(R Z909 u2 2),(R Z909 u2 2)⟩,⟨Z1799,Z6116,Z1799,Z1799⟩,⟨Z2581,Z7354,Z2581,Z2581⟩,⟨(R u56 Z3282 56),Z7766,(R u56 Z3282 56),(R u56 Z3282 56)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3602,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1199 u88 88),(R Z4964 u12 12),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u121 Z2102 121),Z6503,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R Z2800 u120 120),Z7465,(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨(R (R Z612 u68 68) u74 74),Z3859,(R (R Z612 u68 68) u74 74),(R (R Z612 u68 68) u74 74)⟩,⟨Z1455,(R Z5128 u36 36),Z1455,Z1455⟩,⟨Z2352,Z7067,Z2352,Z2352⟩,⟨(R u57 Z2954 57),Z7559,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z774,Z4296,Z774,Z774⟩,⟨(R u91 Z1586 91),Z5419,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u44 Z2454 44),Z7158,(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨Z3197,Z7702,Z3197,Z3197⟩⟩,⟨⟨(R u27 Z945 27),Z4621,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R (R Z1869 u68 68) u108 108),Z6166,(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨Z2606,Z7373,Z2606,Z2606⟩,⟨(R Z3315 u120 120),Z7789,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩⟩,⟨⟨⟨(R u72 (R u70 Z285 70) 72),Z3647,(R u72 (R u70 Z285 70) 72),(R u72 (R u70 Z285 70) 72)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5006 u12 12),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2160,Z6550,Z2160,Z2160⟩,⟨(R Z2853 u120 120),Z7487,(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨(R Z669 u69 69),(R Z4057 u12 12),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1504,Z5278,Z1504,Z1504⟩,⟨Z2377,Z7086,Z2377,Z2377⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7588 u85 85),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u72 Z808 72),Z4376,(R u72 Z808 72),(R u72 Z808 72)⟩,⟨Z1642,(R Z5464 u36 36),Z1642,Z1642⟩,⟨(R Z2487 u108 108),(R Z7294 u85 85),(R Z2487 u108 108),(R Z2487 u108 108)⟩,⟨Z3232,Z7725,Z3232,Z3232⟩⟩,⟨⟨(R u4 Z1003 4),Z4700,(R u4 Z1003 4),(R u4 Z1003 4)⟩,⟨(R u101 Z1896 101),Z6296,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2647,Z7396,Z2647,Z2647⟩,⟨Z3384,Z7812,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R Z352 u69 69),Z3726,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u27 Z1377 27),(R Z5041 u12 12),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2220 u108 108),Z6608,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u56 (R u24 Z2874 24) 56),Z7518,(R u56 (R u24 Z2874 24) 56),(R u56 (R u24 Z2874 24) 56)⟩⟩,⟨⟨(R u70 Z705 70),(R Z4116 u12 12),(R u70 Z705 70),(R u70 Z705 70)⟩,⟨Z1528,(R Z5342 u36 36),Z1528,Z1528⟩,⟨Z2415,(R Z7105 u85 85),Z2415,Z2415⟩,⟨Z3105,(R Z7607 u85 85),Z3105,Z3105⟩⟩,⟨⟨(R u1 Z840 1),Z4464,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5710 u36 36),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2560,(R Z7322 u85 85),Z2560,Z2560⟩,⟨Z3265,Z7743,Z3265,Z3265⟩⟩,⟨⟨Z1066,(R Z4914 u12 12),Z1066,Z1066⟩,⟨(R u37 Z1959 37),(R Z6350 u85 85),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2687,(R Z7417 u85 85),Z2687,Z2687⟩,⟨Z3449,Z7843,Z3449,Z3449⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3534,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u24 Z1150 24),(R Z4946 u12 12),(R u24 Z1150 24),(R u24 Z1150 24)⟩,⟨Z2011,(R Z6426 u85 85),Z2011,Z2011⟩,⟨Z2753,Z7451,Z2753,Z2753⟩⟩,⟨⟨(R (R u10 (R Z485 u2 2) 10) u12 12),Z3792,(R (R u10 (R Z485 u2 2) 10) u12 12),(R (R u10 (R Z485 u2 2) 10) u12 12)⟩,⟨(R u27 Z1403 27),Z5086,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u101 Z2316 101),Z7053,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2942 121),Z7541,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z753,Z4248,Z753,Z753⟩,⟨Z1552,Z5383,Z1552,Z1552⟩,⟨(R u44 Z2442 44),Z7139,(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3178,Z7688,Z3178,Z3178⟩⟩,⟨⟨Z920,(R Z4568 u36 36),Z920,Z920⟩,⟨Z1812,Z6134,Z1812,Z1812⟩,⟨Z2585,Z7359,Z2585,Z2585⟩,⟨Z3293,Z7771,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3614,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u24 Z1206 24),(R Z4972 u12 12),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2117,Z6516,Z2117,Z2117⟩,⟨Z2804,Z7475,Z2804,Z2804⟩⟩,⟨⟨(R (R Z616 u68 68) u108 108),Z3866,(R (R Z616 u68 68) u108 108),(R (R Z616 u68 68) u108 108)⟩,⟨Z1470,Z5141,Z1470,Z1470⟩,⟨Z2356,Z7072,Z2356,Z2356⟩,⟨(R u121 Z2975 121),Z7564,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z780,Z4316,Z780,Z780⟩,⟨(R u91 Z1596 91),Z5432,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2465,Z7162,Z2465,Z2465⟩,⟨Z3201,Z7707,Z3201,Z3201⟩⟩,⟨⟨(R u91 Z971 91),Z4640,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1880 37),Z6236,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2623,Z7383,Z2623,Z2623⟩,⟨Z3321,Z7794,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u70 (R Z298 u69 69) 70),Z3665,(R u70 (R Z298 u69 69) 70),(R u70 (R Z298 u69 69) 70)⟩,⟨Z1307,(R (R Z5014 u12 12) u36 36),Z1307,Z1307⟩,⟨(R (R Z2167 u74 74) u108 108),Z6558,(R (R Z2167 u74 74) u108 108),(R (R Z2167 u74 74) u108 108)⟩,⟨(R Z2857 u120 120),(R Z7492 u85 85),(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨Z674,(R Z4068 u12 12),Z674,Z674⟩,⟨Z1509,Z5316,Z1509,Z1509⟩,⟨Z2381,Z7091,Z2381,Z2381⟩,⟨Z3052,(R Z7593 u85 85),Z3052,Z3052⟩⟩,⟨⟨(R u72 Z814 72),Z4412,(R u72 Z814 72),(R u72 Z814 72)⟩,⟨(R Z1653 u88 88),Z5535,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u121 Z2519 121),Z7299,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3239,Z7729,Z3239,Z3239⟩⟩,⟨⟨Z1030,Z4728,Z1030,Z1030⟩,⟨(R u101 (R Z1904 u69 69) 101),Z6312,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨(R u56 Z2654 56),Z7402,(R u56 Z2654 56),(R u56 Z2654 56)⟩,⟨Z3390,Z7816,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u72 (R u70 Z394 70) 72),Z3743,(R u72 (R u70 Z394 70) 72),(R u72 (R u70 Z394 70) 72)⟩,⟨(R u91 Z1381 91),Z5058,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u44 Z2226 44),Z6612,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u56 (R u24 Z2878 24) 56),Z7522,(R u56 (R u24 Z2878 24) 56),(R u56 (R u24 Z2878 24) 56)⟩⟩,⟨⟨(R u70 Z712 70),Z4144,(R u70 Z712 70),(R u70 Z712 70)⟩,⟨Z1535,Z5356,Z1535,Z1535⟩,⟨Z2421,Z7120,Z2421,Z2421⟩,⟨(R u121 Z3132 121),(R Z7611 u85 85),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u65 Z866 65),Z4488,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R (R Z1737 u2 2) u38 38),Z5750,(R (R Z1737 u2 2) u38 38),(R (R Z1737 u2 2) u38 38)⟩,⟨Z2564,(R Z7327 u85 85),Z2564,Z2564⟩,⟨Z3270,Z7747,Z3270,Z3270⟩⟩,⟨⟨(R u24 Z1097 24),(R Z4920 u12 12),(R u24 Z1097 24),(R u24 Z1097 24)⟩,⟨(R u37 Z1969 37),Z6366,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R Z2694 u120 120),(R Z7421 u85 85),(R Z2694 u120 120),(R Z2694 u120 120)⟩,⟨Z3471,Z7849,Z3471,Z3471⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3491,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u24 Z1106 24),(R Z4928 u12 12),(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R u37 Z1974 37),Z6386,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2700,Z7439,Z2700,Z2700⟩⟩,⟨⟨(R u10 (R u1 Z415 1) 10),Z3750,(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨(R u91 Z1387 91),Z5072,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2276,Z6622,Z2276,Z2276⟩,⟨(R u57 Z2929 57),Z7528,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z726,Z4168,Z726,Z726⟩,⟨Z1540,Z5366,Z1540,Z1540⟩,⟨Z2431,Z7126,Z2431,Z2431⟩,⟨(R u121 Z3143 121),(R Z7622 u85 85),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z896,Z4520,Z896,Z896⟩,⟨Z1760,Z5817,Z1760,Z1760⟩,⟨Z2571,Z7344,Z2571,Z2571⟩,⟨(R u56 Z3275 56),Z7758,(R u56 Z3275 56),(R u56 Z3275 56)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3570,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1164,(R Z4954 u12 12),Z1164,Z1164⟩,⟨(R u72 Z2055 72),(R Z6442 u85 85),(R u72 Z2055 72),(R u72 Z2055 72)⟩,⟨(R Z2778 u38 38),Z7457,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u91 Z546 91),Z3823,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1425 91),Z5093,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2329,Z7059,Z2329,Z2329⟩,⟨(R u57 Z2947 57),Z7552,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z764,Z4268,Z764,Z764⟩,⟨(R u27 Z1566 27),Z5400,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u44 Z2447 44),Z7144,(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3187,Z7694,Z3187,Z3187⟩⟩,⟨⟨Z927,Z4592,Z927,Z927⟩,⟨Z1847,Z6150,Z1847,Z1847⟩,⟨Z2590,Z7365,Z2590,Z2590⟩,⟨Z3302,Z7782,Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R (R (R u4 (R Z165 u2 2) 4) u12 12) u36 36),Z3635,(R (R (R u4 (R Z165 u2 2) 4) u12 12) u36 36),(R (R (R u4 (R Z165 u2 2) 4) u12 12) u36 36)⟩,⟨(R u56 (R u24 Z1216 24) 56),(R Z4985 u12 12),(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨(R u44 Z2129 44),Z6530,(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨(R u56 Z2815 56),Z7480,(R u56 Z2815 56),(R u56 Z2815 56)⟩⟩,⟨⟨Z640,Z3879,Z640,Z640⟩,⟨Z1496,Z5180,Z1496,Z1496⟩,⟨Z2366,Z7078,Z2366,Z2366⟩,⟨(R u121 Z2980 121),(R Z7580 u85 85),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R (R Z799 u8 8) u12 12),Z4336,(R (R Z799 u8 8) u12 12),(R (R Z799 u8 8) u12 12)⟩,⟨(R u24 Z1620 24),(R Z5444 u36 36),(R u24 Z1620 24),(R u24 Z1620 24)⟩,⟨Z2477,Z7167,Z2477,Z2477⟩,⟨Z3206,Z7718,Z3206,Z3206⟩⟩,⟨⟨(R u91 Z982 91),Z4664,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R (R u37 Z1888 37) u38 38),Z6261,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2636,Z7388,Z2636,Z2636⟩,⟨Z3351,Z7805,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R Z324 u8 8),Z3690,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1351,(R Z5022 u12 12),Z1351,Z1351⟩,⟨(R u44 Z2175 44),Z6572,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u56 (R u24 Z2866 24) 56),(R Z7498 u85 85),(R u56 (R u24 Z2866 24) 56),(R u56 (R u24 Z2866 24) 56)⟩⟩,⟨⟨(R u10 Z683 10),(R (R Z4084 u12 12) u36 36),(R u10 Z683 10),(R u10 Z683 10)⟩,⟨Z1515,Z5325,Z1515,Z1515⟩,⟨Z2399,(R Z7097 u85 85),Z2399,Z2399⟩,⟨Z3093,(R Z7599 u85 85),Z3093,Z3093⟩⟩,⟨⟨(R u72 Z820 72),Z4428,(R u72 Z820 72),(R u72 Z820 72)⟩,⟨(R Z1658 u88 88),Z5606,(R Z1658 u88 88),(R Z1658 u88 88)⟩,⟨Z2537,Z7305,Z2537,Z2537⟩,⟨Z3257,Z7735,Z3257,Z3257⟩⟩,⟨⟨(R (R Z1041 u68 68) u88 88),(R Z4907 u12 12),(R (R Z1041 u68 68) u88 88),(R (R Z1041 u68 68) u88 88)⟩,⟨(R u101 Z1936 101),Z6326,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R Z2671 u36 36),Z7408,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3418,Z7836,Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3505,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u70 Z1138 70),(R Z4938 u12 12),(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨(R u101 Z1995 101),Z6398,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u37 Z2720 37),Z7443,(R u37 Z2720 37),(R u37 Z2720 37)⟩⟩,⟨⟨(R u10 Z465 10),Z3778,(R u10 Z465 10),(R u10 Z465 10)⟩,⟨(R u91 Z1391 91),Z5076,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u37 Z2285 37),Z6662,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2933 121),Z7533,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z733,Z4192,Z733,Z733⟩,⟨Z1544,(R Z5375 u36 36),Z1544,Z1544⟩,⟨Z2435,Z7131,Z2435,Z2435⟩,⟨Z3155,(R Z7626 u85 85),Z3155,Z3155⟩⟩,⟨⟨(R Z906 u2 2),Z4536,(R Z906 u2 2),(R Z906 u2 2)⟩,⟨(R Z1787 u36 36),Z6106,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2578,Z7350,Z2578,Z2578⟩,⟨(R u56 Z3279 56),Z7763,(R u56 Z3279 56),(R u56 Z3279 56)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3589,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R (R Z1196 u85 85) u88 88),(R Z4959 u12 12),(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R u121 Z2093 121),Z6500,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2796,Z7462,Z2796,Z2796⟩⟩,⟨⟨(R u91 Z555 91),Z3837,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1429 91),Z5116,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2348,Z7064,Z2348,Z2348⟩,⟨(R u57 Z2951 57),Z7556,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z771,Z4284,Z771,Z771⟩,⟨(R u91 Z1580 91),Z5405,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2451,Z7149,Z2451,Z2451⟩,⟨Z3194,Z7699,Z3194,Z3194⟩⟩,⟨⟨Z933,Z4612,Z933,Z933⟩,⟨(R (R Z1866 u68 68) u108 108),Z6160,(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨Z2594,Z7369,Z2594,Z2594⟩,⟨(R Z3311 u120 120),Z7786,(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3642,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z5002 u12 12) u36 36),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u10 Z2135 10),Z6538,(R u10 Z2135 10),(R u10 Z2135 10)⟩,⟨Z2847,Z7484,Z2847,Z2847⟩⟩,⟨⟨(R Z665 u69 69),Z3884,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1501,Z5221,Z1501,Z1501⟩,⟨Z2371,(R Z7082 u85 85),Z2371,Z2371⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7585 u85 85),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R (R Z803 u8 8) u12 12),Z4360,(R (R Z803 u8 8) u12 12),(R (R Z803 u8 8) u12 12)⟩,⟨(R u24 Z1626 24),Z5457,(R u24 Z1626 24),(R u24 Z1626 24)⟩,⟨(R Z2484 u108 108),Z7171,(R Z2484 u108 108),(R Z2484 u108 108)⟩,⟨Z3210,Z7722,Z3210,Z3210⟩⟩,⟨⟨(R u24 (R u4 Z995 4) 24),Z4684,(R u24 (R u4 Z995 4) 24),(R u24 (R u4 Z995 4) 24)⟩,⟨(R u101 Z1892 101),Z6284,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2644,Z7393,Z2644,Z2644⟩,⟨Z3357,Z7809,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u72 Z333 72),Z3696,(R u72 Z333 72),(R u72 Z333 72)⟩,⟨(R Z1357 u74 74),(R Z5036 u12 12),(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2214,Z6592,Z2214,Z2214⟩,⟨(R u56 Z2870 56),Z7514,(R u56 Z2870 56),(R u56 Z2870 56)⟩⟩,⟨⟨(R u70 Z699 70),(R Z4100 u12 12),(R u70 Z699 70),(R u70 Z699 70)⟩,⟨Z1524,Z5333,Z1524,Z1524⟩,⟨Z2409,(R Z7102 u85 85),Z2409,Z2409⟩,⟨(R Z3101 u108 108),(R Z7603 u85 85),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z830,Z4448,Z830,Z830⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5661,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2554,Z7311,Z2554,Z2554⟩,⟨Z3262,Z7739,Z3262,Z3262⟩⟩,⟨⟨Z1060,(R (R Z4911 u12 12) u36 36),Z1060,Z1060⟩,⟨(R u101 (R u70 Z1940 70) 101),Z6342,(R u101 (R u70 Z1940 70) 101),(R u101 (R u70 Z1940 70) 101)⟩,⟨Z2681,(R Z7413 u85 85),Z2681,Z2681⟩,⟨Z3445,Z7840,Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3522,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1143 u85 85) u88 88),(R (R Z4942 u12 12) u36 36),(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,⟨(R u101 Z1999 101),(R Z6412 u85 85),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u101 Z2738 101),Z7448,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R (R u10 (R Z481 u2 2) 10) u12 12),Z3786,(R (R u10 (R Z481 u2 2) 10) u12 12),(R (R u10 (R Z481 u2 2) 10) u12 12)⟩,⟨(R u27 Z1396 27),Z5081,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u101 Z2310 101),Z6692,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2939 121),Z7537,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z747,Z4220,Z747,Z747⟩,⟨Z1549,(R Z5380 u36 36),Z1549,Z1549⟩,⟨Z2439,Z7135,Z2439,Z2439⟩,⟨Z3173,(R Z7630 u85 85),Z3173,Z3173⟩⟩,⟨⟨Z910,(R Z4556 u36 36),Z910,Z910⟩,⟨Z1800,(R Z6118 u85 85),Z1800,Z1800⟩,⟨Z2582,Z7356,Z2582,Z2582⟩,⟨Z3283,Z7767,Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3603,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 Z1202 24),(R Z4968 u12 12),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u121 Z2106 121),Z6504,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R Z2801 u120 120),Z7466,(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨(R (R (R Z613 u68 68) u74 74) u108 108),Z3861,(R (R (R Z613 u68 68) u74 74) u108 108),(R (R (R Z613 u68 68) u74 74) u108 108)⟩,⟨Z1461,Z5136,Z1461,Z1461⟩,⟨(R Z2353 u38 38),Z7068,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u57 Z2955 57),Z7561,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z775,Z4304,Z775,Z775⟩,⟨(R u91 Z1590 91),Z5420,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2455,Z7159,Z2455,Z2455⟩,⟨Z3198,Z7703,Z3198,Z3198⟩⟩,⟨⟨(R u27 Z954 27),Z4624,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R Z1870 u68 68) u108 108),Z6168,(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,⟨Z2613,Z7374,Z2613,Z2613⟩,⟨(R Z3316 u120 120),Z7791,(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩⟩,⟨⟨⟨(R u72 (R u70 Z287 70) 72),Z3651,(R u72 (R u70 Z287 70) 72),(R u72 (R u70 Z287 70) 72)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5010 u12 12),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2164 u108 108),Z6552,(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R Z2854 u120 120),Z7488,(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨(R Z670 u69 69),(R Z4059 u12 12),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1505,Z5313,Z1505,Z1505⟩,⟨Z2378,Z7087,Z2378,Z2378⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7589 u85 85),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z809,Z4380,Z809,Z809⟩,⟨Z1645,Z5492,Z1645,Z1645⟩,⟨(R u57 Z2490 57),Z7296,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3233,Z7726,Z3233,Z3233⟩⟩,⟨⟨(R u4 Z1005 4),Z4704,(R u4 Z1005 4),(R u4 Z1005 4)⟩,⟨(R u101 Z1898 101),(R Z6298 u85 85),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u56 Z2648 56),Z7397,(R u56 Z2648 56),(R u56 Z2648 56)⟩,⟨Z3385,Z7813,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u72 (R u70 Z381 70) 72),Z3727,(R u72 (R u70 Z381 70) 72),(R u72 (R u70 Z381 70) 72)⟩,⟨(R u91 Z1378 91),(R Z5044 u12 12),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2221 u108 108),Z6609,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u56 (R u24 Z2875 24) 56),Z7519,(R u56 (R u24 Z2875 24) 56),(R u56 (R u24 Z2875 24) 56)⟩⟩,⟨⟨(R u70 Z706 70),Z4128,(R u70 Z706 70),(R u70 Z706 70)⟩,⟨Z1529,Z5345,Z1529,Z1529⟩,⟨Z2416,(R Z7106 u85 85),Z2416,Z2416⟩,⟨(R u57 Z3106 57),(R Z7608 u85 85),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u1 Z842 1),Z4468,(R u1 Z842 1),(R u1 Z842 1)⟩,⟨Z1712,Z5735,Z1712,Z1712⟩,⟨Z2561,(R Z7323 u85 85),Z2561,Z2561⟩,⟨(R u56 Z3266 56),Z7744,(R u56 Z3266 56),(R u56 Z3266 56)⟩⟩,⟨⟨Z1067,(R Z4915 u12 12),Z1067,Z1067⟩,⟨(R u37 Z1960 37),Z6358,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2688,(R Z7418 u85 85),Z2688,Z2688⟩,⟨Z3463,Z7846,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3545,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u24 Z1151 24),(R Z4947 u12 12),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R u56 Z2019 56),(R Z6430 u85 85),(R u56 Z2019 56),(R u56 Z2019 56)⟩,⟨(R u56 Z2754 56),Z7452,(R u56 Z2754 56),(R u56 Z2754 56)⟩⟩,⟨⟨Z512,Z3799,Z512,Z512⟩,⟨(R u91 Z1421 91),Z5089,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u101 Z2317 101),Z7054,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z2943 121),Z7542,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z754,Z4252,Z754,Z754⟩,⟨(R u27 Z1554 27),Z5387,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2443,Z7140,Z2443,Z2443⟩,⟨Z3179,Z7689,Z3179,Z3179⟩⟩,⟨⟨Z921,(R Z4572 u36 36),Z921,Z921⟩,⟨Z1813,Z6136,Z1813,Z1813⟩,⟨Z2586,Z7360,Z2586,Z2586⟩,⟨Z3294,Z7772,Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3619,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R u56 (R u24 Z1208 24) 56),(R Z4980 u12 12),(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨(R u44 Z2118 44),Z6518,(R u44 Z2118 44),(R u44 Z2118 44)⟩,⟨(R Z2805 u120 120),Z7476,(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨(R (R (R Z617 u68 68) u74 74) u108 108),Z3868,(R (R (R Z617 u68 68) u74 74) u108 108),(R (R (R Z617 u68 68) u74 74) u108 108)⟩,⟨Z1476,Z5146,Z1476,Z1476⟩,⟨Z2358,Z7073,Z2358,Z2358⟩,⟨(R u121 Z2976 121),Z7565,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z781,Z4320,Z781,Z781⟩,⟨(R u91 Z1597 91),(R Z5433 u36 36),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2469,Z7163,Z2469,Z2469⟩,⟨Z3202,Z7708,Z3202,Z3202⟩⟩,⟨⟨(R u91 Z973 91),Z4644,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 Z1881 37),Z6238,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2626,Z7384,Z2626,Z2626⟩,⟨Z3325,Z7795,Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z300,Z3666,Z300,Z300⟩,⟨Z1318,(R (R Z5018 u12 12) u36 36),Z1318,Z1318⟩,⟨(R Z2168 u74 74),Z6560,(R Z2168 u74 74),(R Z2168 u74 74)⟩,⟨Z2858,(R Z7493 u85 85),Z2858,Z2858⟩⟩,⟨⟨Z675,(R Z4072 u12 12),Z675,Z675⟩,⟨Z1510,(R Z5317 u36 36),Z1510,Z1510⟩,⟨Z2382,Z7092,Z2382,Z2382⟩,⟨(R u44 Z3066 44),(R Z7594 u85 85),(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨Z816,Z4416,Z816,Z816⟩,⟨(R Z1654 u88 88),Z5587,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u121 Z2523 121),Z7301,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3240,Z7730,Z3240,Z3240⟩⟩,⟨⟨(R (R Z1036 u68 68) u88 88),Z4732,(R (R Z1036 u68 68) u88 88),(R (R Z1036 u68 68) u88 88)⟩,⟨(R u101 Z1932 101),Z6314,(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨(R u56 Z2658 56),Z7403,(R u56 Z2658 56),(R u56 Z2658 56)⟩,⟨Z3412,Z7817,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R (R u72 (R Z404 u68 68) 72) u88 88),Z3745,(R (R u72 (R Z404 u68 68) 72) u88 88),(R (R u72 (R Z404 u68 68) 72) u88 88)⟩,⟨(R u91 Z1382 91),Z5059,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u44 Z2229 44),Z6614,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u56 (R u24 Z2879 24) 56),Z7523,(R u56 (R u24 Z2879 24) 56),(R u56 (R u24 Z2879 24) 56)⟩⟩,⟨⟨Z713,Z4148,Z713,Z713⟩,⟨Z1536,Z5357,Z1536,Z1536⟩,⟨Z2424,Z7122,Z2424,Z2424⟩,⟨(R u121 Z3136 121),(R Z7618 u85 85),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u65 Z872 65),Z4492,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1750,Z5751,Z1750,Z1750⟩,⟨Z2565,(R Z7328 u85 85),Z2565,Z2565⟩,⟨Z3271,Z7754,Z3271,Z3271⟩⟩,⟨⟨(R u24 Z1099 24),(R Z4921 u12 12),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R u37 Z1970 37),Z6368,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R Z2695 u120 120),(R Z7422 u85 85),(R Z2695 u120 120),(R Z2695 u120 120)⟩,⟨Z3472,Z7850,Z3472,Z3472⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39140 ok39140)
