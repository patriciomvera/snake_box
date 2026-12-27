import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1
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
private def s32029 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162443) (lf 129749620178976) (lf 57349)) (node (lf 8412526037914533249156) (lf 1144039659006836836) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 827477) (lf 9150621005030519259220) (lf 827477) (lf 827477)) (node (lf 13429788193594314408036) (lf 639588115719241740) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 11611119757) (lf 3539327) (lf 1062970465587003434) (lf 11611119757)) (node (lf 103365704188044) (lf 6346436651858344083484) (lf 103365704188044) (lf 103365704188044)) (node (lf 6241820693) (lf 98415686320140) (lf 6241820693) (lf 6241820693)) (node (lf 2023635) (lf 1062926485121531916) (lf 2023635) (lf 2023635))) (node (node (lf 14429642887) (lf 1144001176099864606) (lf 14429642887) (lf 14429642887)) (node (lf 1515687) (lf 9150620974244193681436) (lf 1515687) (lf 1515687)) (node (lf 68725987057693) (lf 103366105989168) (lf 68725987057693) (lf 68725987057693)) (node (lf 16980599021) (lf 1062927584633110542) (lf 16980599021) (lf 16980599021))) (node (node (lf 52229017165851) (lf 1135014320561684532) (lf 52229017165851) (lf 52229017165851)) (node (lf 95507501207548606221221916) (lf 7084360466799689891884) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 6778806309) (lf 990876589544407066) (lf 6778806309) (lf 6778806309)) (node (lf 3211535) (lf 8707854076080038838292) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1204363) (lf 3318163) (lf 122059079008288) (lf 1204363)) (node (lf 8486285992611741450374) (lf 6420169582758764707864) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1925325) (lf 9298276032309361573990) (lf 1925325) (lf 1925325)) (node (lf 8855504637150434525356) (lf 8117234002149041668108) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 9530605704) (lf 1116976279800709144) (lf 129755660517424) (lf 9530605704)) (node (lf 104465350049934) (lf 8264916049926136627228) (lf 104465350049934) (lf 104465350049934)) (node (lf 1108007568553853078) (lf 98415820537870) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8389566517) (lf 8781641047976964751372) (lf 8389566517) (lf 8389566517))) (node (node (lf 85232590957989897477251082) (lf 1116999921246863400) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 4362543145) (lf 8264925058224903012382) (lf 4362543145) (lf 4362543145)) (node (lf 9298154428528259072156) (lf 135805257089116) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 9335178535360133824700) (lf 1062958373240930318) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 999903581552459918) (lf 1008911878976176192) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 139101174472877) (lf 9371900847131911159852) (lf 139101174472877) (lf 139101174472877)) (node (lf 1099008067021611172) (lf 90169080676388) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3178785) (lf 738675004505620506) (lf 3178785) (lf 3178785)))) (node (node (node (lf 10000375941) (lf 3285391) (lf 108862657396772) (lf 10000375941)) (node (lf 1044936279962452104) (lf 8264916047727113371672) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 14832738445) (lf 90169080700964) (lf 14832738445) (lf 14832738445)) (node (lf 140203907735727) (lf 738667307118886924) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 83417800140907063963435012) (lf 1008913529384468508) (lf 8191345264005464424508) (lf 83417800140907063963435012)) (node (lf 91882494649641645491191848) (lf 9297942725255005323292) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 696345) (lf 1071955127940530202) (lf 696345) (lf 696345)) (node (lf 974951) (lf 8707529813608332689422) (lf 974951) (lf 974951))) (node (node (lf 51129237069845) (lf 1080958477897957420) (lf 51129237069845) (lf 51129237069845)) (node (lf 67623924883483) (lf 9372026940224896368670) (lf 67623924883483) (lf 67623924883483)) (node (lf 140202833862871) (lf 1071933686255829004) (lf 140202833862871) (lf 140202833862871)) (node (lf 17114833089) (lf 81366679289876) (lf 17114833089) (lf 17114833089))) (node (node (lf 10625756967207516209176) (lf 1080980471888609364) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 4228341807) (lf 9298276001523035996206) (lf 4228341807) (lf 4228341807)) (node (lf 132506789404901) (lf 103363220308016) (lf 132506789404901) (lf 132506789404901)) (node (lf 3178801) (lf 1062934181702926362) (lf 3178801) (lf 3178801)))) (node (node (node (lf 11342651529) (lf 3449251) (lf 103358119936042) (lf 11342651529)) (node (lf 59927477723179) (lf 8265105198911463276568) (lf 59927477723179) (lf 59927477723179)) (node (lf 1843407) (lf 122054918463582) (lf 1843407) (lf 1843407)) (node (lf 16175194345) (lf 1044925282898968588) (lf 16175194345) (lf 16175194345))) (node (node (lf 99516339626117) (lf 837756401438113822) (lf 129757942956140) (lf 99516339626117)) (node (lf 103916265447573) (lf 8412670146501176623132) (lf 103916265447573) (lf 103916265447573)) (node (lf 8255135771) (lf 135805658841120) (lf 8255135771) (lf 8255135771)) (node (lf 8523833435) (lf 990869989521358862) (lf 8523833435) (lf 8523833435))) (node (node (lf 121506572230805) (lf 1080959577409585198) (lf 121506572230805) (lf 121506572230805)) (node (lf 68723839311931) (lf 9150539916047970631720) (lf 68723839311931) (lf 68723839311931)) (node (lf 6510338081) (lf 738671711876317204) (lf 6510338081) (lf 6510338081)) (node (lf 1144052860462170336) (lf 1071938082556952596) (lf 1144052860462170336) (lf 1144052860462170336))) (node (node (lf 95119098552483) (lf 1026943869671735392) (lf 95119098552483) (lf 95119098552483)) (node (lf 1581121) (lf 9298276008120105762874) (lf 1581121) (lf 1581121)) (node (lf 7449976939) (lf 129755660746860) (lf 7449976939) (lf 7449976939)) (node (lf 3522875) (lf 8781650062872800903194) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 286727) (lf 3293515) (lf 120952453464096) (lf 286727)) (node (lf 3154452519) (lf 1135033563021803622) (lf 3154452519) (lf 3154452519)) (node (lf 1035945575865442498) (lf 9372026969911710318676) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 139104396091627) (lf 8117206980551277395980) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1171471) (lf 878296495538143256) (lf 129757942218794) (lf 1171471)) (node (lf 1062952877763625100) (lf 8264898035527627112476) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 120960574963860) (lf 135802974732300) (lf 120960574963860) (lf 120960574963860)) (node (lf 2056371) (lf 8191201122429109239820) (lf 2056371) (lf 2056371))) (node (node (lf 3825475609) (lf 783718703467708456) (lf 3825475609) (lf 3825475609)) (node (lf 1466535) (lf 9372026939125384740892) (lf 1466535) (lf 1466535)) (node (lf 12839492374438441861148) (lf 15570722864) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 139105067180221) (lf 990869989521489934) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 52229017165839) (lf 954870335869190202) (lf 52229017165839) (lf 52229017165839)) (node (lf 106115557187757) (lf 8264979109117012951084) (lf 106115557187757) (lf 106115557187757)) (node (lf 130307766132963) (lf 1071941382837223450) (lf 130307766132963) (lf 130307766132963)) (node (lf 3178773) (lf 1062977065341255700) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1597587) (lf 3408231) (lf 127558113525792) (lf 1597587)) (node (lf 1333096279248805924) (lf 7895909108658213191704) (lf 1333096279248805924) (lf 1333096279248805924)) (node (lf 1925327) (lf 9372081032898448162936) (lf 1925327) (lf 1925327)) (node (lf 1957999) (lf 8781316788803793485836) (lf 1957999) (lf 1957999))) (node (node (lf 5570256915) (lf 756690508633669660) (lf 1062970465587003440) (lf 5570256915)) (node (lf 1071961176664227982) (lf 9150359765465805717532) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8120885333) (lf 1112518859862933518) (lf 8120885333) (lf 8120885333)) (node (lf 16980582645) (lf 1062977064804384780) (lf 16980582645) (lf 16980582645))) (node (node (lf 6862900449933387776138) (lf 810742500255236140) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 8120639513) (lf 9297942726354516951070) (lf 8120639513) (lf 8120639513)) (node (lf 69825498701915) (lf 666609719791747084) (lf 69825498701915) (lf 69825498701915)) (node (lf 14093884496544902398014) (lf 8707854072781503954958) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 53328528793629) (lf 1035935129564659776) (lf 53328528793629) (lf 53328528793629)) (node (lf 139100905906333) (lf 9298185928430976794668) (lf 139100905906333) (lf 139100905906333)) (node (lf 1612353545167495206) (lf 999889286357303332) (lf 1612353545167495206) (lf 1612353545167495206)) (node (lf 3227941) (lf 846761396367867930) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1543626759) (lf 3441009) (lf 1062939679261065252) (lf 1543626759)) (node (lf 90068884532267570048622602) (lf 8264925054926368129048) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 6375989263) (lf 9127223344) (lf 6375989263) (lf 6375989263)) (node (lf 9372026984762366017710) (lf 108861046652940) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 83418980840616371454885892) (lf 1080971123422527516) (lf 1044957171957874748) (lf 83418980840616371454885892)) (node (lf 434227) (lf 8855247889082935050268) (lf 434227) (lf 434227)) (node (lf 8120967193) (lf 3422896160) (lf 8120967193) (lf 8120967193)) (node (lf 2023655) (lf 693632411162066958) (lf 2023655) (lf 2023655))) (node (node (lf 18143888187405) (lf 1135014320024813612) (lf 18143888187405) (lf 18143888187405)) (node (lf 105016045559963) (lf 8855211866882985787432) (lf 105016045559963) (lf 105016045559963)) (node (lf 140202699612375) (lf 738668413341433870) (lf 140202699612375) (lf 140202699612375)) (node (lf 17114734817) (lf 127553281196052) (lf 17114734817) (lf 17114734817))) (node (node (lf 6644129827) (lf 1135023667417153620) (lf 6644129827) (lf 6644129827)) (node (lf 8523341855) (lf 9298023803242437673012) (lf 8523341855) (lf 8523341855)) (node (lf 132506789404841) (lf 15570370608) (lf 132506789404841) (lf 132506789404841)) (node (lf 3375413) (lf 1044938477978222618) (lf 3375413) (lf 3375413)))) (node (node (node (lf 221195) (lf 3219847) (lf 15569649706) (lf 221195)) (node (lf 59926672416805) (lf 9298167903037351002136) (lf 59926672416805) (lf 59926672416805)) (node (lf 131956429406412) (lf 16577790088) (lf 131956429406412) (lf 131956429406412)) (node (lf 16175177961) (lf 846753699786473484) (lf 16175177961) (lf 16175177961))) (node (node (lf 7822230220957885309074) (lf 954870333990141982) (lf 8707863122861712195676) (lf 7822230220957885309074)) (node (lf 134702859460757) (lf 8265105201110486532124) (lf 134702859460757) (lf 134702859460757)) (node (lf 14832853147) (lf 127554355093540) (lf 14832853147) (lf 14832853147)) (node (lf 16980598971) (lf 1071934784021987342) (lf 16980598971) (lf 16980598971))) (node (node (lf 103914386137229) (lf 1135014320159031342) (lf 103914386137229) (lf 103914386137229)) (node (lf 33539064438813) (lf 9298167911833444024360) (lf 33539064438813) (lf 33539064438813)) (node (lf 1843423) (lf 108861584375828) (lf 1843423) (lf 1843423)) (node (lf 1144050660901912768) (lf 999880487445331988) (lf 1144050660901912768) (lf 1144050660901912768))) (node (node (lf 125906229436579) (lf 1117015865977405536) (lf 125906229436579) (lf 125906229436579)) (node (lf 35737953509409) (lf 8855401031261475225664) (lf 35737953509409) (lf 35737953509409)) (node (lf 16040960235) (lf 1062970467466182748) (lf 16040960235) (lf 16040960235)) (node (lf 3326269) (lf 90162772344864) (lf 3326269) (lf 3326269))))) (node (node (node (node (lf 1138821) (lf 3178845) (lf 130849266073632) (lf 1138821)) (node (lf 11745435815) (lf 1144046259834699888) (lf 11745435815) (lf 11745435815)) (node (lf 745551) (lf 8855446079352376918102) (lf 745551) (lf 745551)) (node (lf 139104127639725) (lf 8781289767206029213708) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 9961593105864873598986) (lf 954870333587488792) (lf 990895278289027120) (lf 9961593105864873598986)) (node (lf 61026184060971) (lf 9150341751067296202780) (lf 61026184060971) (lf 61026184060971)) (node (lf 134155184283796) (lf 127555362455564) (lf 134155184283796) (lf 134155184283796)) (node (lf 9224480056518695862450) (lf 990900779068653580) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 84122707067016) (lf 954870334661230632) (lf 84122707067016) (lf 84122707067016)) (node (lf 2023615) (lf 6420223629252828135454) (lf 2023615) (lf 2023615)) (node (lf 139103322218709) (lf 120959567364147) (lf 139103322218709) (lf 139103322218709)) (node (lf 16980549821) (lf 1071934784022118414) (lf 16980549821) (lf 16980549821))) (node (node (lf 87421577519247) (lf 1026927929907249210) (lf 87421577519247) (lf 87421577519247)) (node (lf 139100906021045) (lf 9150449846254446313516) (lf 139100906021045) (lf 139100906021045)) (node (lf 130307766132901) (lf 103363220308000) (lf 130307766132901) (lf 130307766132901)) (node (lf 3326229) (lf 84665616826394) (lf 3326229) (lf 3326229)))) (node (node (node (lf 2483134469) (lf 3195245) (lf 1071978764487606304) (lf 2483134469)) (node (lf 101716168319113) (lf 7822131139562495524888) (lf 101716168319113) (lf 101716168319113)) (node (lf 1925339) (lf 135799216603150) (lf 1925339) (lf 1925339)) (node (lf 69826438291503) (lf 693631311650439180) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10403111059) (lf 783712106397941788) (lf 1071978764487606320) (lf 10403111059)) (node (lf 35737416622121) (lf 7084333436405832597532) (lf 35737416622121) (lf 35737416622121)) (node (lf 6510272537) (lf 738671710735466516) (lf 6510272537) (lf 6510272537)) (node (lf 16980549861) (lf 6051198666989325418510) (lf 16980549861) (lf 16980549861))) (node (node (lf 8043618172539877081226) (lf 954857688331354156) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 16711622837) (lf 8855392005370522796062) (lf 16711622837) (lf 16711622837)) (node (lf 69825498701855) (lf 76974941093900) (lf 69825498701855) (lf 69825498701855)) (node (lf 17114718431) (lf 1062977064938602510) (lf 17114718431) (lf 17114718431))) (node (node (lf 35736342732825) (lf 1135012668542779456) (lf 35736342732825) (lf 35736342732825)) (node (lf 9298023808194401632412) (lf 8265006131814288850990) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 131407277777063) (lf 9127198762) (lf 131407277777063) (lf 131407277777063)) (node (lf 3408169) (lf 127553683931162) (lf 3408169) (lf 3408169)))) (node (node (node (lf 13355786375) (lf 3359091) (lf 8781496945983028166692) (lf 13355786375)) (node (lf 26941055131685) (lf 7822284261949826400280) (lf 26941055131685) (lf 26941055131685)) (node (lf 1958095) (lf 103363220308019) (lf 1958095) (lf 1958095)) (node (lf 1974385) (lf 1062926485121400844) (lf 1974385) (lf 1974385))) (node (node (lf 117108257235091) (lf 1135014318951071772) (lf 8781713131959281877052) (lf 117108257235091)) (node (lf 1532083) (lf 8412553052910864777244) (lf 1532083) (lf 1532083)) (node (lf 6376104027) (lf 13287972896) (lf 6376104027) (lf 6376104027)) (node (lf 16712114409) (lf 1044919785474965518) (lf 16712114409) (lf 16712114409))) (node (node (lf 51129505521677) (lf 878304193596047406) (lf 51129505521677) (lf 51129505521677)) (node (lf 1126004373065261234) (lf 7822257249148155150376) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 8265145767599913156766) (lf 108861181722638) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 16980582625) (lf 1044925283435839508) (lf 16980582625) (lf 16980582625))) (node (node (lf 1017911383462019235) (lf 1026938372113596502) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 17114341567) (lf 9298023806540972556346) (lf 17114341567) (lf 17114341567)) (node (lf 136904835899561) (lf 990895281242079292) (lf 136904835899561) (lf 136904835899561)) (node (lf 3522869) (lf 999907979262935066) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1269899) (lf 3441021) (lf 990895278289027114) (lf 1269899)) (node (lf 33538124849165) (lf 6420178592157042720796) (lf 33538124849165) (lf 33538124849165)) (node (lf 14698602707) (lf 806222408020246540) (lf 14698602707) (lf 14698602707)) (node (lf 111830139851395718072385586) (lf 127552744407052) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10268893331) (lf 1008913529518686238) (lf 8781713149551467921500) (lf 10268893331)) (node (lf 9002857885867424759956) (lf 9150593952646429409308) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14698569883) (lf 12012879914) (lf 14698569883) (lf 14698569883)) (node (lf 16846119099) (lf 8117306060842591354894) (lf 16846119099) (lf 16846119099))) (node (node (lf 846763051944411276) (lf 954870335466537012) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 35738221977629) (lf 6862972516317008347180) (lf 35738221977629) (lf 35738221977629)) (node (lf 15772459235) (lf 1062930885047582740) (lf 15772459235) (lf 15772459235)) (node (lf 3383707) (lf 8117414150532183326740) (lf 3383707) (lf 3383707))) (node (node (lf 125906229469349) (lf 1144037463741677664) (lf 125906229469349) (lf 125906229469349)) (node (lf 11806208975238511067168) (lf 8265105231896812109908) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 16846282987) (lf 1071978766232567902) (lf 16846282987) (lf 16846282987)) (node (lf 3440961) (lf 1062939679260966944) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1138823) (lf 3293533) (lf 127555965780000) (lf 1138823)) (node (lf 15503515811) (lf 1144052853146370172) (lf 15503515811) (lf 15503515811)) (node (lf 1486246157188972554) (lf 9150666047623862812768) (lf 1486246157188972554) (lf 1486246157188972554)) (node (lf 139104127590605) (lf 666609713483513868) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 7600842271574514024582) (lf 1008913529116033048) (lf 1071960072789655600) (lf 7600842271574514024582)) (node (lf 61026049810447) (lf 6641602571436743295004) (lf 61026049810447) (lf 61026049810447)) (node (lf 122609976533143) (lf 1071955127001006092) (lf 122609976533143) (lf 122609976533143)) (node (lf 8121131093) (lf 1071965572361469964) (lf 8121131093) (lf 8121131093))) (node (node (lf 1269787) (lf 1026913083346157608) (lf 1269787) (lf 1269787)) (node (lf 9076653869361316282518) (lf 8264916051025648255006) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 9298167940976811344076) (lf 16577790150) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 139104664527069) (lf 8707709957593427836942) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 122608365592731) (lf 1135014320964337722) (lf 122608365592731) (lf 122608365592731)) (node (lf 106115557138605) (lf 8486457131592242069548) (lf 106115557138605) (lf 106115557138605)) (node (lf 9003074085041039229092) (lf 15570370592) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3277083) (lf 127553683849242) (lf 3277083) (lf 3277083)))) (node (node (node (lf 303109) (lf 3342701) (lf 90163175047204) (lf 303109)) (node (lf 828755251310133384) (lf 9150296712871999160344) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1810637) (lf 135800021909530) (lf 1810637) (lf 1810637)) (node (lf 110621361578709332567638062) (lf 8191048000041778364428) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 29139004497941) (lf 954848892238331932) (lf 990900782289879100) (lf 29139004497941)) (node (lf 62125695672361) (lf 8412499009715336232988) (lf 62125695672361) (lf 62125695672361)) (node (lf 794709) (lf 84665818234906) (lf 794709) (lf 794709)) (node (lf 16443547829) (lf 891794099609436174) (lf 16443547829) (lf 16443547829))) (node (node (lf 33537319477275) (lf 1008913530458210348) (lf 33537319477275) (lf 33537319477275)) (node (lf 16711622825) (lf 8855446048566051340318) (lf 16711622825) (lf 16711622825)) (node (lf 105784551419033653416149022) (lf 990868892963012620) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 9408965512754617893054) (lf 693635709696950292) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10625612834976808796184) (lf 1008922877850550356) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 4362592315) (lf 9150539919346505515054) (lf 4362592315) (lf 4362592315)) (node (lf 9076870068535266394310) (lf 122054918258730) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3195179) (lf 108861986308122) (lf 3195179) (lf 3195179)))) (node (node (node (lf 7305658333200028598407) (lf 3252619) (lf 8781641061171104284708) (lf 7305658333200028598407)) (node (lf 33538124898341) (lf 8855392002071987912728) (lf 33538124898341) (lf 33538124898341)) (node (lf 13893165199) (lf 120955406614579) (lf 13893165199) (lf 13893165199)) (node (lf 202317723713584) (lf 6936714439023520940044) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 117108525703317) (lf 878296495940796446) (lf 1071977670881689692) (lf 117108525703317)) (node (lf 33538661720085) (lf 7822284264148849655836) (lf 33538661720085) (lf 33538661720085)) (node (lf 6376087635) (lf 120954265763872) (lf 6376087635) (lf 6376087635)) (node (lf 8523849851) (lf 78068144406542) (lf 8523849851) (lf 8523849851))) (node (node (lf 51131384569877) (lf 1008901983371526190) (lf 51131384569877) (lf 51131384569877)) (node (lf 1548349) (lf 9371810772940340330536) (lf 1548349) (lf 1548349)) (node (lf 9371950412022486253726) (lf 1062927586512699406) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 16712081633) (lf 990873288056324116) (lf 16712081633) (lf 16712081633))) (node (node (lf 55528894308389) (lf 1117010364661170262) (lf 55528894308389) (lf 55528894308389)) (node (lf 12819226783) (lf 9298113878533520130106) (lf 12819226783) (lf 12819226783)) (node (lf 1080992019110461608) (lf 1071960074534895676) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3522871) (lf 8191345245313766752282) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1206988891270258698) (lf 3383707) (lf 122059079008298) (lf 1206988891270258698)) (node (lf 103915460010125) (lf 8855148809891132719132) (lf 103915460010125) (lf 103915460010125)) (node (lf 1744981) (lf 806234502648332300) (lf 1744981) (lf 1744981)) (node (lf 2007251) (lf 108861046784012) (lf 2007251) (lf 2007251))) (node (node (lf 10671546515) (lf 1080971123556745246) (lf 1071986469256413292) (lf 10671546515)) (node (lf 516135) (lf 8855464061865049227292) (lf 516135) (lf 516135)) (node (lf 68725987057755) (lf 15570722858) (lf 68725987057755) (lf 68725987057755)) (node (lf 14020088513050675347516) (lf 78068547141646) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 990895282651824268) (lf 1026927929504596020) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 68723839311901) (lf 8855220876281263800364) (lf 68723839311901) (lf 68723839311901)) (node (lf 15772442787) (lf 84671522488346) (lf 15772442787) (lf 15772442787)) (node (lf 3260685) (lf 999907978860281876) (lf 3260685) (lf 3260685))) (node (node (lf 125906229436549) (lf 1117018061242564708) (lf 125906229436549) (lf 125906229436549)) (node (lf 106115624304824) (lf 8855446078252865290324) (lf 106115624304824) (lf 106115624304824)) (node (lf 68727060930661) (lf 5460875833932270125068) (lf 68727060930661) (lf 68727060930661)) (node (lf 3227973) (lf 13287899168) (lf 3227973) (lf 3227973)))))) (node (node (node (node (node (lf 155653) (lf 3195211) (lf 130849266024480) (lf 155653)) (node (lf 8412526040113556504708) (lf 1144039662764933220) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 696325) (lf 9298194957620464107604) (lf 696325) (lf 696325)) (node (lf 13429734148749317144620) (lf 639588116121894924) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 13758603405) (lf 711652313336627224) (lf 1071977664975962154) (lf 13758603405)) (node (lf 129754989961380) (lf 6420223628153316507676) (lf 129754989961380) (lf 129754989961380)) (node (lf 121510330785941) (lf 135799081664524) (lf 121510330785941) (lf 121510330785941)) (node (lf 2023603) (lf 1071933684510490636) (lf 2023603) (lf 2023603))) (node (node (lf 7895918115861830975622) (lf 1144021518340046878) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1515671) (lf 9298194926834138529820) (lf 1515671) (lf 1515671)) (node (lf 68725718556701) (lf 135802302988336) (lf 68725718556701) (lf 68725718556701)) (node (lf 16980599005) (lf 1071934784022069262) (lf 16980599005) (lf 16980599005))) (node (node (lf 18144022421519) (lf 1144021519816441908) (lf 18144022421519) (lf 18144022421519)) (node (lf 95509714830349899919622172) (lf 9297969755648862617644) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 7852630117) (lf 999883788799164442) (lf 7852630117) (lf 7852630117)) (node (lf 3260687) (lf 8781641052375011262484) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1335435) (lf 3342687) (lf 15570878496) (lf 1335435)) (node (lf 1384489) (lf 6641530511643681980440) (lf 1384489) (lf 1384489)) (node (lf 1679499) (lf 9372081023002843512934) (lf 1679499) (lf 1679499)) (node (lf 9298240007368015970476) (lf 8191020978444014092300) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1204243) (lf 1116999920173121560) (lf 130855172161584) (lf 1204243)) (node (lf 130854635823270) (lf 8412490002516081475612) (lf 130854635823270) (lf 130854635823270)) (node (lf 9076798001593970114710) (lf 108861181026318) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7852564565) (lf 1044957168736649228) (lf 7852564565) (lf 7852564565))) (node (node (lf 85232590957988797898440714) (lf 1135014319756378152) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 4362543129) (lf 8412499010814847860766) (lf 4362543129) (lf 4362543129)) (node (lf 9298167940976408625308) (lf 1071977669606621276) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 2089087) (lf 1071965572495687694) (lf 2089087) (lf 2089087))) (node (node (lf 999903581552427150) (lf 1008913531800387648) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 139101174472861) (lf 8855446056262632734764) (lf 139101174472861) (lf 139101174472861)) (node (lf 1892455) (lf 846766899026427940) (lf 1892455) (lf 1892455)) (node (lf 3211553) (lf 1044925283838492698) (lf 3211553) (lf 3211553)))) (node (node (node (lf 11074117765) (lf 3309935) (lf 990882084149395492) (lf 11074117765)) (node (lf 32438747504683) (lf 9150359763266782461976) (lf 32438747504683) (lf 32438747504683)) (node (lf 15906480269) (lf 98417297653796) (lf 15906480269) (lf 15906480269)) (node (lf 131407411994799) (lf 76968632778764) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 83418980732527781374738436) (lf 1026906486276390940) (lf 1044956072446230588) (lf 83418980732527781374738436)) (node (lf 11216124826914795126824) (lf 9371729701549977747484) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 8120868889) (lf 1112519960179884058) (lf 8120868889) (lf 8120868889)) (node (lf 974935) (lf 8781316789903305113614) (lf 974935) (lf 974935))) (node (node (lf 33537051025421) (lf 1080971124496269356) (lf 33537051025421) (lf 33537051025421)) (node (lf 94905178124558541550665770) (lf 9372080983420424912926) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 123710025162911) (lf 666610819303374862) (lf 123710025162911) (lf 123710025162911)) (node (lf 17114800369) (lf 81367081943060) (lf 17114800369) (lf 17114800369))) (node (node (lf 1335331) (lf 1117009265149542484) (lf 1335331) (lf 1335331)) (node (lf 4228341791) (lf 9372080992216517935150) (lf 4228341791) (lf 4228341791)) (node (lf 136904835916005) (lf 13288669232) (lf 136904835916005) (lf 136904835916005)) (node (lf 3211569) (lf 1071941381091885082) (lf 3211569) (lf 3211569)))) (node (node (node (lf 756688309476966532) (lf 3473785) (lf 13287948330) (lf 756688309476966532)) (node (lf 59926403964941) (lf 9150548914451132366872) (lf 59926403964941) (lf 59926403964941)) (node (lf 1843405) (lf 15570370611) (lf 1843405) (lf 1843405)) (node (lf 16175194345) (lf 8707601870102859120652) (lf 16175194345) (lf 16175194345))) (node (node (lf 117110136348821) (lf 864777999202385950) (lf 130857454583918) (lf 117110136348821)) (node (lf 101716973625493) (lf 8855392004271011168284) (lf 101716973625493) (lf 101716973625493)) (node (lf 14967087323) (lf 98417296883748) (lf 14967087323) (lf 14967087323)) (node (lf 8523833403) (lf 999877188910317582) (lf 8523833403) (lf 8523833403))) (node (node (lf 103914386186381) (lf 1080971124630487086) (lf 103914386186381) (lf 103914386186381)) (node (lf 33539064504365) (lf 9298113868637915480104) (lf 33539064504365) (lf 33539064504365)) (node (lf 6510321697) (lf 81372987605012) (lf 6510321697) (lf 6510321697)) (node (lf 1144052860462170304) (lf 846758097833033748) (lf 1144052860462170304) (lf 1144052860462170304))) (node (node (lf 99517145063587) (lf 1026943873429831776) (lf 99517145063587) (lf 99517145063587)) (node (lf 35738356162593) (lf 8265096213702441074752) (lf 35738356162593) (lf 35738356162593)) (node (lf 7315742763) (lf 130855172374638) (lf 7315742763) (lf 7315742763)) (node (lf 3178813) (lf 1062977065743908890) (lf 3178813) (lf 3178813))))) (node (node (node (node (lf 155659) (lf 3342667) (lf 122052099309600) (lf 155659)) (node (lf 6912548903) (lf 1144040762276560998) (lf 6912548903) (lf 6912548903)) (node (lf 963883583311200390) (lf 9298276022413756923988) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 132507057873069) (lf 8190993956846249820172) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 9961448981879698046982) (lf 783709907374686232) (lf 130857453862954) (lf 9961448981879698046982)) (node (lf 1062952877763625100) (lf 8412471988117571960860) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1098999269653364884) (lf 990890333708189708) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1859795) (lf 1044938477038698508) (lf 1859795) (lf 1859795))) (node (node (lf 84122774184073) (lf 878297596123529256) (lf 84122774184073) (lf 84122774184073)) (node (lf 1466519) (lf 9298275991627431346204) (lf 1466519) (lf 1466519)) (node (lf 12839492372788973043740) (lf 129754385449008) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 139105067049149) (lf 999877188910448654) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 52228882915351) (lf 1008908580441292858) (lf 52228882915351) (lf 52228882915351)) (node (lf 106115557187741) (lf 9297996777246626889772) (lf 106115557187741) (lf 106115557187741)) (node (lf 128108474425509) (lf 90169080578080) (lf 128108474425509) (lf 128108474425509)) (node (lf 3195157) (lf 1071984264596013076) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1597603) (lf 3424615) (lf 1062970465587003424) (lf 1597603)) (node (lf 92919941079177) (lf 8264843990133075312664) (lf 92919941079177) (lf 92919941079177)) (node (lf 1695883) (lf 98415687041036) (lf 1695883) (lf 1695883)) (node (lf 69826572574823) (lf 693631310576697356) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 10134659219) (lf 878294296783290396) (lf 1071977664975962160) (lf 10134659219)) (node (lf 26941189365801) (lf 9297933718055750565916) (lf 26941189365801) (lf 26941189365801)) (node (lf 5839167513) (lf 1071955127135223822) (lf 5839167513) (lf 5839167513)) (node (lf 16712114405) (lf 1071984264059142156) (lf 16712114405) (lf 16712114405))) (node (node (lf 8043492070650799079562) (lf 878300894926897196) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12953526453) (lf 8265006123018195828766) (lf 12953526453) (lf 12953526453)) (node (lf 53332690034719) (lf 693631317556019212) (lf 53332690034719) (lf 53332690034719)) (node (lf 17114816751) (lf 8781641049076476379150) (lf 17114816751) (lf 17114816751))) (node (node (lf 35736342749209) (lf 1080971125838446656) (lf 35736342749209) (lf 35736342749209)) (node (lf 7084401006900703232156) (lf 9298239971626505338924) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 131407277777123) (lf 127554355789860) (lf 131407277777123) (lf 131407277777123)) (node (lf 3309861) (lf 108861986258970) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2617368583) (lf 3457393) (lf 1071946878650023972) (lf 2617368583)) (node (lf 90068884532266470469812234) (lf 8855220865286147522584) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 7449731087) (lf 12013600816) (lf 7449731087) (lf 7449731087)) (node (lf 8855513644349823500462) (lf 990868890009731084) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 83418980840616371656237060) (lf 1116978478823964700) (lf 8781650081564498575420) (lf 83418980840616371656237060)) (node (lf 483379) (lf 7084387479601361141788) (lf 483379) (lf 483379)) (node (lf 991257) (lf 7986298912) (lf 991257) (lf 991257)) (node (lf 2023639) (lf 891797398144368654) (lf 2023639) (lf 2023639))) (node (node (lf 33537319477269) (lf 1144021519279570988) (lf 33537319477269) (lf 33537319477269)) (node (lf 138001528627387) (lf 7822203205952626606120) (lf 138001528627387) (lf 138001528627387)) (node (lf 122610245099679) (lf 78074452721678) (lf 122610245099679) (lf 122610245099679)) (node (lf 17114734785) (lf 1062930883167911956) (lf 17114734785) (lf 17114734785))) (node (node (lf 11208532131) (lf 1144030866671910996) (lf 11208532131) (lf 11208532131)) (node (lf 12953575611) (lf 8265096207105371308084) (lf 12953575611) (lf 12953575611)) (node (lf 136904835915945) (lf 129751499767856) (lf 136904835915945) (lf 136904835915945)) (node (lf 3391797) (lf 8707709964190497603610) (lf 3391797) (lf 3391797)))) (node (node (node (lf 352267) (lf 3375485) (lf 129749620228138) (lf 352267)) (node (lf 33538393350157) (lf 9150666008041444212760) (lf 33538393350157) (lf 33538393350157)) (node (lf 14430150867) (lf 129754385678444) (lf 14430150867) (lf 14430150867)) (node (lf 1974509) (lf 108861046734860) (lf 1974509) (lf 1974509))) (node (node (lf 7822230218758660702340) (lf 963857191004717086) (lf 8781650099156684619868) (lf 7822230218758660702340)) (node (lf 134702322458773) (lf 9371909845535072895004) (lf 134702322458773) (lf 134702322458773)) (node (lf 14967070931) (lf 127554355650596) (lf 14967070931) (lf 14967070931)) (node (lf 17114816731) (lf 738668407033200654) (lf 17114816731) (lf 17114816731))) (node (node (lf 121506572181645) (lf 1144021519413788718) (lf 121506572181645) (lf 121506572181645)) (node (lf 68723570860077) (lf 9298194933431208296488) (lf 68723570860077) (lf 68723570860077)) (node (lf 1843421) (lf 990873291009523732) (lf 1843421) (lf 1843421)) (node (lf 1135043461647171776) (lf 127553281327124) (lf 1135043461647171776) (lf 1135043461647171776))) (node (node (lf 99517413531813) (lf 1135030260728823904) (lf 99517413531813) (lf 99517413531813)) (node (lf 11806208975238779568176) (lf 8855446067257749012544) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15906726115) (lf 1071977666720940124) (lf 15906726115) (lf 15906726115)) (node (lf 3350935) (lf 90163174998048) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204357) (lf 3195229) (lf 108864268107808) (lf 1204357)) (node (lf 11342766215) (lf 1135043454868357240) (lf 11342766215) (lf 11342766215)) (node (lf 876623) (lf 9150593984532266614870) (lf 876623) (lf 876623)) (node (lf 139104396091621) (lf 5682263784414951669772) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 11745222791) (lf 963853892469833752) (lf 999902477677985840) (lf 11745222791)) (node (lf 61027123601455) (lf 9297915703657241051164) (lf 61027123601455) (lf 61027123601455)) (node (lf 1761367) (lf 135805256433676) (lf 1761367) (lf 1761367)) (node (lf 2007157) (lf 999907978323410956) (lf 2007157) (lf 2007157))) (node (node (lf 101165338640532) (lf 963877533915988008) (lf 101165338640532) (lf 101165338640532)) (node (lf 1368215) (lf 7084306415907579953182) (lf 1368215) (lf 1368215)) (node (lf 123709890928797) (lf 120959568076892) (lf 123709890928797) (lf 123709890928797)) (node (lf 16980484317) (lf 8117414147233648443406) (lf 16980484317) (lf 16980484317))) (node (node (lf 122606218076311) (lf 1116994971498381370) (lf 122606218076311) (lf 122606218076311)) (node (lf 103916399599773) (lf 9298023798844391161900) (lf 103916399599773) (lf 103916399599773)) (node (lf 134705812644005) (lf 13288669216) (lf 134705812644005) (lf 134705812644005)) (node (lf 3162395) (lf 846761396367786010) (lf 3162395) (lf 3162395)))) (node (node (node (lf 106501) (lf 3244397) (lf 129757942218784) (lf 106501)) (node (lf 128105521160357) (lf 7895918115857467949080) (lf 128105521160357) (lf 128105521160357)) (node (lf 1794187) (lf 98416223911956) (lf 1794187) (lf 1794187)) (node (lf 110621361578709332567834702) (lf 6936669403027247153164) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 14161240211) (lf 878300893853155356) (lf 129757942218800) (lf 14161240211)) (node (lf 62125695688745) (lf 7822203199355556839452) (lf 62125695688745) (lf 62125695688745)) (node (lf 991319) (lf 135799618535444) (lf 991319) (lf 991319)) (node (lf 16980549845) (lf 666610812995141646) (lf 16980549845) (lf 16980549845))) (node (node (lf 1286173) (lf 954870334929666092) (lf 1286173) (lf 1286173)) (node (lf 12953526441) (lf 9150539910550412492830) (lf 12953526441) (lf 12953526441)) (node (lf 69825364451415) (lf 76974941143052) (lf 69825364451415) (lf 69825364451415)) (node (lf 17114718399) (lf 1071984264193359886) (lf 17114718399) (lf 17114718399))) (node (node (lf 53328528777241) (lf 1135014321366990912) (lf 53328528777241) (lf 53328528777241)) (node (lf 9298010295745849426076) (lf 8412580084404233699374) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 128108608413863) (lf 103363220308010) (lf 128108608413863) (lf 128108608413863)) (node (lf 3424553) (lf 1062934181702877210) (lf 3424553) (lf 3424553)))) (node (node (node (lf 13355835527) (lf 3391859) (lf 990900780679266340) (lf 13355835527)) (node (lf 33538393350187) (lf 8855301930079440338968) (lf 33538393350187) (lf 33538393350187)) (node (lf 1695887) (lf 103363220791356) (lf 1695887) (lf 1695887)) (node (lf 62129856946225) (lf 1071933684510359564) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 117110136283283) (lf 1144021518205829148) (lf 999920076843630684) (lf 117110136283283)) (node (lf 1466531) (lf 8855274910680699322396) (lf 1466531) (lf 1466531)) (node (lf 6241869907) (lf 13289021472) (lf 6241869907) (lf 6241869907)) (node (lf 16712016057) (lf 8707556835206096961550) (lf 16712016057) (lf 16712016057))) (node (node (lf 51131384602653) (lf 878307492130979886) (lf 51131384602653) (lf 51131384602653)) (node (lf 9224227824150620029082) (lf 7822284270745919422504) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9371954918371161194654) (lf 990869992474640398) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 16980582593) (lf 8707601874500905631764) (lf 16980582593) (lf 16980582593))) (node (node (lf 1351717) (lf 1026938375871692886) (lf 1351717) (lf 1351717)) (node (lf 12819325103) (lf 8265096210403906191418) (lf 12819325103) (lf 12819325103)) (node (lf 136905372803241) (lf 999902480496836668) (lf 136905372803241) (lf 136905372803241)) (node (lf 3359031) (lf 127556637638682) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1155085) (lf 3473789) (lf 127555965780010) (lf 1155085)) (node (lf 59927477723173) (lf 7822131141761518780444) (lf 59927477723173) (lf 59927477723173)) (node (lf 14430134419) (lf 1112470481216372748) (lf 14430134419) (lf 14430134419)) (node (lf 2023669) (lf 1062926485121482764) (lf 2023669) (lf 2023669))) (node (node (lf 10671562903) (lf 1026907585788018718) (lf 1062977070307311710) (lf 10671562903)) (node (lf 9002839869819446395028) (lf 9298167905236374257692) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16846119067) (lf 103366105989162) (lf 16846119067) (lf 16846119067)) (node (lf 9372081034554964132026) (lf 1044925283033186318) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 990878240020267148) (lf 1008905281906409524) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 68723839311925) (lf 7084333445201925619756) (lf 68723839311925) (lf 68723839311925)) (node (lf 15369789603) (lf 1071938084302340116) (lf 15369789603) (lf 15369789603)) (node (lf 3178765) (lf 8707709960891962720276) (lf 3178765) (lf 3178765))) (node (node (lf 99517413499013) (lf 1035953271707844708) (lf 99517413499013) (lf 99517413499013)) (node (lf 11806208974138999439392) (lf 8855401042256591503444) (lf 11806208974138999439392) (lf 11806208974138999439392)) (node (lf 1126030764565946594) (lf 129757942448236) (lf 1126030764565946594) (lf 1126030764565946594)) (node (lf 3522881) (lf 1071946878649925664) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1204359) (lf 3342685) (lf 1062952873400696864) (lf 1204359)) (node (lf 11745419399) (lf 1144052856904466556) (lf 11745419399) (lf 11745419399)) (node (lf 1695949) (lf 9298240000213807661152) (lf 1695949) (lf 1695949)) (node (lf 139104127590573) (lf 666609713886167052) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1171597) (lf 1026904287253135384) (lf 120959567364144) (lf 1171597)) (node (lf 61027123585039) (lf 6862963500321660567580) (lf 61027123585039) (lf 61027123585039)) (node (lf 1108007568553951430) (lf 1112519959240359948) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8121131061) (lf 8191345237617185357836) (lf 8121131061) (lf 8121131061))) (node (node (lf 32437673631771) (lf 1026927928699289640) (lf 32437673631771) (lf 32437673631771)) (node (lf 4362543157) (lf 8412490003615593103390) (lf 4362543157) (lf 4362543157)) (node (lf 8265136760400524181660) (lf 129755661099116) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 139104664527037) (lf 990900779202871310) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 855771350710796430) (lf 954870336271843392) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 106115557138589) (lf 8855392013067104190508) (lf 106115557138589) (lf 106115557138589)) (node (lf 1062977070778040484) (lf 129751499767840) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3293467) (lf 1062934181702795290) (lf 3293467) (lf 3293467)))) (node (node (node (lf 9463472261) (lf 3162479) (lf 990882084149346340) (lf 9463472261)) (node (lf 1044936279962468516) (lf 7822176175558769311768) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1941709) (lf 9127223328) (lf 1941709) (lf 1941709)) (node (lf 110621361574202983892762670) (lf 1044919785340747788) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 46731190542357) (lf 954870333855924252) (lf 999907981544636476) (lf 46731190542357)) (node (lf 62126769446957) (lf 8486285986010308657180) (lf 62126769446957) (lf 62126769446957)) (node (lf 8120967253) (lf 135800021188634) (lf 8120967253) (lf 8120967253)) (node (lf 16443416757) (lf 8117234003248553295886) (lf 16443416757) (lf 16443416757))) (node (node (lf 51129505521691) (lf 1026915282369413164) (lf 51129505521691) (lf 51129505521691)) (node (lf 16711622809) (lf 9150593953745941037086) (lf 16711622809) (lf 16711622809)) (node (lf 105785658228184424664186910) (lf 999876092217769996) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (node (lf 17114833145) (lf 8117261028144852451348) (lf 17114833145) (lf 17114833145))) (node (node (lf 10625756950164884652056) (lf 1026937272601968724) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 4362592303) (lf 8855446057362144362542) (lf 4362592303) (lf 4362592303)) (node (lf 9076870068535266394278) (lf 15570370602) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3244331) (lf 990876586591256602) (lf 3244331) (lf 3244331)))) (node (node (node (lf 10268778631) (lf 3375481) (lf 1044957170347261988) (lf 10268778631)) (node (lf 24741897609229) (lf 9150539907251877609496) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040845519) (lf 120958292656220) (lf 16040845519) (lf 16040845519)) (node (lf 132507192107241) (lf 891802895568371724) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 99516071190661) (lf 783713205909569566) (lf 127558248611934) (lf 99516071190661)) (node (lf 93091568025198314593337380) (lf 8265006121918684200988) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8255168603) (lf 129754385448992) (lf 8255168603) (lf 8255168603)) (node (lf 8389615723) (lf 78068547059726) (lf 8389615723) (lf 8389615723))) (node (node (lf 51131384569869) (lf 1008913530592428078) (lf 51131384569869) (lf 51131384569869)) (node (lf 35738222026805) (lf 8265096200508301541416) (lf 35738222026805) (lf 35738222026805)) (node (lf 1843297) (lf 1071934785767456782) (lf 1843297) (lf 1843297)) (node (lf 16712081601) (lf 999880487445282836) (lf 16712081601) (lf 16712081601))) (node (node (lf 55528894341157) (lf 1117010368419266646) (lf 55528894341157) (lf 55528894341157)) (node (lf 17114325167) (lf 8855401027962940342330) (lf 17114325167) (lf 17114325167)) (node (lf 1117024664621465768) (lf 120959567724636) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3359035) (lf 1044956070164529178) (lf 3359035) (lf 3359035)))) (node (node (node (lf 9887652997285959254020) (lf 3408255) (lf 129755660517418) (lf 9887652997285959254020)) (node (lf 130304812884133) (lf 9150296715071022415900) (lf 130304812884133) (lf 130304812884133)) (node (lf 761941) (lf 1112479277309526028) (lf 761941) (lf 761941)) (node (lf 2007219) (lf 990868890009862156) (lf 2007219) (lf 2007219))) (node (node (lf 14429642899) (lf 1116979578335592478) (lf 14429642899) (lf 14429642899)) (node (lf 93696104730989123072213014) (lf 9150611967044938924060) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 68725718605853) (lf 129754385449002) (lf 68725718605853) (lf 68725718605853)) (node (lf 14020088513050675216444) (lf 990869989521440782) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1302559) (lf 1035935128759353396) (lf 1302559) (lf 1302559)) (node (lf 33538661785629) (lf 9150368781461153497132) (lf 33538661785629) (lf 33538661785629)) (node (lf 8634112179769926238370) (lf 84671522537498) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3293453) (lf 1062958373643583508) (lf 3293453) (lf 3293453))) (node (node (lf 6641602578041397330052) (lf 1117018065000661092) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1630403) (lf 9150593983432754987092) (lf 1630403) (lf 1630403)) (node (lf 62129722662957) (lf 5682236762817187397644) (lf 62129722662957) (lf 62129722662957)) (node (lf 3260741) (lf 120952453414944) (lf 3260741) (lf 3260741)))))) (node (node (node (node (node (lf 286725) (lf 3244363) (lf 103358119936032) (lf 286725)) (node (lf 8412526040113757855876) (lf 1080990367493259366) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 178127595274244) (lf 9150666041026793046100) (lf 178127595274244) (lf 178127595274244)) (node (lf 13429788193594314407980) (lf 6936615359831718608908) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 13758734477) (lf 878288798956634136) (lf 127558247759914) (lf 13758734477)) (node (lf 129753983254668) (lf 7084306414808068325404) (lf 129753983254668) (lf 129753983254668)) (node (lf 134705007206549) (lf 846775145632071692) (lf 134705007206549) (lf 134705007206549)) (node (lf 2056419) (lf 891816089708101644) (lf 2056419) (lf 2056419))) (node (node (lf 1253401) (lf 774711504212951080) (lf 1253401) (lf 1253401)) (node (lf 2023609) (lf 9150666010240467468316) (lf 2023609) (lf 2023609)) (node (lf 12839492374438441861204) (lf 13289021488) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 16980598973) (lf 846754799298150414) (lf 16980598973) (lf 16980598973))) (node (node (lf 52229017165847) (lf 864793392365174842) (lf 52229017165847) (lf 52229017165847)) (node (lf 95509714830349899516968988) (lf 7084387488397454164012) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 7315693605) (lf 127553684701210) (lf 7315693605) (lf 7315693605)) (node (lf 3293455) (lf 1044957169273520148) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1597579) (lf 3391845) (lf 129755660517408) (lf 1597579)) (node (lf 1333096278779019300) (lf 7084252369413516525592) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 1695939) (lf 9298276037806919712880) (lf 1695939) (lf 1695939)) (node (lf 9298226494919463764140) (lf 1044916486805815308) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1543675923) (lf 1134990678310223896) (lf 999920069864292400) (lf 1543675923)) (node (lf 130853629116558) (lf 8486276978811053899804) (lf 130853629116558) (lf 130853629116558)) (node (lf 6510272597) (lf 108861181583374) (lf 6510272597) (lf 6510272597)) (node (lf 7852564533) (lf 8707863078881247084556) (lf 7852564533) (lf 7852564533))) (node (node (lf 102815008792731) (lf 1144021519011135528) (lf 102815008792731) (lf 102815008792731)) (node (lf 8120705081) (lf 8855220868584682405918) (lf 8120705081) (lf 8120705081)) (node (lf 1826911) (lf 1071986465699643500) (lf 1826911) (lf 1826911)) (node (lf 14093884496544902529118) (lf 8191345238716696985614) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 8191210140077751713934) (lf 1026926277485690944) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 103915996946589) (lf 9150593961442522431532) (lf 103915996946589) (lf 103915996946589)) (node (lf 13208400242012121219110) (lf 108862658117668) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3277089) (lf 8707601877799440515098) (lf 3277089) (lf 3277089)))) (node (node (node (lf 11074183301) (lf 3342703) (lf 999889283538354212) (lf 11074183301)) (node (lf 90067113590792198824411146) (lf 7084333434206809341976) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1695823) (lf 90169081258020) (lf 1695823) (lf 1695823)) (node (lf 140203773452463) (lf 76969035431948) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 83418980840616371656237074) (lf 1026927927893983260) (lf 8707854098070271393852) (lf 83418980840616371656237074)) (node (lf 11216124835161333678124) (lf 6862999529118679597084) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 991329) (lf 90163376324640) (lf 991329) (lf 991329)) (node (lf 2040055) (lf 693632410088325134) (lf 2040055) (lf 2040055))) (node (node (lf 51129237069837) (lf 1116987274916986924) (lf 51129237069837) (lf 51129237069837)) (node (lf 94905178124558541550665754) (lf 7822194198753371848744) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123710025097375) (lf 693632417067646990) (lf 123710025097375) (lf 123710025097375)) (node (lf 17114800353) (lf 846758097832902676) (lf 17114800353) (lf 17114800353))) (node (node (lf 2885984291) (lf 1117009268907638868) (lf 2885984291) (lf 2885984291)) (node (lf 8523341883) (lf 7084387492795500675124) (lf 8523341883) (lf 8523341883)) (node (lf 128108608659625) (lf 120955406614576) (lf 128108608659625) (lf 128108608659625)) (node (lf 3309873) (lf 8117414153830718210074) (lf 3309873) (lf 3309873)))) (node (node (node (lf 106507) (lf 3539321) (lf 120952453464106) (lf 106507)) (node (lf 33538393350181) (lf 8855446045267516456984) (lf 33538393350181) (lf 33538393350181)) (node (lf 1974477) (lf 15570722952) (lf 1974477) (lf 1974477)) (node (lf 1974511) (lf 8781388846397831544844) (lf 1974511) (lf 1974511))) (node (node (lf 6641530511650192507012) (lf 878307491057238046) (lf 1071986466974711916) (lf 6641530511650192507012)) (node (lf 103915996881045) (lf 9150539909450900865052) (lf 103915996881045) (lf 103915996881045)) (node (lf 14832853203) (lf 98417296932900) (lf 14832853203) (lf 14832853203)) (node (lf 17114833147) (lf 127552878542862) (lf 17114833147) (lf 17114833147))) (node (node (lf 121506572230797) (lf 1116988374428614702) (lf 121506572230797) (lf 121506572230797)) (node (lf 33539064504349) (lf 9371900844932887904296) (lf 33539064504349) (lf 33539064504349)) (node (lf 15101321437) (lf 81372987654164) (lf 15101321437) (lf 15101321437)) (node (lf 1144052860462039232) (lf 108861583654932) (lf 1144052860462039232) (lf 1144052860462039232))) (node (node (lf 99517413499043) (lf 1035951072684589152) (lf 99517413499043) (lf 99517413499043)) (node (lf 35738222010401) (lf 8855392024062220468288) (lf 35738222010401) (lf 35738222010401)) (node (lf 7449960491) (lf 999920072682881116) (lf 7449960491) (lf 7449960491)) (node (lf 3277117) (lf 1071984264998666266) (lf 3277117) (lf 3277117))))) (node (node (node (node (lf 286739) (lf 3227993) (lf 15569649696) (lf 286739)) (node (lf 6912598055) (lf 1117024662070427760) (lf 6912598055) (lf 6912598055)) (node (lf 1035941177349128326) (lf 9372062998708729348180) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 139104127639781) (lf 1044913188270882828) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 9961593097067773902854) (lf 878300893584719896) (lf 1071986461069115434) (lf 9961593097067773902854)) (node (lf 1433647) (lf 8486258964412544385052) (lf 1433647) (lf 1433647)) (node (lf 134154714497172) (lf 1112510063635562508) (lf 134154714497172) (lf 134154714497172)) (node (lf 1859763) (lf 8707709956493916209164) (lf 1859763) (lf 1859763))) (node (node (lf 101715094446217) (lf 878300894658461736) (lf 101715094446217) (lf 101715094446217)) (node (lf 1564839) (lf 9372062967922403770396) (lf 1564839) (lf 1564839)) (node (lf 12839492374438441811996) (lf 135805524607024) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 16980549869) (lf 127552878673934) (lf 16980549869) (lf 16980549869))) (node (node (lf 52228882915343) (lf 1008913531397734458) (lf 52228882915343) (lf 52228882915343)) (node (lf 103916399665325) (lf 7896071249239915102252) (lf 103916399665325) (lf 103916399665325)) (node (lf 130307497681061) (lf 9127149600) (lf 130307497681061) (lf 130307497681061)) (node (lf 3227925) (lf 8781713109969049321492) (lf 3227925) (lf 3227925)))) (node (node (node (lf 7158066364012550996100) (lf 3457383) (lf 1071977664975962144) (lf 7158066364012550996100)) (node (lf 128104447402149) (lf 8855139800492854706200) (lf 128104447402149) (lf 128104447402149)) (node (lf 1794243) (lf 135799082385420) (lf 1794243) (lf 1794243)) (node (lf 62129856897071) (lf 6051225687487578062860) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 10403094675) (lf 774704907143184412) (lf 127558247759920) (lf 10403094675)) (node (lf 35737416622125) (lf 9371720694350722990108) (lf 35737416622125) (lf 35737416622125)) (node (lf 794711) (lf 135799618404372) (lf 794711) (lf 794711)) (node (lf 16712114389) (lf 8781713105571002810380) (lf 16712114389) (lf 16712114389))) (node (node (lf 8043618172539944263818) (lf 878304193461829676) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12416622761) (lf 8855301933377975222302) (lf 12416622761) (lf 12416622761)) (node (lf 69825498701911) (lf 76974941011980) (lf 69825498701911) (lf 69825498701911)) (node (lf 17114816735) (lf 1044957168870866958) (lf 17114816735) (lf 17114816735))) (node (node (lf 53328528793625) (lf 1116998270033264704) (lf 53328528793625) (lf 53328528793625)) (node (lf 9298023808194401697964) (lf 9372080991117006307372) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 128108608643271) (lf 1062939681140604964) (lf 128108608643271) (lf 128108608643271)) (node (lf 3326245) (lf 990876586591207450) (lf 3326245) (lf 3326245)))) (node (node (node (lf 10134560903) (lf 3482023) (lf 1044938478649311268) (lf 10134560903)) (node (lf 90068884532267569981440010) (lf 7822230218754297856024) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1695943) (lf 9127780400) (lf 1695943) (lf 1695943)) (node (lf 9372026984762365821102) (lf 999876089398689804) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 86321931657363) (lf 1116999920441557020) (lf 1062977068025610300) (lf 86321931657363)) (node (lf 417811) (lf 7822257242551085383708) (lf 417811) (lf 417811)) (node (lf 12691900407449786155032) (lf 12012879904) (lf 12691900407449786155032) (lf 12691900407449786155032)) (node (lf 2039929) (lf 8117261024846317568014) (lf 2039929) (lf 2039929))) (node (node (lf 51129505521685) (lf 878300895061114926) (lf 51129505521685) (lf 51129505521685)) (node (lf 138001394393243) (lf 8264925063722461151272) (lf 138001394393243) (lf 138001394393243)) (node (lf 140202699579551) (lf 78074452770830) (lf 140202699579551) (lf 140202699579551)) (node (lf 17114603713) (lf 1071938082556870676) (lf 17114603713) (lf 17114603713))) (node (node (lf 15235063971) (lf 1008923973604081750) (lf 15235063971) (lf 15235063971)) (node (lf 12953575599) (lf 8855401024664405458996) (lf 12953575599) (lf 12953575599)) (node (lf 136905372803301) (lf 130851011412016) (lf 136905372803301) (lf 136905372803301)) (node (lf 3424565) (lf 8781496940485470027802) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1155211) (lf 3391869) (lf 130849266073642) (lf 1155211)) (node (lf 59927477755949) (lf 6198817663272125448220) (lf 59927477755949) (lf 59927477755949)) (node (lf 14698586323) (lf 129751499858028) (lf 14698586323) (lf 14698586323)) (node (lf 1974505) (lf 990868890009813004) (lf 1974505) (lf 1974505))) (node (node (lf 7822230220957683957892) (lf 963877533244899358) (lf 1062977070173093980) (lf 7822230220957683957892)) (node (lf 6936804533563976614036) (lf 8412724189696705167388) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16846151899) (lf 1062947929356861476) (lf 16846151899) (lf 16846151899)) (node (lf 17114816699) (lf 738668407435853838) (lf 17114816699) (lf 17114816699))) (node (node (lf 121508719730837) (lf 878304193998700596) (lf 121508719730837) (lf 121508719730837)) (node (lf 68723570860061) (lf 9298239969427482083368) (lf 68723570860061) (lf 68723570860061)) (node (lf 6913040483) (lf 999880490264281108) (lf 6913040483) (lf 6913040483)) (node (lf 3318163) (lf 1062930883168043028) (lf 3318163) (lf 3318163))) (node (node (lf 95119098552453) (lf 1135030264486920288) (lf 95119098552453) (lf 95119098552453)) (node (lf 11806208975238779568160) (lf 9150593972437638709312) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16846266603) (lf 127558248104030) (lf 16846266603) (lf 16846266603)) (node (lf 3375425) (lf 999889283538255904) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1335429) (lf 3244381) (lf 990895278289027104) (lf 1335429)) (node (lf 15503532199) (lf 1135043458626453624) (lf 15503532199) (lf 15503532199)) (node (lf 647179) (lf 9372081014206750490710) (lf 647179) (lf 647179)) (node (lf 132507057823917) (lf 666609712812425228) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 11745353871) (lf 963877532842246168) (lf 127555965780016) (lf 11745353871)) (node (lf 61026184060943) (lf 9371702679952213475356) (lf 61026184060943) (lf 61026184060943)) (node (lf 122609976631495) (lf 1062947927746248716) (lf 122609976631495) (lf 122609976631495)) (node (lf 8389599349) (lf 127556637523980) (lf 8389599349) (lf 8389599349))) (node (node (lf 101165338640520) (lf 1008898684836642856) (lf 101165338640520) (lf 101165338640520)) (node (lf 2023591) (lf 8855193846986918133790) (lf 2023591) (lf 2023591)) (node (lf 139103322218653) (lf 120959567585372) (lf 139103322218653) (lf 139103322218653)) (node (lf 16980484285) (lf 8191201123528620867598) (lf 16980484285) (lf 16980484285))) (node (node (lf 105014032031887) (lf 1116999922454822970) (lf 105014032031887) (lf 105014032031887)) (node (lf 139100906021037) (lf 8265096202707324796972) (lf 139100906021037) (lf 139100906021037)) (node (lf 134706081079461) (lf 120955406614560) (lf 134706081079461) (lf 134706081079461)) (node (lf 3195163) (lf 108861986177050) (lf 3195163) (lf 3195163)))) (node (node (node (lf 2483200005) (lf 3260781) (lf 130857453862944) (lf 2483200005)) (node (lf 128104447385737) (lf 8264852997332330070040) (lf 128104447385737) (lf 128104447385737)) (node (lf 1925259) (lf 84671522562074) (lf 1925259) (lf 1925259)) (node (lf 110621361578709332567834670) (lf 891797398010150924) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 7748434236364146507923) (lf 878304192388087836) (lf 130857453862960) (lf 7748434236364146507923)) (node (lf 62126769446959) (lf 7895990175650529263644) (lf 62126769446959) (lf 62126769446959)) (node (lf 712729) (lf 108861583679508) (lf 712729) (lf 712729)) (node (lf 16980549813) (lf 666610813397794830) (lf 16980549813) (lf 16980549813))) (node (node (lf 18143888236565) (lf 963877534184423468) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953526425) (lf 9298113863140357341214) (lf 12953526425) (lf 12953526425)) (node (lf 69825364451359) (lf 846753704886894604) (lf 69825364451359) (lf 69825364451359)) (node (lf 17114587327) (lf 8781713106670514438158) (lf 17114587327) (lf 17114587327))) (node (node (lf 53330676293661) (lf 963886881576763476) (lf 53330676293661) (lf 53330676293661)) (node (lf 9298023808193998979228) (lf 8265096203806836424750) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 131407143526599) (lf 13288669226) (lf 131407143526599) (lf 131407143526599)) (node (lf 3457321) (lf 1071941381091835930) (lf 3457321) (lf 3457321)))) (node (node (node (lf 13355901063) (lf 3424627) (lf 127556637720612) (lf 13355901063)) (node (lf 26941055131661) (lf 7896161310237346398232) (lf 26941055131661) (lf 26941055131661)) (node (lf 14966972615) (lf 13289021576) (lf 14966972615) (lf 14966972615)) (node (lf 202317723713644) (lf 738667307521572876) (lf 202317723713644) (lf 202317723713644))) (node (node (lf 86321931657349) (lf 756691608145297438) (lf 127558114394204) (lf 86321931657349)) (node (lf 1466515) (lf 9150422815860589019164) (lf 1466515) (lf 1466515)) (node (lf 8255152219) (lf 13288529952) (lf 8255152219) (lf 8255152219)) (node (lf 1121531563521933496) (lf 8781343811501069385742) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 33537050976269) (lf 954858787842981934) (lf 33537050976269) (lf 33537050976269)) (node (lf 1126003273486450842) (lf 7896071247040891846696) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 9371954918371161129118) (lf 999877191729397774) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 16980517057) (lf 81367082024980) (lf 16980517057) (lf 16980517057))) (node (node (lf 29140078370853) (lf 1035945575126450262) (lf 29140078370853) (lf 29140078370853)) (node (lf 12819325087) (lf 8855392020763685584954) (lf 12819325087) (lf 12819325087)) (node (lf 1117024664621465828) (lf 127555966402620) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3424567) (lf 1062958374046236698) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1206980094170578948) (lf 3539325) (lf 1062952873400696874) (lf 1206980094170578948)) (node (lf 59926403915789) (lf 7895918118056491204636) (lf 59926403915789) (lf 59926403915789)) (node (lf 14698569875) (lf 98415686189068) (lf 14698569875) (lf 14698569875)) (node (lf 2056437) (lf 1071933684510441484) (lf 2056437) (lf 2056437))) (node (node (lf 10268893319) (lf 1026927928028200990) (lf 1071984269562069086) (lf 10268893319)) (node (lf 9002857884217955877012) (lf 9371954881531346681884) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9224371956933029675162) (lf 13289021482) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2072701) (lf 8707601871202370748430) (lf 2072701) (lf 2072701))) (node (node (lf 990895282651873428) (lf 1008913530995081268) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 35738221912093) (lf 7822203208151649861676) (lf 35738221912093) (lf 35738221912093)) (node (lf 15772475619) (lf 84671522406426) (lf 15772475619) (lf 15772475619)) (node (lf 3195149) (lf 8781496937186935144468) (lf 3195149) (lf 3195149))) (node (node (lf 125906229502117) (lf 1080989264223535204) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953575613) (lf 9150548947436481200212) (lf 12953575613) (lf 12953575613)) (node (lf 1941613) (lf 130857454076014) (lf 1941613) (lf 1941613)) (node (lf 3547567) (lf 3221569568) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1335431) (lf 3162463) (lf 1071960072789655584) (lf 1335431)) (node (lf 15503581351) (lf 5829873772398985314328) (lf 15503581351) (lf 15503581351)) (node (lf 1679555) (lf 9372026976508780085344) (lf 1679555) (lf 1679555)) (node (lf 9298240007368016167116) (lf 6936642381429482881036) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1171593) (lf 1026927927625547800) (lf 122059079008304) (lf 1171593)) (node (lf 131403384938639) (lf 7084324429206577840156) (lf 131403384938639) (lf 131403384938639)) (node (lf 1108007568553951382) (lf 806234502782550030) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8389566565) (lf 1044956069225005068) (lf 8389566565) (lf 8389566565))) (node (node (lf 85231410240267290920763402) (lf 1080956278874701864) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 3825639465) (lf 7084333437505344225310) (lf 3825639465) (lf 3825639465)) (node (lf 9298167940976811344028) (lf 130855172726894) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 139104664395965) (lf 999907978457628686) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 999886538786652302) (lf 963875882702389312) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 139101174472885) (lf 9150539918246993887276) (lf 139101174472885) (lf 139101174472885)) (node (lf 1099005867797004452) (lf 130851011412000) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3326235) (lf 1071941381091754010) (lf 3326235) (lf 3326235)))) (node (node (node (lf 10000343173) (lf 3211631) (lf 127554355019812) (lf 10000343173)) (node (lf 1044928033423917192) (lf 6420241640352802766872) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1679501) (lf 12013600800) (lf 1679501) (lf 1679501)) (node (lf 132507192090855) (lf 8707556834106585333772) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 46732801155093) (lf 963856091493089308) (lf 1062958376327938108) (lf 46732801155093)) (node (lf 62126769446953) (lf 8855220867485170778140) (lf 62126769446953) (lf 62126769446953)) (node (lf 6510256153) (lf 1062934181702950938) (lf 6510256153) (lf 6510256153)) (node (lf 991351) (lf 8191020979543525720078) (lf 991351) (lf 991351))) (node (node (lf 15944730714125) (lf 1026927928967725100) (lf 15944730714125) (lf 15944730714125)) (node (lf 1531963) (lf 9298194927933650157598) (lf 1531963) (lf 1531963)) (node (lf 105785658228184424664121374) (lf 127552745177100) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 17114833137) (lf 8191048004439824875540) (lf 17114833137) (lf 17114833137))) (node (node (lf 10625756967207516225564) (lf 1026937276360065108) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 4362592287) (lf 9298194936729743179822) (lf 4362592287) (lf 4362592287)) (node (lf 9076843046387410583718) (lf 129751499767850) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3309867) (lf 999883785980215322) (lf 3309867) (lf 3309867)))) (node (node (node (lf 92919001325703) (lf 3408249) (lf 1062977066414997540) (lf 92919001325703)) (node (lf 59926403964965) (lf 9298113859841822457880) (lf 59926403964965) (lf 59926403964965)) (node (lf 14966972559) (lf 120955406835804) (lf 14966972559) (lf 14966972559)) (node (lf 16175194349) (lf 8117306059743079727116) (lf 16175194349) (lf 16175194349))) (node (node (lf 117108257235077) (lf 810734803673841694) (lf 1062971571138560094) (lf 117108257235077)) (node (lf 93091568025198314593337364) (lf 8855301932278463594524) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6376087579) (lf 135805524607008) (lf 6376087579) (lf 6376087579)) (node (lf 8389615707) (lf 846754799298019342) (lf 8389615707) (lf 8389615707))) (node (node (lf 86322065875085) (lf 1026916381881040942) (lf 86322065875085) (lf 86322065875085)) (node (lf 35738222026797) (lf 8486457129393218813992) (lf 35738222026797) (lf 35738222026797)) (node (lf 6510338141) (lf 693635715602530324) (lf 6510338141) (lf 6510338141)) (node (lf 16711950529) (lf 127553281277972) (lf 16711950529) (lf 16711950529))) (node (node (lf 88255274378863047984037892) (lf 1135024766928781398) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 17114325151) (lf 8855446063959214129210) (lf 17114325151) (lf 17114325151)) (node (lf 1117024664621449384) (lf 122059079352414) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3391803) (lf 8781641055673546145818) (lf 3391803) (lf 3391803)))) (node (node (node (lf 10537246853) (lf 3441023) (lf 130855172161578) (lf 10537246853)) (node (lf 130303739076749) (lf 9297870667660967264284) (lf 130303739076749) (lf 130303739076749)) (node (lf 6241820693) (lf 98415686270988) (lf 6241820693) (lf 6241820693)) (node (lf 2056439) (lf 999876089398820876) (lf 2056439) (lf 2056439))) (node (node (lf 10671546503) (lf 1116999920575774750) (lf 10671546503) (lf 10671546503)) (node (lf 1515699) (lf 9298185919634883772444) (lf 1515699) (lf 1515699)) (node (lf 68725987057749) (lf 135805524607018) (lf 68725987057749) (lf 68725987057749)) (node (lf 14020088513050138345532) (lf 999877188910399502) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 18144022454295) (lf 1080971125033140276) (lf 18144022454295) (lf 18144022454295)) (node (lf 68723570810925) (lf 9297942734051098345516) (lf 68723570810925) (lf 68723570810925)) (node (lf 1876069) (lf 846761401468289050) (lf 1876069) (lf 1876069)) (node (lf 3326221) (lf 1071965572898340884) (lf 3326221) (lf 3326221))) (node (node (lf 8412526040113757855906) (lf 1135032459752079460) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1728707) (lf 9298185950421209350228) (lf 1728707) (lf 1728707)) (node (lf 68727060930605) (lf 639588115048153100) (lf 68727060930605) (lf 68727060930605)) (node (lf 3293509) (lf 122052099260448) (lf 3293509) (lf 3293509)))))) (node (node (node (node (node (lf 155655) (lf 3260747) (lf 13287948320) (lf 155655)) (node (lf 1368103) (lf 1117019164512288870) (lf 1368103) (lf 1368103)) (node (lf 127008023044231) (lf 9298239993616737894484) (lf 127008023044231) (lf 127008023044231)) (node (lf 13429788191944845590572) (lf 891790800940285964) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 7527046286980775231620) (lf 878294296514854936) (lf 1071978764487606314) (lf 7527046286980775231620)) (node (lf 129754989961356) (lf 7822176177757792567324) (lf 129754989961356) (lf 129754989961356)) (node (lf 134155184283858) (lf 108863664783372) (lf 134155184283858) (lf 134155184283858)) (node (lf 2056403) (lf 8117414146134136815628) (lf 2056403) (lf 2056403))) (node (node (lf 2214797333) (lf 878296496611885096) (lf 2214797333) (lf 2214797333)) (node (lf 1564851) (lf 9298239962830412316700) (lf 1564851) (lf 1564851)) (node (lf 12839366271999406669852) (lf 135804450734128) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 139105067180253) (lf 108861181001742) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 34636831121423) (lf 878307492936286266) (lf 34636831121423) (lf 34636831121423)) (node (lf 106115557187765) (lf 7822257251347178405932) (lf 106115557187765) (lf 106115557187765)) (node (lf 13134604257418382426148) (lf 1062934183582466074) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3326223) (lf 8781650059574266019860) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1335443) (lf 3359079) (lf 130855172161568) (lf 1335443)) (node (lf 1333096279248805926) (lf 7822122132363240767512) (lf 1333096279248805926) (lf 1333096279248805926)) (node (lf 1794255) (lf 9372081028500401651824) (lf 1794255) (lf 1794255)) (node (lf 9298240007367613317292) (lf 8707529812508821061644) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1812111379) (lf 711654512359882780) (lf 127558113525808) (lf 1812111379)) (node (lf 130854635823246) (lf 8855211860285916020764) (lf 130854635823246) (lf 130854635823246)) (node (lf 712789) (lf 1062947927880466446) (lf 712789) (lf 712789)) (node (lf 7852433461) (lf 8781650055176219508748) (lf 7852433461) (lf 7852433461))) (node (node (lf 102814874558611) (lf 783720902490964012) (lf 102814874558611) (lf 102814874558611)) (node (lf 8120639529) (lf 9150368773764572102686) (lf 8120639529) (lf 8120639529)) (node (lf 53332690034775) (lf 639588122027474956) (lf 53332690034775) (lf 53332690034775)) (node (lf 14093884496544902529086) (lf 1044956069359222798) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 35736342749213) (lf 1026927930309902400) (lf 35736342749213) (lf 35736342749213)) (node (lf 139100905971885) (lf 9298167914032467279916) (lf 139100905971885) (lf 139100905971885)) (node (lf 1612353544697692198) (lf 990882087102545956) (lf 1612353544697692198) (lf 1612353544697692198)) (node (lf 3326241) (lf 84665616908314) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1105927) (lf 3408241) (lf 127554355068964) (lf 1105927)) (node (lf 90068884478223274941366282) (lf 7822203197156533583896) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449862223) (lf 12013600810) (lf 7449862223) (lf 7449862223)) (node (lf 9372026984762366017742) (lf 846753699786391564) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 83418980840614172431630340) (lf 1080949681804935196) (lf 8781641074365243818044) (lf 83418980840614172431630340)) (node (lf 11216124835161333661736) (lf 7084360458003596869660) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 794649) (lf 90167939727392) (lf 794649) (lf 794649)) (node (lf 2089207) (lf 693632410759413774) (lf 2089207) (lf 2089207))) (node (node (lf 51131384569883) (lf 1116999921515298860) (lf 51131384569883) (lf 51131384569883)) (node (lf 94905178124557991190806554) (lf 8264916056523206393896) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 140202833862815) (lf 78074452639758) (lf 140202833862815) (lf 140202833862815)) (node (lf 17114800321) (lf 990873288056242196) (lf 17114800321) (lf 17114800321))) (node (node (lf 2886000675) (lf 1135023663659057236) (lf 2886000675) (lf 2886000675)) (node (lf 8523341871) (lf 9297996781644673400884) (lf 8523341871) (lf 8523341871)) (node (lf 136905372803303) (lf 122054918258736) (lf 136905372803303) (lf 136905372803303)) (node (lf 3326257) (lf 8191201130125690634266) (lf 3326257) (lf 3326257)))) (node (node (node (lf 122891) (lf 3187075) (lf 122052099309610) (lf 122891)) (node (lf 26941055082509) (lf 9150593950447406153752) (lf 26941055082509) (lf 26941055082509)) (node (lf 1974497) (lf 15570370679) (lf 1974497) (lf 1974497)) (node (lf 16175177961) (lf 76969035513868) (lf 16175177961) (lf 16175177961))) (node (node (lf 7822122132367603810436) (lf 954849991749959710) (lf 1044957174105358428) (lf 7822122132367603810436)) (node (lf 134702859460773) (lf 9298113862040845713436) (lf 134702859460773) (lf 134702859460773)) (node (lf 16846135515) (lf 108863664980004) (lf 16846135515) (lf 16846135515)) (node (lf 16980599019) (lf 1062927584633028622) (lf 16980599019) (lf 16980599019))) (node (node (lf 121508719730843) (lf 1116999921649516590) (lf 121508719730843) (lf 121508719730843)) (node (lf 68723570860085) (lf 8265105207707556298792) (lf 68723570860085) (lf 68723570860085)) (node (lf 15101321437) (lf 846758102933405716) (lf 15101321437) (lf 15101321437)) (node (lf 1144052859925168320) (lf 990873288056373268) (lf 1144052859925168320) (lf 1144052859925168320))) (node (node (lf 125905692565667) (lf 1117015862219309152) (lf 125905692565667) (lf 125905692565667)) (node (lf 35738221944865) (lf 9150539929242110165056) (lf 35738221944865) (lf 35738221944865)) (node (lf 7181459499) (lf 127558113886300) (lf 7181459499) (lf 7181459499)) (node (lf 3309885) (lf 8781713113267584204826) (lf 3309885) (lf 3309885))))) (node (node (node (node (lf 1106053) (lf 3342681) (lf 129749620228128) (lf 1106053)) (node (lf 11342766243) (lf 1135039060579942512) (lf 11342766243) (lf 11342766243)) (node (lf 8486466157489704943750) (lf 9372081013107238862932) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 130307900350637) (lf 8707502790911056789516) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 9961593105863866925062) (lf 864774700667502616) (lf 108864268107824) (lf 9961593105863866925062)) (node (lf 26941189349391) (lf 8855193845887406506012) (lf 26941189349391) (lf 26941189349391)) (node (lf 1098999269653364884) (lf 1112511163147206668) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1728691) (lf 8781496932788888633356) (lf 1728691) (lf 1728691))) (node (node (lf 828746454143238280) (lf 878307491728326696) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1564823) (lf 9372080982320913285148) (lf 1564823) (lf 1564823)) (node (lf 139103053766813) (lf 130853897093168) (lf 139103053766813) (lf 139103053766813)) (node (lf 16980549853) (lf 1062927584633159694) (lf 16980549853) (lf 16980549853))) (node (node (lf 86441664369572064459407374) (lf 1026922978950807610) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 103916399665309) (lf 8265006130714777223212) (lf 103916399665309) (lf 103916399665309)) (node (lf 134706081112293) (lf 9127198752) (lf 134706081112293) (lf 134706081112293)) (node (lf 3277077) (lf 84665214173210) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1409392645) (lf 3178861) (lf 127558247759904) (lf 1409392645)) (node (lf 128104447402121) (lf 9150287705672744402968) (lf 128104447402121) (lf 128104447402121)) (node (lf 1925315) (lf 98415821258766) (lf 1925315) (lf 1925315)) (node (lf 69826572574767) (lf 693631311247785996) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 14161191059) (lf 878296495806578716) (lf 1062971565098647600) (lf 14161191059)) (node (lf 62125695688749) (lf 6862972507520915324956) (lf 62125695688749) (lf 62125695688749)) (node (lf 8120967255) (lf 738671706172063764) (lf 8120967255) (lf 8120967255)) (node (lf 16712114357) (lf 666610812324053006) (lf 16712114357) (lf 16712114357))) (node (node (lf 8043618171440365453450) (lf 878307491996762156) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12416622745) (lf 8265096195010743402526) (lf 12416622745) (lf 12416622745)) (node (lf 53332690001951) (lf 738667313829806092) (lf 53332690001951) (lf 53332690001951)) (node (lf 17114816703) (lf 8781650056275731136526) (lf 17114816703) (lf 17114816703))) (node (node (lf 53330676293663) (lf 1116999922857476160) (lf 53330676293663) (lf 53330676293663)) (node (lf 9298023808194401697948) (lf 7822284274044454305838) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 131407277777095) (lf 1071946880395362340) (lf 131407277777095) (lf 131407277777095)) (node (lf 3375401) (lf 999883785980166170) (lf 3375401) (lf 3375401)))) (node (node (node (lf 11208302727) (lf 3539313) (lf 8707709969688055742500) (lf 11208302727)) (node (lf 1417261) (lf 7822257240352062128152) (lf 1417261) (lf 1417261)) (node (lf 1827023) (lf 16577003568) (lf 1827023) (lf 1827023)) (node (lf 9372026984762097385646) (lf 127552744325132) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 99516071190675) (lf 1134992877333479452) (lf 1071984267280367676) (lf 99516071190675)) (node (lf 1482931) (lf 8264979100320919928860) (lf 1482931) (lf 1482931)) (node (lf 1794139) (lf 16576282656) (lf 1794139) (lf 1794139)) (node (lf 1693419988264583224) (lf 8191048001141289992206) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 33537319477261) (lf 837765197531136046) (lf 33537319477261) (lf 33537319477261)) (node (lf 855787295844221082) (lf 9297942731852075089960) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 9371954918371161194702) (lf 846754804398522382) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 16980582641) (lf 738671705970737172) (lf 16980582641) (lf 16980582641))) (node (node (lf 15235080355) (lf 1008923977362178134) (lf 15235080355) (lf 15235080355)) (node (lf 12953575583) (lf 8855446060660679245876) (lf 12953575583) (lf 12953575583)) (node (lf 132506789388457) (lf 108864268730428) (lf 132506789388457) (lf 132506789388457)) (node (lf 3473717) (lf 990900780008177690) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1171595) (lf 3416479) (lf 108864268107818) (lf 1171595)) (node (lf 59926672416781) (lf 6346391615862070296604) (lf 59926672416781) (lf 59926672416781)) (node (lf 14295916691) (lf 130853897306222) (lf 14295916691) (lf 14295916691)) (node (lf 1007733) (lf 999876089398771724) (lf 1007733) (lf 1007733))) (node (node (lf 7822230220957885309060) (lf 1008893187278503966) (lf 1071984269427851356) (lf 7822230220957885309060)) (node (lf 9002857885867424759972) (lf 8855446047466539712540) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14967070875) (lf 1071955128611618852) (lf 14967070875) (lf 14967070875)) (node (lf 16846250171) (lf 891802895702589454) (lf 16846250171) (lf 16846250171))) (node (node (lf 121508719730829) (lf 878307492533633076) (lf 121508719730829) (lf 121508719730829)) (node (lf 35738221977645) (lf 9372080988917983051816) (lf 35738221977645) (lf 35738221977645)) (node (lf 15504023779) (lf 127553282048020) (lf 15504023779) (lf 15504023779)) (node (lf 3547567) (lf 1071938082557001748) (lf 3547567) (lf 3547567))) (node (node (lf 125905692598437) (lf 1144037459983581280) (lf 125905692598437) (lf 125905692598437)) (node (lf 11806208975238779502624) (lf 9372026958916594040896) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 16040943843) (lf 1062971566977810526) (lf 16040943843) (lf 16040943843)) (node (lf 3408193) (lf 127554354970656) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1597573) (lf 3277149) (lf 999902477677985824) (lf 1597573)) (node (lf 11745419427) (lf 1144050657881211000) (lf 11745419427) (lf 11745419427)) (node (lf 876635) (lf 9298185957018279116896) (lf 876635) (lf 876635)) (node (lf 139104396091597) (lf 6051198665889813790732) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 13892837519) (lf 1008889888743620632) (lf 1062952873400696880) (lf 13892837519)) (node (lf 61026049810471) (lf 6420241642551826022428) (lf 61026049810471) (lf 61026049810471)) (node (lf 118211661586583) (lf 1112518859728715788) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121131109) (lf 1062958373106712588) (lf 8121131109) (lf 8121131109))) (node (node (lf 101165338624136) (lf 1008913530189774888) (lf 101165338624136) (lf 101165338624136)) (node (lf 2023575) (lf 6420241643651337650206) (lf 2023575) (lf 2023575)) (node (lf 139103053717661) (lf 15570878643) (lf 139103053717661) (lf 139103053717661)) (node (lf 16980353213) (lf 1044938477172916238) (lf 16980353213) (lf 16980353213))) (node (node (lf 122606218076303) (lf 1135009370007896122) (lf 122606218076303) (lf 122606218076303)) (node (lf 139100906021021) (lf 8412670155297269645356) (lf 139100906021021) (lf 139100906021021)) (node (lf 1099008067021611234) (lf 122054918258720) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 3244315) (lf 990876586591125530) (lf 3244315) (lf 3244315)))) (node (node (node (lf 172037) (lf 3309933) (lf 1071986461069115424) (lf 172037)) (node (lf 128105521160329) (lf 8855148807692109463576) (lf 128105521160329) (lf 128105521160329)) (node (lf 8634058124478226382986) (lf 84671523119130) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 110620845065368920025317422) (lf 8117261023746805940236) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1220629) (lf 878307490923020316) (lf 1071986461069115440) (lf 1220629)) (node (lf 35737416605737) (lf 8264925057125391384604) (lf 35737416605737) (lf 35737416605737)) (node (lf 8120885273) (lf 990890334245060628) (lf 8120885273) (lf 8120885273)) (node (lf 16443547861) (lf 6936642382528994508814) (lf 16443547861) (lf 16443547861))) (node (node (lf 18143888236557) (lf 1008900883859898412) (lf 18143888236557) (lf 18143888236557)) (node (lf 12416524441) (lf 8855401012569777553438) (lf 12416524441) (lf 12416524441)) (node (lf 69825364418591) (lf 108861047504908) (lf 69825364418591) (lf 69825364418591)) (node (lf 140203773386943) (lf 693635708623208468) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 53330676293657) (lf 1008922874092453972) (lf 53330676293657) (lf 53330676293657)) (node (lf 1564735) (lf 8855392014166615818286) (lf 1564735) (lf 1564735)) (node (lf 131407143297191) (lf 120955406614570) (lf 131407143297191) (lf 131407143297191)) (node (lf 3162411) (lf 846761396367917082) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13356032135) (lf 3539315) (lf 1044956070835617828) (lf 13356032135)) (node (lf 59926672416811) (lf 8265096191712208519192) (lf 59926672416811) (lf 59926672416811)) (node (lf 16040714439) (lf 16577511560) (lf 16040714439) (lf 16040714439)) (node (lf 1657386792662171696) (lf 738667307924226060) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 99516339658901) (lf 774706006654812190) (lf 1062970471626932316) (lf 99516339658901)) (node (lf 1482805) (lf 9297996768450533867548) (lf 1482805) (lf 1482805)) (node (lf 6241869851) (lf 120952453488672) (lf 6241869851) (lf 6241869851)) (node (lf 2056315) (lf 738668406630514702) (lf 2056315) (lf 2056315))) (node (node (lf 51129237020685) (lf 954870335063883822) (lf 51129237020685) (lf 51129237020685)) (node (lf 1126004372998078618) (lf 8265006128515753967656) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9371954918370892693662) (lf 127552879394830) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 16980385985) (lf 108861583605780) (lf 16980385985) (lf 16980385985))) (node (node (lf 55528357437477) (lf 1080981571400237142) (lf 55528357437477) (lf 55528357437477)) (node (lf 17114325179) (lf 9150539925943575281722) (lf 17114325179) (lf 17114325179)) (node (lf 9150666052579048063144) (lf 1062952875280138300) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3473719) (lf 1071965573300994074) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1206988890263601156) (lf 3359103) (lf 120959567364138) (lf 1206988890263601156)) (node (lf 59927477723149) (lf 8264852999531353325596) (lf 59927477723149) (lf 59927477723149)) (node (lf 8043744303020015894674) (lf 135799081533452) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2007267) (lf 846753699786522636) (lf 2007267) (lf 2007267))) (node (node (lf 14429659287) (lf 1080950781316562974) (lf 8781713150650979549278) (lf 14429659287)) (node (lf 516153) (lf 8486529180390187106332) (lf 516153) (lf 516153)) (node (lf 1810525) (lf 135804450734122) (lf 1810525) (lf 1810525)) (node (lf 68726792364093) (lf 8781388847497343172622) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 990895282651873420) (lf 1026919680415924276) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 68723839311917) (lf 8264925065921484406828) (lf 68723839311917) (lf 68723839311917)) (node (lf 15504007331) (lf 738675010411200538) (lf 15504007331) (lf 15504007331)) (node (lf 3244301) (lf 990900779605524500) (lf 3244301) (lf 3244301))) (node (node (lf 125905692565637) (lf 1080989267981631588) (lf 125905692565637) (lf 125905692565637)) (node (lf 12953559225) (lf 8412724220483030745172) (lf 12953559225) (lf 12953559225)) (node (lf 68727060930667) (lf 1071986462813962348) (lf 68727060930667) (lf 68727060930667)) (node (lf 3178821) (lf 103358119886880) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1597575) (lf 3211615) (lf 120959567364128) (lf 1597575)) (node (lf 15503515783) (lf 6346382606463792283672) (lf 15503515783) (lf 15503515783)) (node (lf 1794253) (lf 9298240003512342544486) (lf 1794253) (lf 1794253)) (node (lf 9298240007368016167084) (lf 891794099475218444) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1155209) (lf 1080971123154092056) (lf 15570878512) (lf 1155209)) (node (lf 131404458745999) (lf 7822194192156302082076) (lf 131404458745999) (lf 131404458745999)) (node (lf 1108003719927611542) (lf 98415820488718) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8389566549) (lf 8707854071681992327180) (lf 8389566549) (lf 8389566549))) (node (node (lf 85232590831888008332066826) (lf 1080971124227833896) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 8120639541) (lf 7895990176750040891422) (lf 8120639541) (lf 8120639541)) (node (lf 9298167940976811278492) (lf 135805659562094) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 139104127525053) (lf 127556637540366) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 999903581552459926) (lf 963877535526600768) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 106115557073053) (lf 9298113870836938735660) (lf 106115557073053) (lf 106115557073053)) (node (lf 1099008066820260004) (lf 90169080627236) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3440927) (lf 738675004102967322) (lf 3440927) (lf 3440927)))) (node (node (node (lf 11074084997) (lf 3244399) (lf 1062939679261016100) (lf 11074084997)) (node (lf 1044936279962468488) (lf 7822194189957278826520) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 15906611405) (lf 9127780384) (lf 15906611405) (lf 15906611405)) (node (lf 132507192058031) (lf 8781343810401557757964) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 46732801187861) (lf 1008892087766876188) (lf 1071965575582695484) (lf 46732801187861)) (node (lf 11215908654132681343016) (lf 9150368772665060474908) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 991317) (lf 1062934182441615386) (lf 991317) (lf 991317)) (node (lf 1040503) (lf 1044916486940033038) (lf 1040503) (lf 1040503))) (node (node (lf 33537051025429) (lf 1035935128222482476) (lf 33537051025429) (lf 33537051025429)) (node (lf 33539064422427) (lf 9298239963929923944478) (lf 33539064422427) (lf 33539064422427)) (node (lf 123710025195735) (lf 1062926487001071628) (lf 123710025195735) (lf 123710025195735)) (node (lf 17114833121) (lf 8781343814799604269076) (lf 17114833121) (lf 17114833121))) (node (node (lf 10625756967207516225560) (lf 1035944475614822484) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 8523358271) (lf 9298239972726016966702) (lf 8523358271) (lf 8523358271)) (node (lf 9076870067985174806694) (lf 130851011412010) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3326251) (lf 127553683980314) (lf 3326251) (lf 3326251)))) (node (node (node (lf 10268778629) (lf 3424633) (lf 1071984265669754916) (lf 10268778629)) (node (lf 33538124898317) (lf 9371900836136794882072) (lf 33538124898317) (lf 33538124898317)) (node (lf 16040714383) (lf 135804451094620) (lf 16040714383) (lf 16040714383)) (node (lf 16175194349) (lf 8191093036038052151308) (lf 16175194349) (lf 16175194349))) (node (node (lf 117110136316053) (lf 878300893987373086) (lf 1071978770393317470) (lf 117110136316053)) (node (lf 93091568007182266614972436) (lf 8265096193911231774748) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 6107586587) (lf 130853897093152) (lf 6107586587) (lf 6107586587)) (node (lf 8389615675) (lf 108861180870670) (lf 8389615675) (lf 8389615675))) (node (node (lf 103914386186389) (lf 1026927929101942830) (lf 103914386186389) (lf 103914386186389)) (node (lf 35738222026781) (lf 8855392010868080934952) (lf 35738222026781) (lf 35738222026781)) (node (lf 53332690051105) (lf 81372987523092) (lf 53332690051105) (lf 53332690051105)) (node (lf 16175079617) (lf 1062930883167993876) (lf 16175079617) (lf 16175079617))) (node (node (lf 88255274414894044026257412) (lf 1144031966183538774) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 9371810785588751483038) (lf 9298239979323086733370) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1925227) (lf 15570878600) (lf 1925227) (lf 1925227)) (node (lf 3440955) (lf 1044957169676173338) (lf 3440955) (lf 3440955)))) (node (node (node (lf 11610988677) (lf 3473791) (lf 127558113525802) (lf 11610988677)) (node (lf 130304812884109) (lf 9371657643955939688476) (lf 130304812884109) (lf 130304812884109)) (node (lf 696341) (lf 135799081615372) (lf 696341) (lf 696341)) (node (lf 2023651) (lf 127552744456204) (lf 2023651) (lf 2023651))) (node (node (lf 14429708439) (lf 1134993976845107230) (lf 14429708439) (lf 14429708439)) (node (lf 1564857) (lf 9371972895929856196636) (lf 1564857) (lf 1564857)) (node (lf 53332555767837) (lf 130853897093162) (lf 53332555767837) (lf 53332555767837)) (node (lf 14020088509751603462204) (lf 127552878624782) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 18144022454287) (lf 1116999922052169780) (lf 18144022454287) (lf 18144022454287)) (node (lf 68723570745373) (lf 6862999537914772619308) (lf 68723570745373) (lf 68723570745373)) (node (lf 7315693667) (lf 108861987029018) (lf 7315693667) (lf 7315693667)) (node (lf 3162383) (lf 1044956069761875988) (lf 3162383) (lf 3162383))) (node (node (lf 8412490009117514285188) (lf 1135032463510175844) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1859779) (lf 8855473099850629562452) (lf 1859779) (lf 1859779)) (node (lf 68726792429613) (lf 6051171644292049518604) (lf 68726792429613) (lf 68726792429613)) (node (lf 3342661) (lf 15569600544) (lf 3342661) (lf 3342661)))))))
set_option maxRecDepth 524288 in
private def p32029 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10368e481a1034a46c437a843300e2009400c842b00de23bc0ce91db01e6066c2a78311061a1994336840d0ec906868e481a5236201c4037874b034223be44991c9086610ac47785552395224e0d291c90dea10cc0388025003210ac0378893033a476c079819b06220c3439a83cf230e153a449c893239210cc211842b00de27342aa84690cca0a9446d85612162419c14c8f0a939b224c8e48423085611a43a184c511f5224e8e48433084610ac0d791cb0aaa276426289ad111f1d0c23441a5a392108c21591a5112606944e6888e83ab075481c49d9884610ac4e6c74b08d126768348f0d053242d2449d1c91126273425a8896912726742568892933b46940db84c9096227643a3899ca34b47242198071085601bc8d2854f033a472c47588ef0962220a8d2d1a5239210cc211842b234e15548e588ef110611a43ad84c911f5469e038806f079e03fc0cd51a5a3921bd42198071004a0064215806f111e06748ed854f0d9603fc0cd830d230f1d943b386650cda103636a86790cee127c2dd840c911f223c4d091a5112d223e8c391a7111d461e0db9186a39347748e491e123c7473c47151e1a3ba01c4036806f0ebe15a42b591cb0142474c453817711ee1bd421a8423004600441cf839b11ae188c2fe9157216608d40fd51d380e201b48e98e3102a23eea1a2c2cb02360d128efc2cb06894776038806f0ad206728edc07100de476618182ff033547268e7856b00e201b40378569033a475447089012392475c1f5835906f205dc45351d780e201bc2b4819d00da0c8419188d51106018405051c98db21afc038806f0ad206748ea87ed10f221dc3938629054a236c31791c891c347543e8874511c223ec1b086bd064a1a541f587f110bf218442f86cea3ab0ee41df88e10fa224028e9c137027639ea8e8c87910ed473e2b491caa39b45c41f551cb80e201bc8e58fbd02fe3c2a8e5c07100de06040c48ec8a393119c47b51c780e201bc2b2819ca38b13740c6811ea387029c08f51c1a36a01da8dfc7ed03d946f608f91bba22e1dca8dcc0ff236f11ac24f51b58efa1fac3ff51b38626066a8d8c423085611a28d7c1f100c546b63f987f510e946ae43087cca35302f416e47db90f21f6a8d3c1af110546960d581b711dd22964f581b71149253e1dc83bb129d468e10882a105fe08ea8d0c3d90541467e0388391229d46760a28d74a33708542de5199879a463a8cbc5890d2146568c182dca31f0844150517787b6192a8b4d17722d11f461eb918e8edf1dbc3e842dd85920b728bbc0b700e201b48bb807100da052409a814d1c6d464e43c885a909b461411347b5909a1ed28c8c07100de151c0ce518f80e20b443768356a31b1fc48c5c86110bd46260378640a30f06b447142f5859e0bd2320c6410549214603882d110a146163da884d10c5460e3e5885ca30303cc1ee819a834303cc1e7819a833b067418781a0a2ef45dc0ab916b828238aa8b4c07100da45a48b5517f837645f63ba917b90d21e8a0d2c3dd034945e63b787f2a2d701c40369178a2d345a48b55179a2d23cea8bbc07100da392c7a3813d1f2d45d67ed8e9d026e40a2428c3cb069d0696038806f01fe0692416c84d10591dc63b888510ce145ce2b785bca2e31fbc3e5c86f0f951f4e3b887d305f51ece43087b2904f21e4413484b909a212a79bc1511e6d1a263448318a2df16c418c516d8d720bca8b5cf3702a2384a8b4c6c31c2a04ec71046c3828a04dc7a345a98d8618b42d441a58a9a0692885c2d12215459e16886c70dda1a42494c92903ae07544bb49299276076449451658d8215b42d35163859e0bba179c2cf05e545860368023002208040ff83a7050d455e036915722bf457483582751ccd457612d825d1d01456e13b9060a2b30f0412186df06870b2c1a1510b8dda442a8abc06d054f412472b826320710a96152830d054d290e52184bb147d45563fd878f90821e3a8a9c46b09194546274812a85db0b3c176514f85a21ba41aa514d8d9603dc235849ca2971b143559138a2930b441a751458d8a45128a3c6b30e4144ee362913a96b31b2410c85770b752d565aa8b130a6e2d622d0c6750d0e122a2cdc59b0cee168208bc47b08fe3aea088c117060604428a2c3390d5a1b528a1c6b70b2d450619b823e906720cc3fcc8590ff112461fd840c8913122433c8490a27f19d43438486a27b0cdc120c0f7022908f611e8301048144e619c86d494b744e452d8a63094a299a89dc33b0da944e652a8a610952295a52ac4af0976295289bc2c3226b1dd443487c2848f01ac123513390ce1eda898c779225f210440b47bd8432085c325476d8eda1ef2896c5e9086d1eae41087aaa257197c2f486208f7321a43dc5129852a023a88ad1150f71449e2778436a22300c4888807780ca01da892c6690c41448e2f28291048d023e033808ea243194c301511f8bc6180a88ec2fb0f9221e43e9511b8f6e219c3b951198ee61dfe433877ea22f219c3c9511590d21e02889c83710421dea888c1dd0eee1ea642c87a8a21f13f434f86fa81ab033406a802ca21b1b2410a8318a2170f5c1ab5109866a044a883c335022919163638645220b08742df5103842a16ea880c08102f143fe040828aa1fb0c6c16481db06de0b6a87dc0f7093907b618d835b07d507860f081ed0059) (ReplayFast.packedGroup 6 0xbc616782f08b7b1b242de51058d9244122dfc6c90b7d16e636485b8a1fb1a9487e51038d92440a2ddc6c90b75102e1fd840a8af70ffc2bd41d185a6074287dc6cb21f5126e365849a89471b2c251449d8d961272250c6cb0941240634189008ba317448a551bd80ca04f405391bd00f5485e2d68690a413115c21b44e789ce482290ac41b084e146a421c8211085484e026804f063148462f08638a41f1bdc2844877807a21da102c233063107f6102801503f948361fc832b066a0392905c191063148262728690a40f08dc18c520586761da23cdc76d0f351f6617d87f50fb1469e3b391a70ed11e564348794a4070ccc1fc517b8382204e8bd8812a2e317742ed856f0b7d3f1601f823504093e4e21091709c673e4c7238e3302763a1a7c9cf93026e05447e24f93a02a05147c9498b84de262a3bac8690ee908f60f7823ca40309bc12a90749317095c734484180e2262a40bc81710821fea8ffc4e30a3547f637b8604a26b44d416251fba34a147a8fbc3cf23ee068a8fcd1f9029e04e40a98e36a3f347e40ad81471c5547e672581431f2d0d4e1688352a3ef0c0c1fc51c98d2247241ff8436a3eb1e940dc51f387ce0b12415c86110551f1e3f587c6a3e311ac348485390a619c28f7c04102ba02b407651ed81e60f640cd51eb8ebe2a9a20ac41500f147a62b18506a2e31d9c8b8864c8f1721a43c551e7861e0fe28f2c7790f4a07028f1c66508d146e636591b8a3c3041c06151d78cc611a28eac54f093f1b2c07f849ea39f1dd443487a3239d1e3642c878c8f271e4c43387f6a3a7084415151cf8372131c8e3435185a20d428e5c79310ce1e823d3c7eb0f4d46de36591b6a39317c42f78690a38f0f9c0de51c38cca46fe398864ca34f1aa439051a58dd20d428c9c3ff0d21464604f8d92a3130cd41fc47b787061edc43387e2a30f44cc4175181882a10448e15171851a0f8416251118ac206f23f2c8410fc9284e136826b1d2d1df63f5877c93df0b5c08280e48f4b21043d249e78f860b124ecc86910252736415886110f9270e365849e9363138c39889ad8ace15524cbc1530a11264e03880ad22a1262e05684ef0255261636586c70ab125ce20f841b122b1b2c363854e92030c2434685ba91ff08c403148fb826e20dc05391bc8f3321043cc47118e0a1c4434848ef80a21242471c421083619842d7864691c3223c03b48dd8c0a1fcc40c489785aa0b4c016488fa2261812441c5af09210b1e08281b700c6088c16347c590421f1243cc0210026110c0434877846e0434031483780ca00bc0a480748fe7208441b4557866e04522a9c557084e154a1a7c0fb09390bbe168838d05e20bbc1a7804503ca02b401647cd8db21afc317872687e70b3c06b832f05e10fbe44b8359034a0684037897307e61f3447188ff23aa23ec1f787ed10f221dc3f9875911c223dc48086bf0db21c9c314862f11051fce0d088ef026610cc211806d0a3e262a3e6c3f312e623bc0998433084610ac037811b1386147c3e6855513611f36211842b0fa2223c4c943f392e623bc0d286cd0fe60fcc471811b13861f344c247f392e623bc0d288ff0236270c4cb87cd8fa21d921f9c89706b2068419283f30fe61fd443a87f110c21f343668973122a02dc47781a50d2a0b744d687d10eca270c46e890105ca0e3436c88d70df217d48ab49c3834201b40378edb131606342b3900a936326c40a28f09031a42924d8c06d00de380c0c68e7c935b2454477889706b204cc0d281a100da0ec41d782e5050a17d437f84f7131525ce47781a100da25cc4c549a1838a44424cec66d08d1262e7228145201125ce09984330846471c28f494f80e201bc0ce4915834201b472288ef034204f47a148ef834201c47c8480b9016106244bc1a100e23e440d0806d1c8a050c802489380de4662441c2a511b5217e150821d0c8d06960d2806f03423b6c0388f9110be06342b4900a90bf06942b4806f034a01c40ce875d11f6132c25f84b31106239c8a688ea834b06840378edb1fea01c47c889d9081a0674805818d2362199415290110532236a0d0c1a503421d5c0d081a5084610ac3aa8468881b10cc2158555234e153a0d0c1a10ad2217a0d0c1a100e201bc0ce840c90bf06844f581a523621d6c2628a12834b06842198071085601bc0d2885f033a476c449854f0d96225c4f587670eca19b436a86ad0972271a452d19310ed22863c0883190d220c244bc1a510be476c449807100de10cc0ce842b0a9e03fc0cd83d5076e14944528897114213144d648a190be10cc038806f033a069421588930a9e03fc8ed81b5036e23bc26288a091df044c26288cb01b212e44e148979342262c4f389ef0dc61af426584bf0e52225c4db88770226037c43c91bf12e52296449874f2361224e8ee885f834a10cc215806f10be15548e591b10cca19b4152899d11b5217e8f181a11126217c0d588ff0ea2132c47d4893834201c403685690ad6472c8e991d711fe4754453875102e605dc47d80b701b2035c1ac88e711ba0fac34c917105b9217e8e78882834b06948c881a10e7e15a4206d1cb11fd06968d881a100e201bc39e8749136227ac0d788a5230223fa0d0c06d00de47240d28893236206844d0840d0fa246240508061129e245419087d113160d843a183eb13ce1fc435e869510bd)) (q (ReplayFast.packedGroup 6 0x4d862f48622a6bf19a498ec43b08d10636033818d09ba4c74046535d89c6116c21b535b80624d6613a8076a6af000403a53558fba1ec29a9c3dd0e714d4623b92868f9f1ed43e752f3a5e648a29a7c4e90a354d36218851aa69701040b58086a69313bc9a3c15d24514d160a88074a68713a4097525f88b6497a9a0c419225e14122ebc6c50bad4bb692984d125d94cfe218861ca67b05fc04647ad8f5a20e299dc7130a314ce60e281dca66f11742a853359062180a999c02f00ed4cc60d382c4a65f0b0c048932d8efe1f0247fc10d11fd4cae147877f226644a40049304a65316cc18c53278efe0242992c32f02254c8e00d8062a64313bc0d1531f8bd2193298ec787101521060cb8840812f109c04b9228a6171ae4985531b86a21bbc21b5319900614e298bc10501d54c3e3eb930ea62b178c12b86030fe62002989c0390b0a1012988c4d723d14c3e40891e8a61b44bc8f4530b83ea458a984c5390926102a983c29501214c162f18257048d4c0e14793018bc6091a97fc12f253204aa97ec235040144a62259128a5f70c7c36747b38f66089a97cc31305451b9e28f851b0d661b9c34852f7814e4af297ac4e903464bce1ea812ea5e3209437c45a18b4217ca977c1890abe4ab2976d12f08314bae3c0883122414ba693392a125cf1e1c40d51e988f647a2972c2190aee0742971c58522414b860bd9228a5bf03fc25051218bc24482903c22f240d4b760198074a5b7111c3eb52d3805e4b4c41b52d9865e0bc23c8c79110354b5e20089a6a5ab018410052d38eee1e3495452d1853a0a7c18c52cf89064a1a966c4ab03754b2e23989c2a4cf157c9334b4785622d1a964c161258f02b409752c5886e04bc3778350a587138c28c52c183d200b295fc7e10ce14af60c084dd023d482e2f28246832b065490552bba50e10da95cc4d702fe047c8e581baa45f48bc3c052b78256028c8f0c47d23c14ad688a8090a56712e426081baa4130fec90452b182f60232957c1890ac24ab695081bb25571e943c152a988fe4782953c10b06314a9602b8318a543112495052a3814e030a950c18901194a7e046911900e94a7621f8719090a148294dc5e9224f01c4893529987aa214a94bc44304fa010c04352098bd2482294ad1b524654a4e3c78778a523099c03b528f866608ea946c449031a0242945c071015a03940f1802ca513039435d80e6a50f17b42f58690a50b039407392838d76458a940c623086e1bd4267850aa4ff1ae417a523d8e26188a913c5e5038a48f2414c4e70d2217b421b48039006207a2bdc5e908ae196c91340ef839a16b42bd40e981de004c074482189e21a422c3c8291042161a93ec3d310a549ee3868690a4f310fc93bc7130c39448e3bd87730eda1dfc89152758012023a88dc031038a01ec88d88548a9311c42a4849ca4e71dcc03d527187ae1bb439c51978b1e465a937c56f0b7520b6209824685f720b417d526da236091a935c46b093949a62f4865b0c41499e2688506a4cb1264081525389a2494a931c7ff24c31df403a435387a60d4a92cd25924b9238e39888e2a4bf1cc42a7525d814e050408f525b81f203f401652598f2648ca92bc1c5048d49562d78408a4a71574283512788b6449a928c0510059493e147924d0f02023a926c0672497178c4015247a48e091a924c8110a0d491e3df880aa48b16bc2ec5243809e018a2d5c1cd0b55490634389c2a47f1b3408284cca47b0a64123523b89a2202a91cc1cb005922063f08880a46f055c017807aa46b181420b8508a46712042025231908618da917c4d1100548b626b87d6a457135c0538122a45302b409552278b5e192a912c4dd10d9488e137921aa443115c20545ab8b1616ac2bd521f88b2014c04c521d8f021dd490dc03300ed48662f1828f049147ee2aa91c58dda0f5c1a851c3831a21848dec007011946962f082950c71466e2f187d6a2bb014c4035123811e00241234a55905226c641286fa91f70b448fd488381e60452437c06911f521b601791bc90d309b44c5486788b6470a430c06923892166128915c8d8704f4361485789922952122c06b0489092e035824a8b4f1b042d345a58d821692126c06b04990926035824890ab01ac891434785960d1a367c6bd0d9d1ca635f87288e4b1afc39247278d7e1c9a08ec0690239048e0348122824301a4090411f80d2047a048c06701210b6e16482da85bf0b2416f408b80ce022a046c067011907b61dc81ec80eb019403a407980ca01e203dc06500f5214e16891a4900f115c44147f588b626c23f0c7f50fc11fae43088068fab21843ea47e98fd61fa23dfc7eb0f7d1eb63f587ac8f3b1fac3ce47918fd61e423c3c7eb0f0d200e4348802907721bc429482590de21b2410c86f10491f7643787dc8fcf20843f3480d90b220323ebc8670fad2076433883a9013219c40e467190ae19c2403c8550ce110664038418900b201420c480390061062400c80908311f5e400841885f71f5c17d47d58faa0bea3e6c3c70f9945ce364919a869f11cc1a751518d9245ca8a5c07122a144e63629138825b01c4096412980e204a2097c071025d04c60388130881f0fec207440987f6102204cc06f01310d5e168835686ab0b441aa47398d8e1ce2095c071025511de1fe8476810f01b404346d58d8a1b5205ac2d50169) (ReplayFast.packedGroup 6 0x213e8bc884ea3b7476c441544980da008c00882031c82008c008893b04065122a28c0d70225513e06b8170a857263c1ac897700e201b44fe83af0d421b7ca1547b38f661fc2a26c0f3033538b66ff817f1c59512ea25827504b64002a25c06d1c86097472851ed80e201bc8f654499fe2098c7f45447a3a24daaa22c62f0dc64dd2a12c0712849510e36f91dea8831b64394543f87a60d5aa1ec06d22ae0a1449d543b87a619328b0c06d050a0a1c0118011040245841d283ef118550e6036802300220a1c10153df80e20e548a7535982764fa2122d133222e09241228417001a048a95ac44b256a489a8dac03326b246d498951bb89ae4f7c8dd8078a86f1b8c39442f3865a1ae40f882f2a86b0e6414354338dc614c439454318d5e50b2046c08d023d50be19882f0a85b0cc436a542b82e613dc37d542986621abc8b154278fca1de2046c411011927ae1c38850919f233c4f58503136d50961e99148a84704dc0bf88a6a8431c7c311541f84c601ea467c8cf09fe14044e348cf917213f446748058ff22012a0ec3fb07fa4e9a925c44d2495506e356913aa7df4fbc29c54198f0e208a9f5c4d7067e4fac3cd9372a65b024499682c4a82f054403c541585860c84162541382de5012a08c165010d503e0e28854a52300c4948471d8e3a1a42a06c7232817138c22789aca8134cb4161540580865012a03c7a70381501613c8086a6e717949b95403866e08e2a00c31304710bb619782eca7ff041c0dd48ff807e23fa9f9c5e5038a096c31b93f3048d4ff603485e524594fee08281c0a7f310bc01641838092060c04653f7a512121c073401d803a2d6424853f58c6e4fce3df8844a7e3113447753ef90461e1c04653eda26e01e29f5c33f028e048a9f4c17f037a1e8c3d087950efe02440458411000e047a9f3c153238d4f960af8840a7c708ac0e581faa7c302ac08580eaa7bf051408f53dda26201e29edc28f011d4f662ca858d0d21223e37b85e1111d4f5e1059164a7ab095403b52698b22110c13e9268a7a707fc0fe81cd05ce1a423ccc0690bc6098419f841910021e643b68123001a4e029e8c4d70276047a9e7c1530abe1344907530989a220243bf855f254206240239308a79b10fc21886090a414f2e1378076a77335cc04e8ec3088a4ee421c84491f0e1594234866d1f1518063fe87f30c014ee69dc8f8708923b0c04e8d72a79303fc24e53c18b22187a9dccf8327823e349e48e2908f600cc7b78f4d04de158c9dc53c9813e35ca9e3c151278b1424930d26110354f0e3458677091d4f0622293baa77f13bc24a93bd816611da9dcc41102a24ee29ddc43b0ad219ac23453b9a72a01ea245c6b309154cee271856726754ede9ca8078a54b0154952534f82ca4d3a5f6c061066e043a5f3cbe7097e12e45f64a9985b2099454c4be797c613145f353b582aa052480d53b38286470a5d2cba509862e5216fc7cf05bd4ec61a8812e94470b6451153af8026452a9d6c13725b94eae02984590815495622b9254a74f03dc4e15089861e0bfc08a4b8588fe289a5c0c27100f50dee38f871d0b2d037677985851e61034606e80d100590dd60e5842d086600fc027802c86d30dd41bd836917890dc61b8836515320d6c54e436586e20d7c1b28b8096ff2dfc844827720e52dfe131825f21990dc654d8b7f06e22e129cfc25f04d6413c8355315a74e4e7a5c9c47f1ee52e2e5c18b8b1726398c12c8e729727097c138903e97172e0c139826104ee39525c1d31517262e0c1ad8b8aa62b4c545c2836717014c561b0837316fd456e0359314a09f098c8ad40f581be413a078c0f501e200b29d4c7170a394e9e1379048a387445c3bf844923854e9632e9360a09f1aec1795049a09e425c1389048a09f09ac133904ea73f4e7c74682651cc54e8e73085851d514e8638786b70a39299e36c936b0df6298e412887a94c3299c9d08a61098a298a9d0c4cb098e304a533c4ad096612d4533539f84de09a41368e58a5f71a6c97d4849a31621229cec7db10d54e6e36486c70c8d4e5e0a18078a3c701542484a5b808a039242bca5b10ae478c25884ab17f5478e5fa84bd1825215e2618857096e2fc2675d21300c533a622891e28c4f11f49cb44f98872415c23d843d1cc210e482b8fef02a2189c3bc912f0eee1fe43bd8843006610ec82e841b19d633a420292670afe160c82d939b0822105c26a84d30fd621f42b1850d20aa36ac2fc8051092215a42d184f920be18cc31b83c70e511c9613786530c0913e631484d520b617e427c87250e62199460e539b887a398421c90571fde0544313930da61a1de2313c43d1cc200cc21d862720b94e668de811ea72f055c9bf9395a262141a925c0510815148e035924a8a3b147420f85228c4f189c03b5393826e09bc03c5391851e40f29c7c03326894e363be8844911f223c03d525d89ae49729c5c47d24a54e2640b850a8fd31fa440d53878532417a9c2c10d05c203929c1c77b0f0a01dc000808ca703178c125537f805e055c03a537d828a4b72313c2632079187e30f84210c4d4dee277812ca6f300b444b821706314dde04a81a2a6eb0f1c3935373852209229b8c051100d4dbe37191dea6db1a7c28186faa6d71b6439351a98d3e0c8c1b991a8a6d30efc1f65367877a0fb29b2c6730d0212329b1c6b507e5))) (q (q (ReplayFast.packedGroup 6 0x175e36485d6a85b1ac42ce542581e6044aa10c57d0dea187a9f5c2e503f9125e07d8496911f09dc447418d8892063292cc03724b14a2e022928aa57304ec95c522d80d248b295ac299256946ee12993ea86d305148dd436586d20d92954c0372551446e12a911aa34b194c8d2498f863e263a4d6c4e31359233e09988cea72f09dc9cb539f86b24e7a827c26f209d4e1601e9384a6ef0f649bb526580aa499290cc257243148ce01b92328b5308342d451f98af247e29f0c03d27c14f8e01f93e2a8270f14a1b53bb889e4eea9b7c3c526dd48ae0a0922aa69711049a553f78882504a07ac32f01e94fbe07b91b68b5717bc2d5434f8d960d3a9efc4290c454da62f2824aa69f19a430f530d887e508297bc44d25454b8609992e0a5c703cc0d152d58dea1482956c3cd05514a8e2b5935ea52b194c31b527d89a214e291cc23503a147e637785f2a3db05448eed30d271d125e07b849727ed476e35c8596a2ef45dc32351038ade440a8ebc2cd059200bc0ab80c8a207171488151ad80664a549bf51a38cd6188a4c9c1611325467e13492e2a33313a40b38520a327001c3d1878b018523ee21c856511f5463e23f9312a307115421b516988f6494a8b0c0cf0059455e26885088ee31dc443586faa29f10dc89ec3fd23253e7e22891d69deb04d497b4e338ee221aa716c15d1081298e09a92a294031124984451188d2144431149fd88824d3a4fcc1890892157c26893ee93eb0104043482d851e20b49ed49eb8aca11a24f0c46b0935274626892da9377062495649a5872a49f2327c3c50dc60d0c44087268c93193c2148648931f51548c192fa92ef110c043495d815a04a249dc3fb00ae48e2494c0f70225246636c91ad26d1230e36f86fa91371a7436f85f90df1224e35282dc8a2f1a7428b4851a3f238ca3e8c6bb01be4b6239dc3270d9d145e2ff86df06d61be2215c3c528650fbe21a842b00de217c15243a18df221c48c586ce871f298c37c435fa8b20d7c4c7838f0fa228049ef89fd0db201b4143828506b20e241c9838d03a626944618977077e0fbc18d86a105b61f243e5876f23a21fbc43a936b07da1be48b0865313e90e3e1af898f28b201c4036893b071e21448a79425134a27f44ae8377055a39dc8279096871f0d7c4c794591276008c008838f040650f41d08919056e0aac4d2873b12b90e86011801112760e3c101943d00da01bc1d089a50716466446191570142257403082af113627d40d9875f13c10e8603782bb055a27d44ae82a50cc2468a1c7c06f233e27ac1c789a511860fbc15b82ad1232257410883d305410d7ea2c806d00de0d7c4d283a1112624ec05081a50e76257415582af123227d428b918f08ce2782449c06d28690e861af89a528b210cc211806d00460044010806f11260a1c14283a1073e080405088c300c203948b488f38ad6147a449c35f134a51640368023002201bc49d8203287a028439d895d055e0aac4fa891908ce01848f6473b80de224c15289190cca0ae44fa435fa8b20d7c39d91db1252226c8ab81ab23ba23ca494c02300220d7c39d820312ee24eca2c89f922ae23cc0d388c31dea38b4494891900c244f408889d101b2129c4dd4e2d80e201b40378e2c9deb01c403792d51f3e098c7d2817f1de93e7e038806f1dd605fc7cf52d580e201bc13a825b1e0205fc7d951dba3b627828f6d2d513c1476e39d897706be24eca2c9157035e06dc47989f91135455e49d944b289127e618d91ed23b6257403082ad123207b410487b28e770d7c49d94590e7627e448c82b722ad4b56263889a93f31cec1af83e1067a463c4f092d51136132c26084b513f226ec4e886af0ea250a42359153076205b424352d5865a018407a89bb227a129c4e8518f865a12e426389bb01ea226a39dc35f0022008c0ff873b0a2f0cb411a80611136132c28b89f88e7701b403780a086bf0ee4a2c806d06be27d4143828506b21cec3f8916107da0c6c190945ca2c301b4011801100de119c05089e1036a06dc461889b074a4b5239dc06d28b20a140e9828706b246ac8c5873b13f20c94a2a8977074e4d8c4fe473b80da516414281d3050e0d643a789fd0e7624640f594628e7701b4a2c8285050e008c008806f0446458410082b105ce2574a16866105490d7ea2c806d06be0a1a28bc6af0da90d7ea2c851706be463c3f891ab067a1cea9b1c6950d9d1cee036946505090d7e1ac836106b60d7c4fe897711861cfc39d936313c2515c4fc518f8ca20cf40368023002201bc143828528b651841d28977040207b415a895d07b6463aa32c1d328ca0e9c39d897713f20c6ca2a546583a627f4a3083a528c725dc18d86a105b551861f088c307de0ebc15e81eb1231516e211842b288b1cfc23445178ca20ee4211842b1402511443d87cb0fba209428b88c306be4dbc08d88f3129e50ae2b484688a2f0f8419e945900da145c4f0945b13fa0d8414383a5285625dc05b831b28bf1a8416e545b87521454a2d451787c25164036855b0ece0ea4144945b2872145c9b189bb097a226aa22c6e3077201bca22872712ba18a4152545d923207ac4bb545980e210d4211866b0c3a1c548a7898f0e2651644d2945b80e201b40bb88c306be38caa2cc435084619ac30e87572361515e264889aa35b46b437c54558d360b6aa29c6b522c5) (ReplayFast.packedGroup 6 0x52143ce8822aaab48b440853f58bca4fd4905555381ee12820efc2d903bd542e130950a8f371e6c08e4c7fa25e4e2a63ecc7f18fa0c62a16c3ff083a10bc311942d0c4155463fc8404aa9f11ec710554d826e3f72aa5c0f3250954f638387190c22453a826d53d207a097c826554988e21272aa3c71f29ed1c762a1849c8e171c5ca7b46898e161c7233ec67d0d11551633b85f2aa6754cc770814f1e2546768ce8151026e3602a76c6b7090e1a2c2ce4121823a0484006841704953e6ea768fcb029e3e6aaa1d321025d4f461d280eaa76b11fc23d8f809e974ed47a5814f1ee546f60bf91bd27a15506aa0814f02b640aaaa0d01b02a24312a9fc38b026154f612d827120e554ee189830102253cbe79793711e3954e6059848caa6f4de410d8318aa6b0cfc209c4110826048e091800d049554ce0a8815b1db954c619e944aaa5f10c429054ff8bca53fa8ffc56523fd54b60bf93d0aa570e4407655298e021a42312c71f087e1892340c681090d46768ce8d949e8b1c7c7a255278676044aa92c3d10c99548e1ea81a2aa430f540954eb78292053c75b54e785aa539aa8fc14900f554760af9228aa371b2436285daaa3305ec0af9517899e48a2a7fc03329fd545616782d303f53bbe9b88eeeaa27112c0485511889a2672a87c9931e6e4a64a4754df859e537a4f5c44f13d554368e88728aa170cfc9c0800d0239542627a8436aa0f0c342df4c6988921f5a20cc419225e142a632cc6918ca0c62a82c6c70c910eae16782d10755540e23d8f76aa0300cc47047ff8d8a1b1c3b444fb80ca1ff43fb87ff0fe61f5c3be860709f601eaa7fc44b0532448e8918076a9fb516c09854fb80ee1dec3b9876d0efe49d4980488f82b6223a2b7c56f0d6217722b7c5dd0bb615bc2cf5273867e050c1229272a9f30a340bd808aa62f10e42b58ce88d834af40c093168d7f1afc3608632a9ef13a40b3851ea9eb35cc2408deaa8ff0b94a3f54f387ea1cd43b4499d887215ac4ce548f82c2523a961c4390aca4b0a966d3712095129625292cca9e304dc0dd51578abe455aa77c161108153b60a1813720354ea60b693a8a9d7065490f54e990721df494841cd87fe073401654e7859e03aaa72c4e902614af609b92bc914b229439354e388d6128a89bd13727951dc626f8770a9c3168c31b54df86560c6281fc26704aa40fa92cc4d724b1519e2239466a9bb02bc24354db867e4dcaa6cc4d70902050428354d793861562a6ac2910bca0714923519b80d6466aa69c6f7028e1422a68d4c51a6127462f089d0a98f1bdca4a53cf88d643ec07251cb8272531c8e5949ea58f194c963517b8abe4f3c0a9917aa99f1adc24354cd88fe298aa46c10729191fa63f48384a9971bbc1aa54c98272531e19f946484830d3c07680e7065e0902a62c5e304ae181296dc06b25b5530e1f392c6a9030a44a4054c184460802a5fc489173552f619e8382a9771784302523584da1bdc0a99234a58f0a4412982c48b4b057496345878ada161c2d253178376028c98b479989ba1e62a5cd3390ff9200e2c2933880d301a440142e3821a0b8a401c4dd10065212a5bd12f262152d61d28200a5f30c3c97c54b3a2664c12a58c5851fdd52be1b9898ea95b02c40165185a30a1b3aa55c2cf05a60802a54c00327a1529e16782d30cf61a342cb8200846300f408580ab01cd08ae118822b063152960af812e969b0adc1568b4ca94703cc18c42e385c6296a8f9c26d23e5528608580ab0205527e0c08458a93b05b428d549b8fd6181443886faa4af178c12e9256a93306544c9549789ae051c3cc532990ee4ca424842a387a60a8aa40c253290151d62f29474a91700fc118948a88b304e48e3440f88b2103a99cc2690fe6178c3d5911ea3fb09b48fe511f84ae447a3d5c76d0f564ce41599256a927135ca4947ad8bc64ce43d68606a92b0704409850c8c730a4431c54938276141aa08c441282108be11785b10bb54926268855f029a08b62409248840b08b4102549182ca523e274852083bb00e42c2919f0f5a0772a46c14b0381522e17181faa30f0a4412b9186a913094c09c833f26e61e6ca3254878fe6181aa42c18109ba14e246ed3cf0dee2372a41c8310f8552061f38139067e0b1412287c0a8fb0534a3e547f815a057c52d547d8902499a096c16509d204b298cc4d10abe4c62a33c06928cd461e9059187233d512e277944aa8f70b9408954798b0a09a430154778dce10da533c48114cd51d61488636a8e70f3c1fc547182ba2572964c1530abe4f3c40991c69f2f053c0de4f3789d24b22361c6c31e6e05240ab8f969e6f1b0c79b8f3aa58307e496053cd859e0b4c101501582f2512c0bb4f47883e10c4311440f8d921b2c029840e9e8b10fc30f93cd0c4905560aa815b02ae3d120aad01502aa3d1aa37d01d02b640b2a36c46b090d51ae26b84d11b0532de23d847f196d3d2681481571e91482e0e2920a905310fc414546982a2499a9efc41b27bd519e26e87d6a5b713442f292daa8cb13740c08120a8c70b54168812e81f303e40798a5aa84f01eca138380a8c31adc246545d815a057c02282e501d9516e2798820a8b3107c2188624a8af11ec2865455802e00ac0fd544b815a04c2a24c41b08521892a1ec6b922c550de0298459092150d636580ff063150ce33a86850b39)) (q (ReplayFast.packedGroup 6 0x3a34aa090c520363dcc0bc92b6a0eb01c402880ad289600b419e81c326d241d2849d30913f21dcc9ab5017851e448a3d5c2510f553f1e2b4838e9e2b01449944e89a09e41d412a90969ba70004002882c8e5345dc150438f871e48c4744438f9ba6405c1c78fc724c64302392c5e10e490e3e864901725de00cc7e390c102a24e3c3bd87730eee1de485d88430efe1fe4897840523d21a74208841709aa4fc42d193712196424c04e8f15052a4c1c31b863b030e194c1c78728a5df3f1c23d90c0a5d310a430e526388f60544aba938e9f8f405c7e39231813e374a7e3d0c91d12498c78a92311f8e05fc09b92dd0ee642ec3bf8dd326e2432c849929988964c1a931c09d1ba547d68fa8782a46342ec9318165087201c41fd84e9089a10dc74481330bbe113421c8dd327e2168c2b58469013a194431e92dd1e2a424c865877b08960a54918526389d24a64931812ea533113402a801b016612742055263889a015494c843924c54a6602a93ab0816006ca91914aa4c713a4935834f0a424a648a5405580aa02c420580ff2295449e20491e324d5417e2a1926aa07f29642658c04982709bc81f4bfb88fe540a5fac26f20c507fea5a81fe97e312e425384bf18251f3e18e87ce86e30dc425684c517e90dc65f884b317f508ae34083710455417623f954e8d1f0c2c347849ca0b700ccaa8807aa0af00cc9318404a0ab502404750478ac24ffa7f7c14d25dd3bce77a8135014e39863cb878d255101d603a95cc98ff4dfc0ab8c7e80eb00cc03a905b2b6e3bcc7f78189208e3984add878127220242826c4e902c2146a321c643043a55e281ed46902a24ba440d80011f471df49a24f5189e65292730c77527aa40f26d5d3b1233101d682395cd1b5601d482e95bb013a3bccae7903d1c5b09bc14794fa89f3197c98e407580ea56dc77940759c5a417c32f844f09f23e8c03a8773222e1dfcadd8fef237a54f482b4e2d89f23e8c03a87730efe36acadd809d1de63fbc823817f260d26b60a6800723c113e627c8e2d20ad13e6ae58e61089e56dc779903d20aa13bc27c9387135a41348e2813100524a6ca7f905e9c5b38b47a895cb1cc200bcadb8ef3207a415427784f909ee551c82f85e90cbe449c014942d025604c41c98178aa8f56ec2f2829922460954823538789f21594aa3537ba02a4dea82ac4ef00e201d43b9877f02f6065c82a8ef29c5b13bc03880750ee61dfc71693e52a3a3bcc81e817b20a938b6277807100ea1dcc3bf903d1c5a3bcc82a817b268e4e1c7305055ab7613e4048829920aa482482f5387a09a38b4779903d00ea1dec3b6944b067a574c2ef85e9270e0922716d03d00ea1dec3b68e2d2ac2398419e904d2ba6177c2f4824920be0a4482355d389f241548c1c4ef00e20fec8c155d1a22a093203ac0752b9f00ccae6407580ea5736ae58e60aa5701b49a5816b2a55572e04f8daaab931dfc894407580ee01d409995c920ae4d147f755c989f2138c2b2851f0e3e4132a4ec5652939571e091880aab8b178432991fcab871ab436a55c1832e1552adfc27f2b7b1c549d255bb89f256dc779844b20be112482d95b98ad233a2adbc09d1b5554f62b2931caa5754f428f54d582c6501299dc43f26751f8e19f82450fc60e022bbc2190aee16f29d8c16d015a54ac79b4acb84a253520d5c1ab26cd2b1e19a89288f9f0b6c3e78224958b122405682e300e21a041b8913f007e484c56280df02160c6411581cb040200b435b913c958b1224056913f251251fc243846d27611a06339868086e31a3c33d848686cb0dc41b28acb158a0d745634acb86de0d8c56555b5808a0b9410151b984c653fa3fac4e324be46e43fa4f49ab6a3d2472755b5ab6a3a740a48f7eab6b05340a88e24ab671b8c1a155ad828a01d23cec255282d048e3ce87bf024501f618482fd2b5a01f42c8823eab6319ec34782cf05aa121c07655af800a21528dfc45b237d01f616982cf04fa4a5c03e8202ab5b0b4c167804304fa07eaad5c25529fd56a6684825519f1569e16982cf0b224bf2ad2c4010191568e1478cfaab435684672825b19e15686133825519c5567e12b8c7c99e7325412a8cfa993f33cc1488295193d33ce655828f19fd3216642825504d633ca642c309060e0bf41858c7d04a63212acec7150c393f1613d85911f89566e30d859eab330204538559782c64c82285c4170a155656036959483bf071401a81deab2b00ec9285321860e0c2c16882d502524c84a31559384be53faa5bd4b70ef1494616982d507f64942ac8c3fb05a60b5401e9250ab1f0a64678558582ce5612ac6c6a111851fb635086df0fe21fb48d587db05ba477c05b958b823205caac4c11501c9561e13f8976ab0b13a4a31558381ce0cbc0765581826e3f3aabfc773271d54d63d081baa7fb445c130953527f95296056834d2949556e0a9955aaafb1c443b587670da61cd418c557b8dea2382abcc5750b7555de35c8690aaeb1de489785630a1955ce898850ca93352646955571867a4052ab7c4270a4155b61318076aad700ac8fc8436aad3065c04c5551aaa21ddaab3c76d26014cde2778197266d559621f9546aac71c4c30f522583024892ab0c1972895557e05694a4aabb0564aadc6f70a19556635a82f4aaaf19e424e551f805e547a63fcc7f0ef12e060188b809047) (q (ReplayFast.packedGroup 6 0x1f445fe875702660bb4978842f065e42649c8875f028601b49d8930b1f36458c3ae875f00b6453c7e442ed865e1f4484c939117fa1d7c3ab81430eba4ec480e82ed261650b45c9908900c2177481981391fc550b6221861ca03b0cbc3e8909927222ff43af875702864074176c13305da010ca0442ed85da036ca04501d97fa15ac7178f9b865e4c2c5fe875f0eba07ac7e44e2f8bea0a0a0a1c13310a24bc460b864d028649e4985843f0c45305e20d956e97fb04cc9d883cf2722426457487d1264a2574a0788510a3a1a6c90a87130eaa19340a1c28717fa305c7cd8e2f0272050c7214e2f9c5e053c7c74f9b84c24074a168f9b1c62053c7c8542d9c7e053c7ce501d84c204e40a18e451f36394a60bcd011316305c7cd8fcd203a04dc7474f9b8ca60a445bc4c179cd23ea409b8ff697fb3e6c5c94bf797ee13fc2808bfc97ef2fdc2818c1685d7016c0e6c2eb019e036c1678213039a10b4217941d08ed503e197809f0229502621e80869f9317747e4540180123c629ffcb5b0a062da29e9c41b083e15529d8c32f07f14e4619783cd07f1458e19782ed22c6084c33b81d0821f0cbc109802d05da00fc087527384be49ca0cfc3cf033d4dd61e6821b29bd02d619780cf016922fe45f88caa6a30dac550508f95d6426245fc8b9097622fa7cdcf9b211d4bc6210952ea5432c1425f8ae2a4732a7c566836b15cd40662c885dc9f9348e480c8fc90276430a91cd2391f32051c814523982a604e47ed51938c463d1c9a85161879e04a223bc4770de61a4284cc6c707a2537a84ac3cd0d920874a6f41298252066a848c0d702f105c60bc94e502e1423e71e81391ca102d61788679016904a6aa1812895d7086457550618a0614044dc4aeb843e084a574c32f07960fe253fca7f15d62ba429b8af495d714c42978aea94ff29dc53a852d14fd40165508aab09fa2a7a7dbd2c12879084e06d9160841f084c1074fa38dbe0f149b5864f10f6095c9784bed866e2fb403094009e0b1b8c3ed91d121760a449ba4e7782fe470ca9a4dc19f46206a680cdc11a02027c73b4d019a0242446e08033211e0144226900508164e3c24987770ff2203423d8563212a10142be8f05020a018426686cd1ec719b42ee4f059a0242446e09005271e1de48978151211e47a426b8fb727e242542d985ad08f606840398f051ec612240bc8107144d3c1602883fb007a02b40319239005934066808e77013e3702680cd011b81340e0c492af2326411a680c09d211e40147828d01071e11349c88b9325421dcc9d688371f6e4b147b14d01834210e46818d0109c61594227908f27e24c6c028840b13d6168c31e85df0aea125432890990dce112c09992dd0ef6210c31b829920c14e7eabd92c2a543445c3bf81a10876062422492a10122001c84792bd1f6e13a49049061053242629c8c38f27224244a889094a73b13a498d5391806601948029345212a1dcc9b889d121314e1e0c492988dfb07ac37e420f841e00b29a6c57300594b7e34b86cea50f4b7c1a7849b08e204c257dcae1097e2bea7a2c16d1e89416e2c2905aa34710ec8d1512d80de117c896469b88424d32310c69b25f64bc442e45898b124a1c386858f0c3d162631086230b1e1624a9453778ae607429b4c54325bd1a16345868509e94d8ea589032968719d4342859e96532cfc594862f16854d5e01581d10d161a142bc9508a68f1a2c33b8486a6370fec98d5329831205fc7ef484990921b3a98dc44d086d45ce2e59172880f18ac32c4101869e00b4203810109414c2631786598e4e1964983c84b10fd4bce0ec807493eb05a44fa514f861a0bfc11c41238246206a383c4ef268e16940cc94d52635182638386090e32453a977c4ef289654748fd52cb8c9a191c10e85bca12711240a89092a58b264c79b816100aa548a95bc13723861dcc9d65247830204dc8bf93aca48b06248235231889e11a28cac6b322a5416e13a905aa2bf11bc236812e93eb110c13f89f49093212432c4bc58dbe1be49ce91de92c30764a5746ff8d0a1a1c25183130b7d1bf619694528cdf1bf433786fe92830f3c0d1492786fa0dac5e2491d88a611a2484c69b232a4bea153d15f054d2416482892712120abc48e492785720aac4b04905928224141598926978f0d741bb836f178d46f61808313022946960288062a1a3161403a4f7182a205247b84e89a73e3a22866c3672b1906ae19181aaa197198c92250c988964692862c251281d42f605692f2a1770f14ad95097807e569a83ac4432b7d417e02694a0a0931ab4a36501b864e4d8a7e5c0f326ed3dce07f905e81f703ec96548fb89c623ea7a5c0712589144621d85109e3301ac9234e8da9564f4a373c4310dcd375e2b193b69727375c5c9809d1e312e4e6eb90bd219a027c746803327e216bc86883fb2036425c22582951726107c21c90c508f64e3c81e877b0ee61ddc1c7876d0efe445c3c68091237a05ec7e590bb007a3a2483a4b93a192425c85e8dd727e243342d790d1052a027c7468033089a0144205846917263a249f885af21a2112c04f8e8d07f6406c03b877b0ee61ddc3b6877f0f1a02440bd818902fe0e3c7e585650a7e41d485d4b939bae027c746901b007a00fc02f8f7317263d2c1459049020e287c51f851302f1432633690cca18302b49798ac4a177) (ReplayFast.packedGroup 6 0xcbc16781d704120fd43ae88ad1cfe3aa403a8269114a2e5c2818aa283af0d7c4108015264a0b94197858708564e8c0eb84ff07320e6c1ce82a707dd075e1af8015264a0b9441093a3065e161c215839907360e7473181d709ff119c57941d787de075c27f442b920a005499282e5019e2084215835f07320e6c1c38a7f013a45844ae809f10fd29fe410842b14fe026c69c4a7f920a005499282e5019e2084215835f07320e6c1c3916112ba503c43fce5d1c96382471b817f10fe2c6a482d32501b60054172882108560d7c1cc839b28123a7c2c28e5c914b2e7c2008ba89137226c8b58e149137053409d8e12854f0a9c134889a90430cbc0898905114a10ac1af801507320e6c197858710423d8c5bf903302a243b2410c01505ca2414452842b06be0e641cd839d131629fc7b1801505d2033c06d807307360e1c19782cf1a420d14038895d1042379c1e785ca94ff0fbc0a8803300ee1ddc3fc84670bba01d49b193130a062ea24c5caa9097e2a7a482c35f002a4c9417280730ba50bae01782ea915b1d7c35148a5a20e0054197943102260fd43ad874700c2016c3e985d890ff3a7c12e8e6c84132fdc10443efa00a21fc1f78ba690ff140c2808b9489ff13fc43f850109fa2a1a27fcb6316d213fc5494821aabe3d44410489b84ae395243fd3ff15110fbe27f8b9e834b06941f789048fa7005417480cf01b60e641c3839d059e1b2484a94df043210cc35e86f3227a2bac48281a48d7b10d49fc4433886610b401646a38bba44342ea4477802a0ba406780db070e0e7419782cf0b963c54aa98476885715ac21545d398260a9a2e5c3ff059e537c90981cf005916ee21184330a4110ae00a839b073a0f0c28e440d85ca07441094345a2ea0d1471d81511f310f0e19780df02250d161a2917486bf00541ce83990cd6187a1a2c13b028a393a178ce7b1cba094473642eb82ae4dfc94980ca84132bf457084fd15d90736211841d041d0056197801503170c341fc418587860d1205ac8c506be00b200ac1850ea606143ab80b5281e513c00a93b1076e4e4484c8ae903161d5419781150fa2018426281cc83c74f4c91841cd959e229457a418b802a02d4a07944f15e200549d883cf016a503ca279099161a2ba456a86e327222afc0c283b703161d549848b0483172b545868abf14f610ac43d87dd03160734554826d04a609ac1578e711ce6199c58241cd961a1b8c37e875517f9062e68090bb0eaa090c5828aa905661bf4548418583162ba484c93b1002a02d4a0781e3030a441c99281cd051619ac3b041cd8fa20c440f2944f117e0734028876103ca513c1e7820905d6154c86d8667050d0bae18887d12aa6103417542098a4a554c53f418b830a0cbc0f193b10622426457487d10d5e50a417881e50eb6045402d91b10399061619781e3261602d4a07944f002a4ec41e783b72722426457487d10ebe1d741068185156629c45618abf15722af435185d315061cec42d91d128824dac29285370c5218ac55a8abb21f61a2c2ee85ba830b0cbc3e8930b15f61f441db820d0d3a172c5828ad314f22c240c285d3151d061636f82cb0d7a0824193873b10b61f6c8e887d328824dac0c2818b1f220a441a345cb8fa2083434e85cb161a174c54a8209064e1cec159884c8ba707ac030914e8b9717e431787cd10fe0bb64258654841b2b9c25f8b0a83c702d4a07944f002a4e4484c8ae9151615f41068aaf03c60bb43af861f0b962b5c5558b07048617ec83545cb8b9617fc7448e808b972ab4553862f0f9a17e4983865685db1f4491c8aaf0afa147417685cb09fa39ec7dd85d315360cfc83245d384be41922e5cad71556090c7339069269e3a220f1cae92722005405a940f289e4264545820d155e1f4491c81e304a609ac15782ab0b961d7c28e82ed1cda13f454980610cda45022e5cb0706d62b4a0f1ca8b0fa22ba400a80b5281e513c84c9391041a48e4557832f03c63f2425d8aa10ebe2a9c1598a810b0f018408a420d8afa1f44680820d15562a7c5568a9b152e1b7c782886b221e226c560420d9a02161c106861e8b0f34044c58b92841b199c8f541e3a852074c19786af05e21f444568aab153e2ab44578a970d3e2bdc54081e30426017411f85cb0ba62a94553862b041a17e42c34af785661d6c5534a8b816a503ca27801527224264574901d1a022bdca148a8b03e21d6c9a88a9715022b461598aa695172b4455c8aa304860abc155907315f2174c5454af79a021f44197916315a22ae457f8aa304860abc155864f15f22a2c3188061047e172457b5163a87a07c48b1935193162e4c2c891eb9d160954839516395562a7c5568a9b152e2aa4540869f1e0a216c39d501d95d21f4400a80b5281e513c91c901d0eba12e4176501d8fa22ba400a80b5281e513c91c84bf1f932b54585836b15512b068f58aa0955f2abc560836b152d3e6e34c869f161522963718af5156e2b7c5788aef15121a6431788a50e752ff65868abf160a2a44159930896ff2a8c2008a9e95e71d742ee42ed959e4d44579414396fe3aa473f826d1d15043e5c98e8104a639ca05ac32f28a22ba49d883cf065e02d200ad3b1079e2ba41978133002a02d64ae8112802b2ff43ab875f02664e4484c87d1065e02d40a1806d05da10bc2108f9b010e003c00a810e9f37))))) (q (q (q (ReplayFast.packedGroup 6 0x112c2f08637107a1dd44189223233e31e201dc665120219a42e085a305e219446378c6b052a112c2f086370b3220f461588310076467c621457386120c1c17e830b0ae619b46324599a372311a2b9d3f108ee345c9f886651a3a19a49f88ce719ea461c68d447785e200fc0d295150c2a19b4a5340db8cca194406d94ff1a4910ce64f8d0f2b1e3282178c6650cda0bf4184823f05e24fc468b440d808609e49e6439d852a112c82a432f99423204a7f8cf085e3172448041d7a33e32720d2c03f295503d688f88a127b5036e88f882f10721dfc899877d1ba64f2a067d48305850176184830705fa0c2c632403b808652aa00ad107002a0cbca3d803b002a017445281d70d720e641cd839d065e45b407a93a901b6069402d80ce834b22fc46782f1126224dc25d894481b70ffc217859d0b3e199c0cf40cf83ae0cbc8b680cf01b600b42b986b90b0e16740d286670b3d069602e88a5002a0e743b0908f0bb500ee0eb86b9002a0e641cd832f00da00ec043805b083a10348b681a510fd1036197947b00290f1601991c108090f0e1fe841d0a3e123a0fcc1f903d21ae416792c10d7a10cc113c6f322790836186823a839b13bcaaf41a58ae6084a0cfc41d0c46167a02ec3c3114a00541cc83870ebe1d3423b820d033e01742818a91034a1b240e68b4517422e745c38b9920360f14315944710b507362818399070e0e741ac85fd044e333c686840d029a3d1c65d955f196506965488477041a0174281819f0e9a00541fa83c3114a0e641c3835929be081c0e685fd044e10340d28b5117ae13fe80d83271099069627f8695181a06949b78c010fba425443d87cd177113fe36f86f9178a21c41e2918b181a406c5b2440d827605140a08e45201e27d47a1422785720abc5b08b6516a22d2c34a90951f4618ac5ae41cd968a2e845ce8b8720360c9c36c8695078a216c431885d23a21ed44128727044e194c37c41a5878a18ac9b7888126d5017600a83f50786075c1ce832f034a271c4e481cd16c607c417980db019e083ca6f82390cfe017420641cd802a0d641ce83c3041a06941c38bd90e9a303c2cc87af114a302c1cc8b9f033e0fd415c8327044e081c10594df0d92300a0d2c015073a0e1c0d288a5097e2f820d2c19f0e9a1d7c00a83f5114a0e740d28c29039a537c36584a9182907361978113062a00541ce8a1914360e645d6832f01b6033c575820f0d86308c5b78649178618b415c824320d906960cf820d08ee1d343af801507ea075c1cc839b06b20f14371884b10b616ec393887b0fba4dbc09d814502821f4c27f94df034a0bcc10880db019e19240e680871ca513fe35c867f195a31dc172887e834b00541cc875f0e9a0fd40d2832f062a044c08a801505ca033c06d874d0ebe0fd41e181d70d720e641ce832f059e172c27f887f0d86192472947d38e9a1d7c00a83f5065e0b3c364910d0fa516ee4528015073a18bc31588ad0b762f0484a8c20915b075c00a839d065e22b45de8b6b03e208440308238915b0b3c84a910d169d212e3ed91d11159067e10684770e9a1d7c1e188a5002a0e1c1ce8359120a212c42d87db23a2067c2818c27115a2f7a0cfcc0917aa1b8c9b79413030a0464292819f1661241661285031809212e10684770e9a1d7c00a83f507860e641c3839d06b20cbc167884b120a262c2818b5f0422537c36584b317e5262e3af84bf180d24164c5850317562db45df8c2717be44341218905183d262e5cd8b5f176e30245ea910d04862ffc482c6310c9d212e00a839d07861d7c39d86990d2a301a106c01507361d7c45283c3254200541cd8399114a0f0c4c5884b002a0d641ce8387073622941e18a8b041a1b7c2fe86f91f361a54572484b802a0d641ce838707360e6445283c30e9a2a2c438886b10e6462c3ed884b120a2a3454a86df203629fc55f909515252a5600a83c3114a0e6c1ce8b0b0b762b9a549c2b9203617f45808b0d0c56195a546caa920362aaa482c86b23a20b3c1978015073a0e1c1cd8399114a0f0c1fa874d15162a344828aad15020f149b5910d0c562a92546ca93161e44341e286e30e4e18ac581490590d647443ed801506b20e1c1cd88a507861d345458a91152a24141e2936b212a18ac5464a91865e161a545cacd097e2b52482ca95120a2a0a53fc24307820d0a482c24321751f4ea6f821f0fa6044a456c015073a0d641e286e3030a4dbca098727023214940cf8b29167e42543158b3c8b771a6439d45998dc61f6c8e8818526de504c59a81190a4a067a23bc32f022622b400a82e50e9a1d7c1fa83c303ae1ae41cc839b073a0cbc9788567022a4c3423b867f0b3d11de00a839d073616ec60b92f105ca033c06d81d70d720cbc16785cb09ce11dc2cc48ad802a0b9406780db0e9a1d7c1fa88a503ae1ae41cc832f022a018402d81a50fa6176c69085cb0b3913fea0e84fe914b1d7400a932505ca033c06d81d70eb61b141cc839d065e441c2e883f50e8e069445242f185e222b41338255207522b6821825b20c922962e5889b27be4c7244dc6b90b3d21fe4fa859e9043407cac08e908d870f349ba937889ff0ffc20e91930b3d10aea0480a086bf1b0c44d8e371c4204d472541d78786075a104c77f0f11075e00a839907364c9406d940908564c9400a82e510420d7c1cc839b073a) (ReplayFast.packedGroup 6 0x135c7518e3b089e01c450c860c8427164400c8e251c9e15f41098e9d24661fec897947d27763a8a109c56b042518567068511813a34f2248c7a30f164aa400392ae84271644649858d0b2a3244273843b0426146221ad2ab238d084e2c880190b2a454c0f4ce95249634f200cc5911d2a1644649858d0b2a32440f484e708760fec22680190c1a20a4241856b0a31006600c859103d2324c2c685951922139c2268e710876102c2488493042610d41728e8b0a224c7430985158a32038c28f451180e238ec0378e0d0ab615947518e4f0892208ca644435886a008c010843b008a07ec881865f09f2188c288851501d9084e0f4844d0c2a15ac98e41e9887616440228c931922165474a83fb089a34f404e924b00a23834727946d03d2084c58d80eb00c22cf4011807103f609ec0bb4b3d8b223244649843b1d2a113469e924b16361654a36805107f602747068e4f008a07a410993e1026623fc4778e9d08f600b449d81e716b20c642f4865f09f22cf49404b1b8b2a0084057834f16362cfa109c04505ca42448d741e99d3a11ec0228b4505ca07c40f48e8b00c6054c45c8212968b3a742b180e901da041405180ad257238ea074c0e929ba039259fc029015e4aea59ec5910afa20543fc8811222e1dfc186830f080a00040018d3d1d2a2cf4925853f2a912cf674a843b27e202749378e4f1c1a48240388e3b068a02360bf808c966b0b5405993d895ff055c0a88cac82ab055457f814f02a6052c7104b3195c245443234b29a71248ca58dc4ed27b12c3e1ff934c8b7b014410f85bc961b1124268924e873b194c137839d052a000489b455780c2155a585d18d15e12c1e1e6918882ab055457f8e1502b2392a390c6e90e41290e52184bd09922e72582ce1b029a39ea581ce4304ae3912580d48b004e0b8a57fcaff1ee22b5c7434aff82aa391a114d18504512bf6038804d29592bee277845d2b812be6236848695ef0cd41e686a5063203dc2ac4af5857a0faa579c12506ad1c7607f871c8dfb020414243a7874e1bf2578c3bb07d52bb6195839907f12bae079858695d3138c28f40bb817e02ec446488591da23f425b888495cf026c1af4ae58d92087418c4ae3a3b251ca570c647043a193256bc14d02a638722bbc5770b7a0ffc0164ad584c62fd2569c483090a4722567c5610292041c969800713752b3633395629593199c380861c800b09bc1478e2d0bc600140008247222a4f6a561c29920d5216604f85d3854e174c73988591cc50a9e2e982a6958309ec30f4ab5956a467255fc1c329812aee23c83c4956b3614557d5111afd09064039255001e09022b9c4790ae52ab69958d78955317843eb413d829204f43ee4aa389ce51da54fc6cb0d92102254ad2f909392a4e334844d26392a4688c9128951b10ec8924a8b86060bfc0d14619817e0b72306c60d0c3210da53fd3d101cd28b60b4940492130c7c4844a198e021c3489e49eb8b86191a426c2511099152e2a593c8938f13442239340931713bc095494584de448441788390efe1df48948001279524de0b084e9132642f40d1493184d234020c2c6df0309241619982110471233e2278465086d190604a8640817b2b8c56480bd14591e4e91587932465220612a826f1102400245fc0af008a05b4172848301d922b622784eb086d22968e188109103095444082671fd216447ff488184d609541278ff70e2a187c3348ffe90ff10c494e92ce8fbb3e3c7c887dd04aa38ac04f8d748fbb1f747cc4863887644aa02bc0570b6e1242426c29127e9212e13e934a8fbb3e546ba93710fba3e72423c66724791f7604e8ec5013e1f74715480b8b5e449a3eed4ff1f1d1f4e12a95af27a91f3637b93c48f6b019c63446c385920ef488e868c8d5f069c9b346a587b2528a346c6a106e60b6a33fc1b707d9172e5f681d3131d1726357942e8b831ab48a942df8d4a076416f82248b77039c07582e502ed166622684688ae715f41e244778a26121a206c0a725710cbe2f0844b10150bc612d94fe83af0a64064c03104b6448a060c0c90982030203ecc4b00fa339401f8ccd0342494468241a5887227aa06dc825108d01f668481d300fa568406d407d80fa312c04e832f1a1e4dc468240db990201f604f8c4a807701f406d8d0b1a1200ec12781a519ca33c4131826119023404021840d0b9e54520d2c07d01b6342c01d825d19e1036e06d807d8076069403e82510cd233e203ec1a500fa19a403a41a580fa00ec0d2826904ae338a0d2c07d0076075c676407d88ee069403e8669007656a464841a58076069403982f0834b11dc0d2803b049e0c2418382fd05a60c2c16785990b9e15cc10145998076093c184830705fa0b4c18582cf03f615ce021959f1929069601d824f06120bf411f81a485e309bc67941d784a233ea0d2c68d0cf60b3c2cb81fc80bb157c93e403b80760274336805c807700ec62586650866199401d8d0f03ae342c2f08ca108960bc43288d091a0a4fc42d185c10c6e069441e8ce50b0a178499a41d78076036e3348d08807715cc17883090cca1a3448085bf0b8219a401d8cab194e30bcaca81a518e23274a7481d680771994184868d0b7e240433485c10b460bc4328803b2b2a069406d8d252b463254676844b27e633ea06dc6650ca2166464c8cef0b0a036c67f4599852a)) (q (ReplayFast.packedGroup 6 0x1aec2434bf5939217e44e04bf383ea226a5f0c48713692e5e217841d07fa17d430e858f172e19ba39dc73b141d2f7e217841d0c460b9a2bbc42f002e009400f842500520fec57085770c8d25e65ef85f913f6263c4bc4bdf92fa263c5064bd99256263c4a34bc38b0a2f0a5ebca0d097e270244dc3ff11352f561ff83fd059e55da5dcd1c50c2924be4978373125518565dc861497831b1436387629287074c49e81eb178217e44a14bc393f6227425b89d286ff10b4014837f025e2e4c42885fd115d225644a8bc193562834a57897c912b250c2fc8b9e8e130ffc1fd87088993132c25a89da83e7139c0f984c3097a27a20f9c89903e6228a258c75b0e962efc44a84b1139e13244ed48959132228c2578894977f10b41fe842507f6126c4e180ff0aa90ca61948323135d2c3e350869512fd12c625b84b113d127fe10892ac934f285426289ec816b00ac00b801f005227ec4bc80b5121202dc1af43f1864a0fc43f8918b0d9e1a5434b89fe893f0ff41fd849e928727fc4d389fb295e25e249ec5fb129224f44a145fb961e17f42fd89fe96c3283c217841d0c46250c2cd8b6103a625f41be898e8a5f03cc4a0431d8a5e277a16fc31d05bd23e63168a0a8e77275c5068a1111f21a5439d86d9079214dca86885a977b21948bc8bac97730dcc1b0896c975b0c841dc836115e92ea61dc836107d5101e1df8406973f0fec8704b999c961bdc72343d1878e4c221bdc1471751089e1e8822683e712ec1bd408d826e0232055c0ab03e52b262f68ac895d7094ca6d4ad782a22b5a30cc6a70c3122b61fe88ac924f0ddc493458b89c62e7a1b6c107173103be2c580ee866f0cdc575418586da061219ac33528490dae1b5915889f3114427c47ed887247fa2a5c4710a95015e22b80568d8304dc360436786ce1fb25d5c4432a552b2e0358aca975344cc9fe46e788421b9a5d3d51b22e12e860a492d2973f10e4a4e4b9d829a47823fac5670fe92e6601b94cc83bb09a40ee424387fe0fec8b941d5932a251c4b3824303a92db65b689b89043107400b83fb21722084ac3940516852d961fe80e30a262d921bfc37f115e0db4496437f86fe0dac45a4b9789ee123a0eac94712fe00ac00b892103f60aac0ea41f9870e07e2113c42f085a0c441e58226970f12fc50a4b51a83a2d425bfc9c9080227fa4eec4b313b92dbe25a89b49407280c20089ca96d70ff42898b4492bf257c200895691eb23d420088e88a07140c5b54b6d8802278a4fbc9f7080227025b5c3fb1eed2da61fe8b658d76123a05dc975017e26e205cc0bb12e202e44484b638d660ff424348df91be02fc4744b6187fe476a5afc9d7094e27025aec911094e244a2e7c5cf0b352d4625389d2969f12fc4d74b458d5a121a59fc6ab0b3d2cf6359848c966b10bc2128b29879a549249ec5f912792c6e49189ff25e62602587c9f70bfe283a173c3ff0056005c2cd859705ce07ea414c42f085a0ff418883d107961bcc8cb463f87fe0fec31f91048ff747144b647ad8952273a3c9c4b3133d1e3e4cd84a9133d1b9636386e522791a3618d868c8e931e543dc950a895b131425689da835b536453181ad24b9084e21682128e1308542df461592de0d9c4c3460da5ae266a2cac51301b212221aec59506ba0d844a44595925e0dac4d945118a2224bc1b1896e8a230d741ad892a89d713ac496837d133113ae1b1836712910c9e15c892e84530c9c11444e7937227141bdc3fd07f613242578891274e26d2046c00d0012445c3bf808c84bb09743d641f3821649920f2c1e503e600b20f4c02d161e4b040e84019803215f40f48e3b24661fec89794d924b2050403a80390f1e120405380c3035a393a0f4c1e91d46139c21d837a89cf15f491987fd0eda006403a85e91d5639c48628e7e86f7460c74a4213805204ac1c9813083d315f41bd40198afa164400c8e2503d23a8c1098e9d06f748cc3fd912f1051084e2c8858d042609ec21f837b09ce4e9475544e7842616342c8837b1926165464884e7087e07a475180191c4a13ac71d80a70ad6147c099860d1c9d13ae109858d0b220dec21f8c93192215f42ca80190e124f647128b3502ce4664738914b08f211ac0bd8037080a1fdc3bf874927563a520f4c591042607a471d84eb1d3a1594ab244eb8b2207a471d8213192615f42ca858d00321c2459a8c91227a13ac30a8e711c4a48cc3fb877f0a221e4a30ace71067a38940bd898b1c9e04cc0b38e9d24661fec89791e90822105c30a92330fee1dfc3fe876d16360a3c73f4b1ba4ea09320f4c59103d113ae2c884eb1c7607a6727859103d205fc30a41e98b22324c648857d0b2a163400c82130e124f6471292591d3a0dec961846b03d113ae2c88e71192632442be85950b1a0064109870927b213ac89e8e25166a04bca7e816702f6065c74e92330fee1dfc3c9c7491d5610ec94d47499c1a0a64a8947099c4a17b438487930e923a7491987fb225e20a475184ed0e5a1bca414d47d1c9d1d263c987090bda09ec7128c931922139c98686f316363a8c4148e3b0e92559258dc7090d0e2c6a3c9c7090d0e389419e834d1c761e4c74e88291d462c6e24692c290533bcc7274823814e18367308ef4842716441098e8b1c9e18343898e9c8c1b1bd42c880191c4a052c6498c910afa120459484cf09a2) (ReplayFast.packedGroup 6 0xc842fa85fd125607bc2cf86b712e24db437e88b283b725fc4be83ff07f624342ed82bd0c8a076c4a6411b86b215f405d86c707fe005c5ea86b90dae1bb4397872b05e6084c12783a517e607d4ac385f50b3a176c11191d30236254c190896682370ca44d789ab130e26a445b869507821be45e28871023620ac47285a9093e267a194c321141a281c15a862d209641b44d08e8286431a5419283a085e71b1c5ea872b07fe0fec322870905e626ac5068963123e0ac40ed42f38d8e2f54395870907f60ffc32286ed05e6254c4b3895112162ef480d42f38d8e2f54395870905e60ad4159890e85e70fec1ff86c717aa1cac2df82070e121cb437f86ed05e61e4c4d742f383b6265449083210f662eb20edc695064a2c2c36741af81761b1c1fd8a1513022f540d789b30e5a1cbc39581db05e61bfc4ee42f386b2285419286b9141e0ffc504821317e607d42fa859d0bb6474c4b482b50c5a2bc4427865683b71ae41ff81db042607d4985859d065a176a109c6b9085e10741ff8623033e165c0f885da83b71b1c5ea872b13661bb44cc8a0f07fe0fec32285bf12d20c0415a930b06ba34020d7c0bb083a109406bc74d08d102ee3a58467095a18fc06b837306c202ec4bf8c0d132902ee31f84ad01ae0dcc1b08379035e0ddc05d83590b9e0ff410983f103b5084e3638bd50dda19fc0fa892c83b72db444c84bb1266084c4ab82b1122207ac33590fe835f1b1c1ff83fd116622d4376916717aa1aec17940d78c7e12b439e80bb0ca2035c58781af07ae0c9424788c112ea0ca483081db0776217497d43bb885a1f2c412868d05ba1be42c280b713c61adc1e141dba0c20c9401d86c707fe0ff436b86df0d22263435b89e30d9e52bc48481db10ca053449c917907da084c1dd895a86530c9419486af11e2127c34b448f895a02ec31f80d7035e13141ebcb0f0ca227a4466897f036a140418d83290d5e0fb447e83bb0c82259a194c31b0fe21fbc8d588250c321a3437d866f0db613f20d7c63f01ae2c3c25686c707fe0ff427386dd13d225fc18d848f132a1bb48b383d70d6e27ec28b86e5065206bc3f891ab0d1a43f42c289470cde0e4c27b91008a2f0f5c37684ad077a145a0d7c3ed035e145e57988fc891f0ee436f848f13f61b9419486f91186145c2c284f7128e1a3404087c90fb6562c8ef432990e221d48d591790d1a0ca40e981d911462fb449046e5863602dc06c889311461f2c3f78328891f0ee401d83ff07fa1adc348867f03a61a343e5876f0fde21d419488c3114613dc06c848e8dbb035c36e92fb0b9d1b76273863f01ae2c3c01d84ad0d8e0ffc1fe885d10ca1f2c41291790dba1adc8b386910dae19fc37d81d309ee1a34247897512da03641dc832911191b7642e84ad09ce11e431f80d7161e02ec37284c5104a1f2c09983fb13c625d487e868d1272161404086f90dbe1b744c693b707263a12372c8250f962c3c32886fb0cde1b6c27e868d098a25d227ed313106651e2273c4e709fa2db42628c0489fb12b431f80d709ce2c3c27e88712356173c18d847f05b9173e4ba84c512fd13f6256863f01ae02ec27384fd0cde17d42e786e5097225d2372d4af097227a227ec4fd090227a448489748b9f074c58785cf0dca25d448684fd056e0ac4461892b129a084c4b646e583e627a449084fd056e0ac4866894712ce084c4ca467fa866199c5a140d781ae1b9433f8b6d0972139a44cc9890802264233fc3fd07e31aec1f84329865219fa372c0d70c7e12b439e842d083a147c37289e9119a30344ca8c0513f606d428083b9138a1a74461882110ea228c8bc832907d91b9639e86e5085a107428f882103e50bce45d84011189035e31f873d0d8e10b420e83fd17aa1cb437680d70a3e0bcc37290fb098a1a5a410c0df16d11a5e25989ce85e700a4216812f13d2233428088211199035e25686c717aa1bb436b86b90c7e02ec34b889901ae4b6417983a512420adc4a34899932a0ee44f486b907fa228c19481b707da1fbc412910f07e2271234bc6970dcb132c26288988d2f1b1c5ea86d701ae0bcc34b88712316131480d89168d2f1a5437d84f716d207ca31fc73d134d02ee05d84ad934613144d743f181c61232109c6ed238a50fc320821281770ffc1fe873d07e227a44f683250d2a02ec25689e30d9e100443289b922f22ea44c691670d7625d41b9896115e2245c4ad8211054502ee4f4873d13da1a54192803b0d8e18fc36789b910ba21943e591791752263437683d717aa25d41b9945f23520fac57880bb11320ef44ad88f1012a0494a2643f187e206bc2628c0b11f912b620e8ce887e300ec25689e907e207cc31fc9e9064a0ffc1fe86e50d6e27b48b38695131a1b3c8c68ba887e327a4192803b13c6100434b89b90dca0fc436782f90776216c4ad88270c7e45944f24c0d8d8e0ffc1fe86ed22ce2f5435d8c06895b131426384ad283a228a605c49f095930261ff85970bb60a842d882a488ef0ff435b8476980f2714602c40113f5300e200889c980307bcacd4bff859e1ad43484bfd86de24b23d6c947126612a449a41f383e6139ca0e84bb0f592816182831107f123e621680290dd21c0c09788508dcb1acc37240bb81762302318c3ff07f615dc2dc462f8c5e23e4508462f8c5e18c45024129879e03cc0944bf787fa))) (q (q (ReplayFast.packedGroup 6 0x435474a90e121b613442fd83c5276e434409982f714b5050e06b82dd013e027405a8019002e0ff401483fb0076119c336866b064a06bc86d8143177e2d8c244848703b61d9454583cf0a5e0fe40af92888287005c1fe801f07f60d140ce81db27de128c0318303062608ec0a181d307fe0ff41ac871104061d940f5839f1166263c4664143868a050a0d7c467035d050e0a1828702ee22ba06bc2dd003210b420e842507f615ac234866d06ee035c86d43778cd619b4332809f013a0fec87190e1213e408c74a8f1f04de48749c3432587f6346216ec41d084a0b74192836f8ad611a219bc3fb1bbd0c961fd866d1bbd0b7605a8019085e107421283fb1bbe376c33685dd017611a432685691b262d8c5fb89e11bba13243b1861d07c224146f0917b03a625e416e42038056005cada8b6904050c764d7898712de144448442f78056005c03088210401076e0ed89f1063a240a0edc1db11e214b447641db8a6214dc4e740b5816a301c23381f2835f10b421280d7977e153a05ac0191406301c2178425016a035c3068325077e06bc314939b0c9a0cdc20092df10b621748e887cb0e4e1b5c37181db113225c44d290fd126506be00c8a03180e27dc05d8631097e0fec4df862b21c5035e60380b50eae07ca05dc5dd0e12175205acc0713ee10bc20e83fb0c3a2dfc05a85d506dd02d66038b7f0d2a006450186d913ee1d8c31885dd06661c243148b3507f20d6425f89bd0bf21be4438886b2316474496f82f726d5006605d801901ae02d460381af16fe27dc1fd842f083a18741b7d0e10bf20cde25f89bc835f06bc00c80b5180e02ec4fb86c707fe0ff41fd85dd0baa191438486290e9a1cac306832512be0ad403e86910d262122144cc03112108f600b807d29ce0ad465b8956816b02ec20e842508d202ec00c80d7042210bc20e861d0d8e0ffc015801707fa0fec3a680b5061e0c3439787350e661a4425185bf0d7617546ef90e1013e24f4142820112860b7205ac0bb0032084436383fb047a0c0c8db8289013a0cb478f8569016a068c81190db0b2a0624442432da40e1772144c303003210bc05d841d01ae18741fd8ddf1bc2177411985571786369211ec23d016b1d3400c842f0176107406b861d085a0ffc00b83fd003e109401483fb0ad615a45fb8487227e12244f08739251202d42ee85d50b62018419483370c8a376c0e9812b01320284516910b05ba18541448b9285bb277450a42898dee25e205ac019085e02ec20e80d70c3a10b4015801700520fec86a8ddf013e0274030810b0402068c8708b1b21a204ac37b80b4847b1d3405d801901ae08442ad8479085e107430e83fb02662d942ca8513227e12242b489e10e7208f486a8ddf013e3a5496e8779173e44bc82d88950a1908f609980d7003202ec0158017003e00a41fd85dd0baa1a8c2d88103047a08e46ed8ddd040613441278081276e34da11ec42f083a1874216809f013a08d40ce81252abe0a2449e8b8b1725084633d83fd03eb15ac24341db87fe0ff45ff40198032035e05d80d683571ac41ff82bd05762484600894681af1074212944480330ffc1fe80d705ae06bc3a681db047a00644e286b722ce11dc1d74019847a076c1ac80d707fa242400c80b728c2272200cc0bb01ae06bc3a681db06b208f416e831f07fe4bec4c7890910ba21940e980b7104a45e400c832d0356167c0fa86b7138100661ac857d085e10742cd85f50c4609fc33791ad003106ae97d886522f221744128909016e263c0e983ff07f60cb42cf86b712ae19142ed82110b9622440d588e906bb02548d0432d87fe0ff42fa858f172e0c848b386df13110b761ff89b313361adc97d898f121221740e980b7104a167c5cb859c847b06bc3a68b4f017608f425f8a0c847b035c05d81af03b62e1c11e84bf06361a9c1ac84c111460cb43f887ef2356209416e861909022334461866f132a0e4c179432d83ea0fac4b383bd11fa151c7e5423d856a0af415d84bf128e259c490821103de08f4194c061280508f626088a283eb0ad457841db81ae06bc3a6857d03b6093c11e8a15136607d41ad91c5133108f63a683fd07f608f42b585690936276c17c84a713890be61fe94ce847b093c16b857d177207d61fd84bf1b9e0f1404f8e8483b702ec06b81af0e9a10bc20e862303b608f45c981f505e728342fe8946847b0b5c1be892e83eb02ec06b81af0e9a076c20e842f0c462e4c1ff92fb131e242442e81d3104a067c35b89310d4224cc24088c3238a24b20edca0f1366252415d836f1a0106be05d811b884a107423440d7884a02ec20e80d7035e02ec363811b03b625bc5ea86ed0e56261c0fa821306ba0bca0fac6b907fe0fec0fa41db823606bc11e897f035e046c0ed823d81761b1c1ff83fb17aa1ae439582f903eb07d4985823d0b390be63638bd50dda02ec10982f306ee0d84496423d86020cb45d341db835e046c05d82f9047a2ee40ed81ef238a25b436f8e2f06410be64be842f083a188c49585fd06ee2e4a11ec3250d2a1b3c1ff82f9121a07bc2ce823d0d6e01844b884c311190be64be886522f22eb43fd411b817606bc1ac811b12fa2c3c4b7897f064a1b3c43291790652243415e8af505f213fa194c97d064a1b3c42e882507fe0ff419486df12da459c35b83a1897e25c2194c35907fe) (ReplayFast.packedGroup 6 0x7e415b87ac81af062c05c8025016a0ffc06b81ef046e50f40d586b10b3e1c4c17c8061002e00a40758713013e05e40f541ab81ae009405a818b03de08dca1e8061085e006405c842d083a005c01487630ec2188c0ed81ab0d6e0f3c1e580eb02622f5c2b5841d002e05d4043837f10b225220f7c0d7016a009400c914f03560ffc358859f07f6315c62a8a1883d7107400b802907f6021c076815517f622ea0d5d2030ec5035e0c580b9004a02d400c83fb03a6164c2c8823503e208cc0ed80d70ed2050c2b582f91bb61c840f781eb035628320f7c99b09020c720f5c1eb131e0d6c5fe41eb92fa0aec49541db8ec60fe41838226831702e401280b5003210bc20e83ff0056005c318818b0ec6188c10985970b36450c0fd820306660fe418783cb09d607ac4bf418b8172009405a83ff002e0ff41fd86b10b2e1674389832514320c2c17e8307061201f4a8a823f013e270c1158c850f5906160158017120e07ec490890d0b3615bc491837d03b502e600c80b507fe02e4358861b0b3e07bc2cb951b085e0ff421283fb03160c3c183830d0d222e9c381864d07b2083489f8184841b10b41fe842507f6535a0fcc1f91221061605a80b90c3606140c583fb07fa0c3c2518205004a0a1c04f8dc317ae07ac0d542058f1e26ba0c5c0b50172186c012818b013e0a1a0fcc9210952244a0d7c2b3057a254a0cfc91113360ac44ab418b831602e405a86b107fe186c2cf81ef0b2e546c1fe83fb0bb616fc18486910e060c4c6ed913f03f1062e00c80b50172186c3588025085e1094326818b01360a1a0c5c3ff0b3e07bc604418581ae02e601280b500321d8c05c8185240607bc18388290505061601280190ec61d8405f80b9140a02d42178017084a00a41fd85db017a2e9c3268b3507f22bb417e818501d6062c0cf81ae83f311ec0f589c4835f10bc21683ff07fa45243798691232e164c141419f885a00a41ae812a831715ac880418587f20bf405f8a05085e10b41ff83fd00521adc34886f322920a8404a8477025502fe180818a817b10bc1ff842507f62c1c8c4864d2a0d02e600c8763004a02d400b801f066e02f40318b07231202fc18382270d6e02e205fc5770c62285c5068a071242259c31582b3216902f6199920303de083205cc763002e007c0319189061e07aa012c0b5003210bc21683ff017a1d8c3b083f5004a067c0f7839f15da0e2405f86f3017206142ce40b9873e005c0f783f515da06bc01483f707fa465c18b858701ca4d9405c41af873e0ffc0c2859e833f088c3b183590afa10bc20e84250c46067c34986b90d6e080c2cd85c50c8e07e410881af1382283c508897d12c6242431783c714cd06be1ac82051412282c4bd81af127d081621784250c8e10743118359047a272450d896912922604201862b055e263c102825d20d908f6212842f0c8e08f431582050bfa12fc499423d884a10bc323896b129618bc2fe82af216d08464ff809d120908161fd90e483f3285450b8a0d140e07e436c862b0df20bb443942038d72074c2c9841d085e188c1fd8bd921c207e45b0898f0bfa26020fcc2f31429067e20e842f0c460ffc21283fb033e165c0e981f10b8a2f643238203131e285450b8a0d140e0bcc0fc4203884a10bc32383fb1302260c4be897b0bfa07e631590e4804b006405e87610ec602d421783ff002e07e4012867b017e54540cf40bf859e0e7c10880b9817e02e434a8699139107e61ff86732a3616742cb827b17bd009600c80bd0ec60fd405a842f085a0ffc1fe8025073e2bb41c486f30d22061634986b7017202fe00b802901da10b420e8521142a23344bf89c5017e140a05cc3a1073e005c01480ed085a10742908389025e0d6448492fb063e216c42e87db0f9620940fc861901722b9c4c489c90252061446f41f9916a22ec46884811185009600c80bd0ec60fdc1fa8359016a10bc20e83ff002e0ff45ef85890bb6009444d819f0d6e07e41c580870ba624cc4a3892b115e02fc48441f987fa10742c48761085e0ffc21283fb03f20c4c2df864d0542027404d80950ad2174c24d8ddd129624d429b88d883f32b940ea81eb87fa0fec25f84b3138626d20edc923124a241c486891f035f1b642fe862082870fec6e14025804a007c01481f928a902f605a86b107fe1c542cb859f0e2e15f400b83fd07f62d8c0a180bd2a361c44a8a94e7049e09e465b83c5190d050e38b8b6302861ac41ff87150b2e167c382801707fa00a42ab951b0e222f5417e951502260ea4076414387fe0ff418583170e2102f638b841d016a1ac41ff87150b2e10942cf801901ae1da41fd82351bb615a46ee84d1085e171432381f103a60d640f78bd907fa126c5b1855b0dea15f400b801f005203ac05e8133072e142440a881b0ff21df491992dd063a050c04d94d5033a0a945eb810307be08f415d8cb30409050e7138e1904ae386a05ec71716c6005c01480eb0e2a1bd41ff83fd28120eac38880bd00662bfc9e240bd802e00a407583fb193631cc73c8c970ca602e405e40d7883a10943ab846881774764a1240b581ae0b7404f809d016a006420e801707fa007c212802907f6050c234856916c60844244848713c21d8c0d785dd017621dc0308b350d464a241fc905f02be06720d7c42f083a2d8c30e8bf70912156c23c802907f6)) (q (ReplayFast.packedGroup 6 0xc7e0a987e922ad0c760a9813b1af90c1e3dc90c51cd90be68628d6283cb43146db40958c9a02549e94017802e07920f4c01703d10bde00b8afc85e7005c55142ef802e233a176c01724b50b9e00b953685bb005c383420f802e083a078c01701e10b4600b8fb6856f005c8964101802e0402144c0172535034600b80d084f3005c44b425d802e4d72121c0171e9508f600b928a8467005c21b40d5802e03520f0c01703c100b600b802c845705143ee422989de54fc4c5422784f64f02110c259244d087e3fa851a842705eca8b42118902141a106c5e50522094c8dd84d7001a3c62102c3d923660aa2101c6f106a907ee41e947483f3199c93c41f58f1a03120f9c6c92a09077e12c81de83e3056c9074015821600520f7c881243507ae0f58b13163a0acc59641eb83d62c4415a8b1483d70ac415e8b2483b71adc8f841d582d64d2c03684e9033d06beaad8d00833f005c05680410b4a04ac85e81a3151603cc07e928905de0392065c47b08fe3d9a062c0cb000603120c2c4932495025e00b816109d202b497f90bd132611040208f4b0a3e025c2a28a8b2a96068a08dc43f2a1e1c7ca4740d7850e290205ec0170432087c01640b5802e0f6ca9b402b809e0882014c21d0545007e1f391e480334a9c6754017802e02d41fe80190d5a07d200bc0b5002e00a41fe83fb003e018414484c1096a15a40f7401f816a005c0158029085e10941fd801913ee090c3a281db0c8e280c3158de2802f00ac08d80bd00321b441fe81f501ae061400c8745002e06bc0158029003e280c47a89f716fe18342b482bd0db20f447e5895e803f00a414481af07f6007c474936916dd007e255819e802f00a448d80170802244200bc0d7030a006405a8745124a248c014891b0d3a243c00b801f16d6221c455832303620de448c41af8056046c0d781eb017a006436883fd084a0fec4ce856903a907be24d89b483d7035c00c874502f6005c05e86d1083a10bc014802b0c3a10b41fe842507f6124c2ac856b090e280c29b90dc83ab126c5f041af894e02d40cfc3fd07f6067c2b4849a833f00a420089d2816b00ac08d401781ae00ac00b801f016a10045fa40b58052005c00f8b511379007e05e80d700321b44216841d07fa121c24680d911e5005e01580d7017a061400c86d117820ff41fd80170936270c185913d0e5a15a43b34017805600a400b819f016a17e400f40b5805612d44eb401f896a274a00bc02b030a035c05a8017003e0fec0318dc2817b00ac0148185002e0ff400f83fb0032046c3a28569066e18c424d80632276506c05e8b5d13ee18340ed8a030db207aa015c02b035e00643ac802903aa131c5b641db805226fc20089f283ab19b48a28018835f19b400c802b228a00ac33683fb00520a240308dde805719b400c87590e8600a4216802b002e007c21283fb0cd62efca188ddf0a9e0804031941b14062db40d790d121c106be1fd89d30a5a436a014c1d50052173400c402980520754212899d05f100a61fe83fb0032174408d856909362d740ea80190b86035c0c2811b0e8a15a43688bc100520b4489e86d7035e07bc4cd89bf1396076c20341ef87fa0fec24d81ef094e27520f7c3fd07f6126c0c284a7133e277c0f5c2bd080d06be1fe83fb09362d7a014c42f03aa00642e1842501ae061408d87450c8e267436886d3178210b400b80290de62f5489e830b060e0c2403e81db196e03ac08a809d055206bc219896283b7270415e899a83ab005c00f83fb0032377c355913b2272018a0d5c39f2201067e44f85f91139062e87690a70ca643ba0c2c1850eba00620c2c41d084a00643ad846882870c0c8f340d78032107421287510e9e11a205fc2a10c9502f600c86a90d562dfa05aca0f13660af449140258b222b2200cc3ff016a009400c86b10c2619b42cb40b982c6561a00cc0250cda02e41278025016a15f400c83fb08ce377c5df809f1d2a2fc41e240b9804a006405e80b9004a02d41fd875f0cda02fc6ef8061096102fe21791a30cda0b9a05cc025007602d405c80bf0ebe2c1c8c4830f044e0f2c2ab80150d6e07cc0ea40bf804a006405e40b9804a006405c80bd88ce1d9205cc0250ebe12c2012c0b5003210bc20e83ff002e0ff400f842507f6009405c818b01ae176c0cf87630ec2188c05f80bd0b7e018c3268b3502860fe42b4856b06060cac17c849b030a06ac04a8940835706ac15c873a835724d444484ab1265067e0c580d70bb60ffc1fd819f220a18a410e951b016a1ac41fe8017017206aca8a86910e0651545fb86d7004a006420e801f084a11a43ab81db00c6027404f83f3054223e45eb83b71156234c0f5865883b70fec1fe8425083a11a42b4849b0eae062c06b85db033e0874a8d80b50d620ffc00b80b903565454348870328aa2fdc3748025003237746e181db23422f5c0f5890705762d520f5c2bd064d076e216802901360254098901510a222ac45b82bd1191067e0c580d72a3602d435883ff07fa005c05c81ab2a2a1a44381945517ee009420e842507f611a43ab81db1bb6370c23d819e83b7109420e84690eae546c1ff83fd002e5454348870328aa2fdc0e9801f00c6027c1f988f917ae22ac46688bb035e1a6411441ab8316035ca8d80b9016a15bc3898a1900fa0c2c1fe83fb05f2270c08d8757040a) (q (ReplayFast.packedGroup 6 0x57c2cf8ac5268e516c1a4871b07651e4e8cf88a12531167e172859e81f30b94580951d217a4f8c07c83188f1f2dcc0408ab08edf194cae2829510721f1c8f9408381062a723b2c6f70b0a4c4c3b287fd082e521a3b2d389262515be22a88ef00a215ba21ac1530abe10d21e5c3cb079e512a3b0c4ef26f510d60c48435270d01260248f1a8ebf466c3b9941e8a171bdc3bd87790fe644bc28591fc8eb7135c0a2939526f913ee27d93128eb33bfc1488f328e9f09ac900474d84de0f12024d0d727961dcc3bf877b10861f14688804921ad1d0e13786e900ed1cee88c92988e5f0244394c28f052a39d2393ca13172609bc742410f90d23a240874721a5122be407346e98ef61ba43b9471985222eda388c26b226a01e2387c295051e41f2384c28f0822105c89146018c0248ca383c28f052a420a024cd1500911c162d686ff8ffe55f2361c2991ccd15de0a28369000615da024c04921b100e601c86c28dfb0c64369832c8df70414365c03f0d951bce0b086b88de34dc473f46eda14e4dc485545318a6229e2374c7c510861dfc02443eb82ca13a422089fd0a3e1c3c1f546d782ce13a436b46e584de4cca176c2ed13251b8e9d98773272d1b762b084588a07140c3c146d78dae264a36dc033031209ac1f3814f00ee1de43d291108daf42f4971947e85db13a4038804502c242f417646cf8ac2527a22cc44909ba04e422c46cb846a469222cc58908b11b0e2c294b9262513f62f084fc8d7348a485e8231034503d607a882f001252ca358c28f211911ce23d903c865f0cbc9c3412f88e211cc09746afa6e23a72355cd71020e366a2cac5af0b291a9e51e869b89962dea34cca650996306234bc0590059148e26885e30f6907ee223852303f51a561a793cf01d907c60ad93dd03e11a4e0c492c88cff052c511467b841e08e2339c4d109d9199e54594248cbb178c0e2828f1e31196ea0c927c890b192c1ec916e87934b9408042fb82fe1162179c48509060bca105d3712161012613786530bc20a542258945073a44a48649299282a18dc10593d700920f2417d41ff844607fa32cd299065f1e1c19746159fe641640a88e6482832a7c68f413d827a1854714413d827a3a840a08e3e8caf0a4412a843713cd19360538ba0861705449c791310615191696d87728c834b6cabf463f80664f1a31cc87f046518c695b8fd68c5f39ac8628e5a8c5709ac89a921a8c470a3c84346198bca399a2eaca430ba914de60e8b390a6e304230acf83028a3cfa309c211229201c4119461188364ba2306c2352031182620794ea87e7532c1f94425826e39da138c42528dd096613882588bfb10fc42341db8d96076a0d6c037035917ee0338aa88b7701142dd45f180761822153c5f5054d17b618d86c2865f019c19742dd80e20b722edc31506220a840f942ab969a0aac5ab42e396520b8a2eacba51481173e01b80331a51173646584bf1171172e0a191088b37015c2cd45bf8b7e2b7454782b1157916fe2df82b505662a122dfca83057a2ac21f9d1c5287645221eec3f324f61d8a171cae1054219320e5d0fb2441009e02294ab0402009c0e580e505c64a9a1ecc3dd07b219322d4c6b328d9130e50e8a73098629ea1b1c5a91706249c5e4836317a116a61f08bc71705167e0568045218203b22cdd435254a4882108c6f106a105660ac82108b2f01040ae89768b2b015c25d457b8cb6115c2f485af22ee15ec02b82a080bb1de489787a50ee620240a8818908920174a3445898f461e843ca877f2731161e0c48153238e28043d04577800e4a7a2b9c03d099115be01e856e8047008c9ab456fa5ca13222b3c14b208d15661f882be8aaf06248e345478ac6041c206452f87ce3e5a290c30107f10c2e240830b23590176252805c842348cc40b821084b3099412c8e668a2f0a0430f451382b62e0489892528477083c11d4511887e13a415b430ba842143217ec5c50c8d0b5621f82f50d761c6429042cf85aa0b3c18582fd2b11140e3d290468a0310fc30e85730a3113fe11a83be89db05446eb44e7a866139a275c4710465139e34284f50cf21672057c0af015a13d2264c071015a00b225dc7290c9512b62568d4889631cc42b48554847f0bf4184823f2a2912b61328d4e893f0c348a891768937051455a448f84c611de1378db088bb05247aa44378eea1ee43e9443382a205247c0442d829e10b2217c15102923e0a216c1491ee910960a8814f218d1076135825520e1101e12a8efa88071c7c56043b5890a4b3a1abc71f02da09ec17283b3076a0f2c1ab43ffa5fe51221bfc43f0cba0dfa1fec4d729a50f0e2f683c287f7179431c43f78cce4f02176c2ed03450fd623d8f0887e71c043b143f184460af49fd806287db059427484412aca147c308887925fd087e2b3821e87d754e497f4127824e00b21edc28f1b7d0f5e12983d182fe0cfc09c8120878f133c11943bb88b60eea1e1c4ed04650f0622e956885570aac5d843bf84f64faa1ddc4ed0be208ca1dbc32b1cd90eae6ae94d51acd0e863ca87b902410e5e22d84e3122a1104036825d0be205ac569869a86ff17a493b437d87ce52321bcc2910fc50dde271845d04650d7637b899686b705741aac0ad066f42f412143338aaa50d42a7432b85224c12193cd611b524d246bb432580264c8a191d0c51df5) (ReplayFast.packedGroup 6 0x7d69a5824f1af605fc95a8db083934d2c1278c451b4231046bb829502fe4a643c0878510621ee442181f506b227d46d68d9f0ca64c0486494bb224219640e486e10d3a1dc20facda11aee05fc94c87810f721e546d183d11b3d00d601a81f502220edc3218d5d02fe4a643c087b905f1190e14a816f0c52041c321847f09fa361c13f82a51af2094451e464382fe04d450e820514410ede2258d7b1aca1ecc10441f5889636846b08d77052a082201ac643089618a401a8d011ace35f43f78208806b19fc0838035080611fc0fa8d78806b35ec1db80351b964eec6e3467f9aca3574132817f256a358a321c5fd1b4636842018d768c7306240bf8d828c23112c2f28299038a574404842f588820bd435a86bb292117f60838d608baf041c33f43d786b205fc09c884f15c61e3a1dbd18f22aa0db2183c307076e027c9fb83d702ca4a5c6e48dd51b7637cc1f3932b0f824b1a1ebd3f71b9237546c2817f25321e043ca87b907ae36ea201c3e702fe04e4201450383aa113c3cd4403a3ea4a621e9c5611ced0c1e18383b7813e355a183c09f00ea37241db8dbb088201b412892b51bbe06240bf8ded060e36121dbcdf30f2613f40c4817f08f237b46c2856513f90c1e2b283ed08a9029e0c48503270d009643280a7191a38246458307076e10ec20185910cd234e401f82350bb2177473d802527761b4c3688e9b031215849c387830f4a3a442cc91a5249616cc1e98751020a03dca93831908e2089c40b81ba876f029c7048e9f1cf634e432982950bc2112c74893f10b4618dc41e88450f721e1c8948009076d100e0538e9c860f029c70488651cba39ec20193bb1d364e1c18387808807397474f84031d3606243c944039cba3a7c69c84fd0f2641740bf8e910ade38da053c865014e100c050457580e213a4176956b1e6d04560788114880715d4a888e070aea17f497b85750bfa164433482352032100c37386430c520a9484b8669034a175c7498189270e15840f58783129e06743d287130c2218e43fd46e78cd21d4c308899c8bfb15d4a888575087239e414a8e970ca621cc74993870f0a1f148f98e85065e15ac38b84dd29ee38d22e8c56b0e1515d6706803f0c523a5492593f116b20a94262810100e206844a7829511b609a60c48268898b113454f805127e2492c3148565092a0e840d0829512b212e426384c512aa222ca0d8964874306942b284e316b2240417795790aea0c0418682150dce33ac06a953a814f029c050426982fe38e20fcc1390741029e43280a703f2544470341f9814e544405382690c86267433481a5084e10a42fe8669034a10e42b5871303f2146428f89e102663a4c0c493870ac21e0c3d281bd03760f8415e876b0ba212d45b345fd852a112c31484290cd215ac2fe824f1d2606242b08b39265a2eec10283e72aca3a12134c0a72a222134053826910e7113c4ce42699cb63a5c1348e930b0a4bac9c3484d814e190ea888e78814f383431488730c86213403a8e95089a014400e85731c76029c738484d807a10e403e8c83034239e4226924b27e2007408084e308aa06941da85f12585190e22584390c5201d47128e7f1d2a041c23f829524964fc410485a31c7601c4274931b2af2190c73883132a76291c426846b0ca2069424e48738c523a542268051003a21cc2b980751cfe3aa471d817f0f2521ce03a8e251cfe3aa423f84fc8de713a4379486b8aca2ba2110c1610a3d08260bf836d041202420fac14b05b207d4110486590c2219404f8d9490cb392c430c8612a22219227ec65309f921968c8886490d3362c6cd84fd1b1d2196a888e488d870a5436148619c9e027c6cc445588aa138c11947e39df6530c78942ab85561f8a42ec01d0ae5216e0bd9530909f566458b432186421332412c4411049082e105909c90933bbc77b4847a59a4102412c4e9104903e60af80f890674dc470f482b82a611ec3b2482988fa55722cfc15f0b3d20960b2851e90431e2c40680c5131e133240bc133217a21423ffc17f29e115de0bf85768ff7387c1be8e848c5f18bc73c47f595aa41ec3ce90a08fe33fb40eb8ffc81eb0a3c07a911e8fdf353c14a8dd88fc71f8c5bb47e989de08ca3f1cb47171d1d663ac8295051e422a04cd2f90131115e2d7845724aa478c24e47dba3e63742330c45b0cc11f4e00d80472562262a3e5d5ab1b7918ae1f3862a8e774eb40bf873a812f059494b8096814f094405347c9826e2ad23dad2db1a611e6e274816106a90e8619f817f07421e0499e8009000e1e6c12544018802181a18ed2db2491051e0a38dd11b2a04e46c04147828e0c746c84797a756370a363cd01209e053c8074639887e13a40b08639291d198639886610c8d104e19f8261082502d636380b48247178c09140e381c6122209fc25b038a49b490d40c1a16a0a6483440a782fe4ad201ac0a7006a0b6409f88610f2e1e3406043d38bae485c2ec435187a60d423d9c2991b61048e09d84d704c2048a0a3c153028e1f72309c34f093a13c40954145828a135c03286128ddf1dd43ca94a92689184e2f2825f067e571a1b3c5f90a19075e2f281d683db0d9c0f6435186a21bbc309435d81ce560c441427789de0cda0fac1f50f7507c613b81f08247048c1ae47ada9261e44531435b89de0d6a091c33f02451c6e172827b28ba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6ac0c184e30872113c1198109079a00f422582751f8205fc56180908307042404481ab09ee00941e690af256e3f04274899302c242f40d180ff24964282084c089035613dc0128439079a068403e91b904c2113c2b284e3046624540848133026e053c3f68d011f4e0bcc05690bd0af24e1408ed2130ae504260d081ab04c2138c21c844f046617841e6803d011213dc01292dd0ef61dcc3f9877f04ea042423c858b2586413c37a84008213112c96e87730efe060c3bc87a50bc2019c3eb91170ef6210c8dc90570b0615fc0d286510d7e3e9c0bf933d09be1384048800700960a6c08e82cb0fd619c43ef87d9068604241f281b884eb112c3148f3702c202b48fc87d30059098604481ab09ee00948dc85e10872112c0338261026604dc0a78d0108be40e42c2827526b646d43bd877308f21fcc3eb8607099e4b5222fc0890dae3e9a130c1ab011213dc01291b90872178413090390c52117c83392b71f4d117e21c8575068f11348314261a5ba1de43d2877b0fe6161413a905b0c0e11e425c84c125661bd4a4787ff03123ef20d5c08904c2122406581ab004a386c2b181070fd239f41a386c3072715a45da43478c520c8615481ed8ad2295a0d5c45f04c2032c24483cd0ac64e3c0a887770ef21e3440687a5225e141c28684d50ff606ac7b690a1020e031492581c109260dcc19041ab82a24e3c3bc912f0a1a415caad85ff1a0215a456f8b9503560e4c1d28be317a62f2c18d81ec84c30f340448347004a3a042b1847b0bc2201473e82610ffa395a130c44b011200942f085f11c6213bc2cf8d012ab620443bf8e670d8649d413047fda6261ff43b68e670d86495a402c089004a112c03381892632061473c434788be0f34225856308f64e3c0a890570eb61de48978507099e20141a38fc1214215bc2cf8d012b2641aa1a3c56308f6054428384cf0a1a0d1caad85f91a0215a440b90d10b3e3efa40bc66d17f22bbc0af80d91f721b2c7d0480588f61fee81e90af23720bfa1e6c3cd1a651fc62338a588fdf00bc9bf87730eee1dfc3c689ad22511fa623e814d020e3fbc3e7c0010773041c68142ff9cce40f483341ed877207b2154d53b05520c3c17f81128f6727d41ad4277815a09da388c29504d61564a0b80471521196e22581890cb64e1a2acc15107ce09ac38894170ef61de43e287a50ab11e3e42580128f17113c16e4787813e37a23c1c83d108a210c3ba87c727064cc403c477182fe524c97392988ecb113c3f4470ba08a0bc483346fd854a291a281c43d0a05084604480a082570574056812b042251c2373d00f23723fd2370d3270ee51aee23d90568d6b18941da8f448cff056c37b9573283d190e23f8f3a80b301c402c84c88c2f13bc8fd944a84c3556c1309567103117ee2b48e3884e711ec13980748be35554a4945d7a4c2494a242c5e12529117e85491b920c90f366e591b91b6107ce0f98484812b117c04a41fb8ca607ea0cfc15d033d09ce1398764812f27d404b43b7887656f215bc451263d0a2621d936083af13c49de41c988760ada0d6c43b0511067e038819e81e312040d640c7889617ea05cc6170be1016607880588167112c05c81c9076e175c05983cd018e075c0508c7f0aba4fc4028847b0eb61f7497285731e81031e0639006879b112c3f843b7839200947208e4d09a2112c7228acb1c850a0e22580670bc20a0a0e4c0b903920edc9dd83cc8baf40241e8d5ab1ff50f3622583cd00620f4423d834719ba336c807888103de0f146cd8773204a15f43bf924b27e2126494c85b30a4305ec27dc5690cda078c39a86fc87a3335c66c902b0e8640221e6ccc7198a3fc401987431fd50ede720802508f60edc9dd8e50876f13f472241c98392393a1a3c47b0062178413a858509f50bd68cb8a8c857737146f48c5d18b21d0a141c805262507d695f8346817307d443080b9016507d643081c980ea0bc47ff412d9e9e3d4c6588caf0e8502e605c9511018f56ac7fc40b985e23fd2059cfeb2b563fa201ac3e704ca0afa009c865004a0c1c220809f006a05942748013269607542d290bd0aca2ba41ca88fa8027044406381650c520a0c05982a50026358c8c381c91ae205ec9d780b880270a540b2810708fe288427e81f502f6069c096914b148a004c1c4940883eb0a5494c81c90f0636f43d286692aca09fc525855b03ea28f2059c11102ca110417a82bb076e05ec0c4914b1ada02cc2b287ed167a2ba21dbc1c91ac50aee2748165088201b42eb847f09fa2e4c15d8189071e113c2b283ed04650aee0e48db2850705943148d65020e36c414c82a5144207240c481a90506371a0e4c165256a1844127833d2822004c9a140c78bfa05943148da11ac211fc14a81c9054a28840638189035236a4141c5651491031e14a8d9f02ca4a643c187a5018e01fc51e82571b5a19a4ab28a4b0ab607d615d81be818f4a643c087b90f1620c46cf85e506b20a5401b844b281202e41278dad048e194c00681c7265e52ec89080c70d3a1f3a0e4cda11b460f9c0a58a2514424ab41e68520806b027c01a81c92696093c0fa828313ea0be40bf8d87230e35e217cd2b50f2636f2141d34b049e01040b582cf05f230e41db81891b06138c227856517560a0a1dbd2b51af10be614a934b049e18a40bf92b51b66093c1f382a507ad) (ReplayFast.packedGroup 6 0x415c3bc857d225e143437a866b0a2d0126063809f01960a5402480c701f213dc039808900264fdc5c983e703da1aac6b884030296361c05381f91bdd07b69fb862901120a9404f934b049e2e4c044850307ae361a07cc0c700921e1c0f68563009203e49da84890d5604446b88a570fd215a46f740f9818e01243c380f903db027c06340f98196158c23d8771018e01246c3843d01f253545c984350f1637ba07cc0c700820124065856308f61dc46c3815d087a021c127844b1b5a36f417c82131595031e02480cb0112031c27b80252b5603e47af812d83da20da07cc0cb0112031c27b80250e7656ac024812d1f6656ac274899302c2518c0bd92990f021dd490d824f0e9e36f467e80f8825b032c04480c709ee009439d8049025a3f8ca888fd4825b264c0bd92990f021dd4609921a818f01240658089018e04b40128f8108664b740f6cba10ee6001cae4412d8092031c9da848901960a5431480890ac607b471381070fd204b20f6c049019656ac3f78f5e825b3a941908392818f01240658089018e0094ad59080818f0124065856308f61dc40638e3d2b563eca063c12d018e012404480ad03da2e4c172859f02be51747a8947f270a13bc278837526421a049a3869102161acc18c834912ba25041d741ed88f6158c06582950c5202241ac83e702a60a94143810f021104b6065856308f61dc4024812d03da38f465e8cbf1f4a498c0a8905704ce4edc34e858109aa134c3f588710df107b63148089054a18a40658295018e158c23d8049025a2e4c7a8815f00e2112c42c828516ee2a5c5ba846108c605449a38e631ce617cc1e38aca825b11ec2b180cb052a18a4044835907ce054c1459315054a04265ba8a9716ee2dcc06c875d0d4d031e02480cb0f9634fa024c049013e032c0248089018e13dc0968073002604249fb8653052a112c31481111ace041c1048d7d03f20e3c15285611496119c524412d8ca6178414a844b07ce09b48f9932d0f861f040c4818710621dfc40e8605224244a424290c90afe012ca2089cd0b4d04269fb809f2696093c27b86530bc2112c0448503021235f46288c531b6605fc99580f50cb220bc2c1857f09be1384a4d41098c5202241528653052a0f9c8f983d7155a1f02063c049013e032c063810909120a543148089022235ac083847f0df904260638049019610f404f8653052a04243c992991b4e1e1451687c50fb504260bd817f031236049a48de4818f012406586530bc2112c2b1847b0ede17c408484fd018e122404f843d022204b41d58563020e09d2096c1110ac617f413a40c78ede18a404f843d018e28b46be878b071d031e21e8041016e01b46bb8da9064e368c0ae80ad1ea2113c277835d04c208ca024c0cb0ca6178414a844b0112012427b802500662514137839d0c5623843c18583090a43249eb86d914a901260658653052a112c3148089018e0094019826f0f06012415d40c7818e12240658653052a18a4044856308f6084409681ed05060aa413a81071c4a1b2c70f4283976a119c5db42758fe2295a0f6c0cb052a04b423d84fd0ede158c2258e17020e053472d93f12496168c2498485107a208441f412d8196194c2f08295089600cc13787830fde121435f85a30e864fc465a40c78196194c14a844b0c52022410880c7004a00cc13787830093012424285a327e1031e06586530bc20a5422586290112158c23d85f10212031c09682a50bf62eec3368e3a825b194c2f08295089600ccad5826f0f061afc65c8742818f032c0848563042200f40f6815f025a167c17284cf09de1a54063924b0ee64e3c749412d8ca60a543148089054a2164142812c83db032c2b18653052a18a404482a5050e043c096cb7908ce2dda084c4d1065d032e08480cb013e372a065c109013e042409680cb01120c1c6b281ed10e6371a0fcc56527ee0faa0f6c4f700e6022400993f71a0206ae0a5847f006e0ee2065c1090306042409680cb029a027c6b240cb8896178409680cb0212122403392ed013e158c6e381111aca041c0f6412d8bc20424039844b011204b40d584f700264d2c9fb824f1a0209d404f8db103f235ea13ac16b08824fdc2719349015a0b7497f8545104906ae08481ab0212027c084812d089e10f402085e10342112c3148dc50ac617c46bd815d269202b4277835d046644fc130d3470be504b60398089025a098427b8441002607545168d010272027c6bd4261826610f404f8dc71b8a134423d815305063404a028da0825b01cc2258089025a13dc220801303aa28b4680809f1b8e35ec3cc8db0825b04b40d5c47b0307027c6e2412d80ce112c2f0809f1b8e4bb46e241098342112c04483cd035613dc21c8025006604240968f6d08fe052441b8ba107721dec8508007215e210c9f88455253e06942d185df02f61944a068632825b06ac096808909ee009422791b9133a41a2096c089035613dc01291b9021211740848089035613dc01292dd0ef21e94096847f1ed20624959412d811206ac27b802502124b743bc87a504c246e41e691b5030604b2130d0ad248a3daa0c1d0670ac2062492281bb0df63d92096c109011206ac27b8025006604b41dc9044821302240d584f7004a0f3403e81091a1a060c27182610f021dd49d692dd24363f0412786c7214203e42b742618342)) (q (ReplayFast.packedGroup 6 0x2ca024ce5116060a1c5cc804916e9009e3298c77052a112c07a932b0afa20bc3e08e4f2b8a531416282351c8e1bd41f0815f05ca0ebc1a48026818356ac8008ccb199200cc3a1408f8026363c04f80131b1e112c04480b31c8a3fd404787dd028a340417291b9201e3f14806408f80263fd472280890166363c667807d09ee012c38d81088097004c7fa8e452372403a024d13f228e2df2009c0890092031c065807300260304065808f052a031c025844b023a082409540c1819601cc0478295018e012c314808901821224152811d020e11fc523812d813e044208ec09f1ad5032e04780c70112009409695ab00963d64ad58f5d2a223d5a047c0c70092022404780250306004e18380130b2209f456640c1818e022401280490026059494b408f8096032c08e80c1011d047609b81491e71032e06080cb011d0426ac98d008197031c0258049029e052468081f91ecd023e063804b0092112c96e87730efe023c048800703122e847b48f671ed619a40d240c18066031c02580490c520a647aa906508fe05241dc906320ce11342b2935f0181031e06380cb052a012c27b848908f6158c3148089054a2ed404f8111148e041c25a865b0ad235b2063c56308f6032c3b88295009613dc244844b0c520224084817306be2b7c55980c70552289c08385691e790426044804b01960a542b1847b09ee122431482a5176a02842b4811d029a05440f08108823b13dc025847b0c52022415280cb052a122455981790896031c0248563176a119c05080710e2a042408387ef148e3a4c751805f27e2492c11383c882133d6cad58e22819718a404482a5009613dc244847b0196042414c809f022235940838a468213032c04f8db08197012c06584f702a22c12065c04b09ee122423d80cb0c5202241528563176a119c024844b018e15a417f8e7d1ed253fc127830a819711ec024829927760bfa025c049009627d40658109023a060c095817f25321e043dc809f1b6e2bac6e8412b813e360208ec07301121e3a084c04b013e11ec2b1811d0ee20a543148089054a13dc0658049009627d46be8d79028e0f9c21a82531b06042404080f8823b012c065856308f6027c2258d7b042636c2065c04900960224053c597012e27d4221809f009a113c3d9404d815a0574020819f0e424224971812a8097012404480a700960094ad5873b009a3eb439d95ab1f624bdc7d5404d814e02240258025009201c405680cb02be4c84050803d023a13a479b89932aca42f42b292e3034603941898317009a07a41c686b4823b022402480a700960094ad580cb0142057c9908cf70e360472065c0ad011210ec050803d019613a40b0879b25fe118428f40cbab560a5420e907124360f9c0a7862b20ee1dec3bc865100a21f143d2859901960afa08ec03d00e256ac83b856f27e20f2492540cb8ab60fc2025c0a70ac611ec3b880cb009634ac0f0856308f61dc471c844f009238ec2fd935e8097012421d80cb009613dc0538295011201c4056815f2642084401e938503c207b427781cd0eca262c85e859f067a177c0bd819325321e043dc82590c22093463d81c30239096663e80bd27e218ba0f0c5630cb6078424985e5249639aa0f6c44b1cde323c38d8e5f04a22b2ca8c92b483c3112c033922f270d032e02580a70ac611ec3b880492b564e3c0a8903d0ee61de43bf912f253247a40bd84cf2a3a4eec7d7404b814e158c23d877109ee0a5422586290112012c4288177018e032c71c82a501f315a455b40cb8ac611ec3b895ab1af23ea401e87108097012405380b7015a012c10880cb277603e2065c563019503e607c80a7016e02b4025862901120a941088049087601c423d8563052a112c0338e6f071e179412983e702a64c3c26781ed0852042419b862901120a9423d80a7052a0124307860b04b23a4c01e93f100a224ecabc81e100c6177406c875d175d096621d85991d2507b6024843b26363a4a07cc62901120a9405b80a7015a012c23d829508960a0407c843509a239645658e6881f3158c72f838f04ca0f9c0a98108819710d432d81851d09012e23d8295009200cc9c78151207a1dec3b9877920ae1f143bf912f22524a648f4804b02f6133c098833d01964eec1c740cb87ce09aca1382df057d029e0248089042200f4053802501f207b421d82590e3e05b4435819d019609ec172835716024f8c34a83b30696417c33e40cb81964adc3854259889641947dd829902fe1b849d641ed80fa07e4683871b03d907e62b5956483db4194178904281f302240538025042200f402486291a02564c07c82a520ca3e9c95b906720c6159454984c481f3022405380251a02564c024843b20ca0d1c3cd40a788f6158c1088049014e07e40f681510eb6415c07c8fbf0afa13fc68041ed889607b2109c5e50be107e605384f7042201f402481f90e361a04a2e41f9809211ec2258d0102a603e436180c7277639f207cd03d2b264eec83340a788f6158c22580a701f207b671886190be103e623d85630eb6032e7d082f11f4d029e05680a702be032c72b80f9039a262c19e817b0c22399a07cc2111cfa186440240cb88f6012481e93bb0e15029e024847b0ac6112c31480891a02054c0538e570d86031c73e82a5050209642b48b76818f06248b492e70121029e6808153271e) (ReplayFast.packedGroup 6 0x548412142ff80e24e7217cc56108490bce02e941685e310f4adc42df8c4e104400242cb944e058c1c7429588721fb48ca886a84d7159427191d52815006e135801b052a10f498b8d6f1ad635a492a88070926011c4fc95b91ad904be2b48f9e803709ac033810708fe0a540889317091210f422882cb0cc63e7c2ad812f1bd237840a687e9081a16bc92a8807144e37bc6c385430a7e150400d816302620d44324412f887a041c23f812f2b7202240ce8639146104be21e95b9020e11fc21e8f9f006e022416f81890fd20ee45188ddb18b6317c0998a8b24aa115c09783d50b350b7e2ad8de5029a0afc51381631f8d0b2e0838de70ac61fa452b85691bd90afe1f394c6852b027c135c089262e09ac050829505964dc47bd848905be3ddc5fd856324c607e433185f9057d0b7e7bb847b207a3de2165c4891f123dfc2b1926308f607e481e85f91f0a199415fc56917f10a564198e2484d70224050806704d64dc414a883717422b3c3bd8773001a001c3b6877f05764374137882d20f10a56135937108fe041c98b84890532084c6438c890cc6158c2068e3509de56e4210845b0e622b8414a4299a6e2084c3f48e9284d7019c135883717422b3c3bd8773001a001c3b6877f05320aeeadc8421053719942b4873110ce53e40f14299a1e609bc416908484d711fc0839317091209ac1098e95192632442b1840d00ae38ec27795b908420a5622d86650ad21cc44338a5703c61a9457b920484d7084c3f48ea284b310e4135418384aa20b202ad24b00aa0d3c97a861280cf004c033818304b109862b28914845b15941cb4183845a060c033844104c209ae2b28f9e84c309846e4422d80ce09840c1822d02d637241208dc2845b09846b2803708fe08b46e38d7b026a0ee2116c26100ce060c04481651b92370c228845724aa015409795230c25019e0338d3300ce004c1168e8284cf10e40b688bf0d1221aa120c267048102ce21c845109d2058405689931e6e42f412181a3069a0c5c2b580b284cf11444054265947228c42548a328183159421c845100e2030212ec1071a51060e033801303063a0c0098259813e37320c1c06704b2060c12e826180ce027c12c425d80ce096421e8dc31b9249547cf88070926011c4fc85691b8d0966699822d8de239e2109c6af1d21082e72d937100e908260098dea83db509467541e18dee3f1a0d7c45b06b5019e03381af2166004c85b9371214106be0338dca81830eec059c4e900e22b4c8264067802603040d08067087202cc95b81af215a42d484f844f0aca09749f8863d08d106be0098873041502ce0608067002606bc85a845108720684044909f1f7e4fc427482330c7a069405990ad159e3daa0d7c0c100ce4c5c00990a301825444033c01300ce04dc9d68779225e4c44376909a80cf0784853801303da074c2b1938f08f6017403387791f7e42b40d78f6a83db43440f686ed03f3054435d41e183c24dc40f681d300263ee484d8563271e11ec02e80670ef2082c7b281afa25e13bc2cf81ae83db426c0a2904083c3004c8558563271e11ec02e90b50eb61de48da820b1f8644bc423806709de556c7b781878b3e34020a2c47b236904ae208886f277104768bf807882134f0c2d040f5820e35ca060c073042102ce22681a52589019e0a88563020e20dc23e82eb0ef21e9489781c1037620a4286831b0d1a061c8e6404b82fe1bbc3d187fe809344c4a0b40278ac619fa009c013004e2194024804b2b563ffc43283d125ee3fe2025c013004e01248049007089a4a8c80640498026009c43280490096019c0f7902519aa33443744067852a112c9f885a32b5607bc3bd8843090a4002025c013004e1b9c43240499b1e30ec61f8d9b0dd207ba013c049013e01240258443004e13dc009844b0c52019c0448d8f0222357c14a847d01664a5c13e8133054a36342f28489148e2dd41298d9129aa1f7426b87d7098e08b2059c0131b1e012c2258d8b1b1a2b2c268808fa776365a025c04b013e0122025c62901120a9401384f70026363c6cd8d5f052a194c23e8489176e19b46cc4049804e004c04480b30096023c06080491c92492c72780c78cd208d4365901901ee549a060c08f009618a404482a5002602cc01384f70896019c7a18e451fea055c23e85e505321224559817902e64bb4805900712aa10ec22783c304f6333c03e803f277e4f6474682352019023e0258013011202cc6c780491a59012e3148089054a004c01384f700960a540608e151ca211f43298489176e19b47274027804e027c01380c713ea023c009844b011236346c880a7041a1f72063c027013e009c21e808f0026366c6c68653265611ec41788692b8a28b46c84027811e13dc009844b011202cc01380491a5a390c23d80c70fba083472382e51f8a393a063c0131a5a022405980c71c9d032e226805110b9031e63a8c770e36391c1298e490b2208d433485dd0d9a01449258a930d9615cc249855b020a070c26688550f7e203a024c013110256ac6c6847b03de0f143bb8ff90afa2034226924b1ffe4d7c2498669046a1b2c2ad923f0bb9009e3148089054a004c0598045011e0a5427b844b018239446968e4316061784329847b00920b9401387dd09ae456c78c857d03864bf472740278026023c04480c11ca22c0c7218d2d004e))) (q (q (ReplayFast.packedGroup 6 0x62402c869321263a2a02cd0c3031a084a026c03b00b22e4c00d804500ce0224087809f1bde01342b0818908b2361a087c03b00b22e4c033810f1bde1b6c69f429b8e4e0bcc74b422d972608b43a78e90821f0a6c01d8b9300ce043c98b822d1d2e437483d805d0f390a6e01d8b9308a2019c9b8810f04c34c5c11685630b0e43ca116d0e91d3e15840c4818d8a5e45f490d40598036011401d80670112016421e809f009a08b412b828f031a09847cf82590ab604bc1c781231b0509866ee8189089202443c087951b9e53246bf4259887a0224026822d04ae06341208f9f02d6156c6f28dd123963602116cd791b7236cc0f9c17f0db906366f6828f0bc606346c2404d8a060574026842a8167413c1368d3480b3084401d806700b202cc116872703e6505c02e90788477505c02e838e845b11449259371092607cc849908483e739bc3498e68816702cc347924b1a2602cc347924b05a6016400d804500760224176822d046a0a1ca8a40b380b207cc83b845100360224059899d045b00ec7358fd321b61b8c83741f380b24dc498b907e80b3006c022803b00ce0a3c02c8563025e0e3c37b81f324c63a4a0f9c05126e21564751412f851e062422484d1012249343c040c187ce1bdc0a98a9d15561d5c550405980ce4c5c060937100b1030610980050892439a02cce91000a1124869403b80760bc412c80c109ee00ec00d8169008210f4043824f013e28b4033805908f604bc11d824103e504be6bc8d83069635da02cc169008210f4043809f145a02240568129033e1c842789089237a0ca497182a112ba0e348f79347090e074435b805921964344097828f1b7504be5918bb3034e2ae2060c01b007601040b4809f059e0304116843d025e379a060c0c104b300ec00d8169013e378410fc2411be5030601d801b02d2010421e8087049e027c03380c1043e09046bf823b9b6a178c1478ddd031b112426e94010319087e060803b003605a421e8a2d00ce027c020843d010e093c6c281f39bda36ec03a844909ba1972060c03b003605a4020843d010e027c5168089015a03040cf84f10e4242248de832925c625741c691ef268e121c0e886b700b2432c6f3403b8112028401d8067043e07cc11d82590cc6158c228926308f607e49c783430dea40f47ea85f90ef63f4413787c504c109662b183431fa508ee01d81f302a2087c00d803d0ac613dc04480ad02be4c849c2823b0cc60964277898b0b3e42f40bd81930bb6174c9038ceb020a047212cc01b0076087c0f9815f01124c8411d866302a213dc2ed82a70ba60a1403c8aa700ba498c0fc85f921b908ee056815f270a01c40a8803d0ac613dc044822f09de262c2cf90bd02f6174c142823b023a2a8408284670bb633aa117c47b207a436a0f9c21f007607cc1058e3502764c44408877f222e56e4a968421000e0a6a105ce3502764c444528e9283e7006c01e803b09ee11440448071015a057c990938504b2198c10584ef1316167c85e81930bb6481c173831903e616c411785ef0691082e12c86630036057c0449321043e00ec27b847b0bb60a9c749820b1cd63a5c1a5d3130a461fda153c2350b56167ca2e945b0d5a164c2ee42599d2a087e01d856309ee006c033808926e2073c10f8259054e3f8c1a1c47b0eb50a9e0a8826f00f21dec3e2845124c607e437a85f90cca0986adc87310ad23e4a12cc4512496124c01d821f2126022400d84f7039e4dc42b18fdf009613043ad421f8112006c01d84f7039e4dc4033821f1c763244754813b02fe492c24c805708a22a7c9b8805108f64c4440888150efe445c3fc952d2626001c03a808b11fe15a414683190ac613dc23d8e71051e2ed4824866529e5087e044801b007613dc0e7924b09264dc42b182691c76135c751844913f214e4003881f0f2a54b20e7c05708a22a7c92580ad02be4c849c28231054e0c640cc898a8077022405081cf007643b49b890d68077006c01d8e970112006c060821f04b209847ea421f8112006c060816d0872087c7f18261a56e43720e7c06704c2073c1a1821324461dcc3bd876d04de3f3c046930320ed0d1e95b8fce8687073c130806704264dc413792230ef61dcc7ed876d011a4c0c83f41cf84c2006c0338089015a057c9909385068613bc4c5859f217a064c1a390d50cc6176c9098319240e15cc2d8822f039e0d2659f85d8868f4fc4364859a8687057c056938501124c841538e9121a611240029076854f00f49f8924b0d9216dc24b849d063213c485e4261803610e40b6803b04c2087c21c855b1f3e158486d426188a2267400d803b054e098400d8089018200ec7e94261826e3a5201dc089018205b401e93f1249601449b886c90b6a098401d819d069e0a1442c92e5005a4ca446b42a780360a9c0b68439043e006c04480c102da11444ce8089033a4ca42b58a76854f0224060816d007a4fc492593710d9216d4130803b054e0d0a01dc43910d612540d2803b0d110d0e0b68089033a4ca41428a6e84c305b41728695034a00ec13340c188a213a4ac280b304c2030219bc7c3058504a60ae80ad07320e24072812928e10cbe37b9262864f2a745718a6e86430ff440982fa846300f40858231251251b20e5c051015a00f427881cb0e41087e271821e861728d459581b114ed090e237846d22be) (ReplayFast.packedGroup 6 0x421a097c089014202c408580ad02be4e1401e808926423d4403880590036019c009812f08f21a049a3827509de0a9485e859f06320a142e985f3041e1d9413c861508c60ab42b181510e522dda156d0f1236a3a8213cca9715020bbc568427588f2004c8a6924b03e2436409ed03d21bd04be058803d02be02b403880590036019c044945d01da005409781cd071a0e4415285d3026a016c030857323f21d9423182ab07de06d43838b72826b2a7454b806105622a02097c0b102be016400d801301120b3c35c84cf09e243ec92581f1025a05440fc847b24c64edc2ff90e4825b004c86c40b180b2006c00980b1018604b47c193b91e7e158c0bf84d7027616240dd809f01e904b6009801b00b202c40618107025a027c0848089091211fc07d8081147e04bc5238205146205fc6c4412f86b2019c009828f055a0abc5288a5907161d2c527864f14bd04b602c80b1025a030a084c14d026a3f72061c01b00ce004c0618f8327723e347148f3f04de15da061c01b002604f40b980670112041c06180bb01f712245c240bb827a05cc05080bb05521224130847f221203dc2b485530e8e0dc2061c08900ce006c009813d02e6041c050819d031a0b3c50e8a7700b60184154846108ce0b7c2058ac7018502c602c801b00ce004c038812f016210f40b187650212027c07a81111ae611fc04482a5144e291c0a687068163006c033801301f602c402c801b00ce004c044827504f10bb6878826f1d4109d61538107091211fc51383a307360e2c1cf8a5d149a293c51f86fd055e0dac13a87e10ac621d48664279803601640588067020e0224244847f14a21bf415a82750ac61c1a058c01b00ce004c07d801300ce006c02c812f0222022415480b109de113c038848908fe017c02d806104f20bb44c283350ab6158c2aa855121e23a8439a80f70e9a044c877857d067619b4196433588fe0b4a176c11100c21224044801b00ce0aa4009942506760b4c2ad856306e215343b4866d21dd0b4e169856904532ed41588b5a81630cd488480b104510986244847f15662b641588061150d04be02c801b00ce004c1308163013e03d408882ed1f063e347c3812f1ec10bb604482a5002637ac0a687e90c462882130c01b00b2098403342df8026437c3f490d884c3004c13082a7020e004c167847f05be1f3c95742df802643dc75390eb05be421a169cb53175e2f8c159846717c90b3e2b0856321d50a9e217814d1d4109860098f831f1a38a47c3826f05e5030e0f585bf031210bc75340598872030c0b780590112030c087801b00ce027c009819d031a022415280130ad6098459085611be1098600983da83e3004c74c40c38112006c061810f04c2004c0c6819d02da10e438b856b0a3e109c050899d1d5607c47f28137098e29da130c16d087201620f8c013031a05b421c87170ad64ea428f8427133a3f9409b8a1d14ee45342b0924b21b505ae75385610ad62caa095cb8d096e2e4207dcf61277238a40028f8c8187006c00980c31d5a3e34087864d1fcd030e00d80670026043c0f880fb00ce006c009810702d60984153826f106e00bc3bd87730eee1db43bf878d018605fc095886d14c6024420b8479056a4e7a061c02f04de004c38b92c308f2030c00693031f690a9e227801b0537004c139c99d1d550986009801b043e0966567864d1fc1087e009816b020e38fc1e98ea683e3006c033801301f6043c00d80670026041c0b581f1089e087c41b87790f4a09060dc817f045b26747f2421f802605ac0838e3f02fe06e43d187a10f2a1dfc8c0872e83e305ac0c681b90f461e843ba86e51c7e470c753418d82fe06247f0416b829204d471f410f8872174207dd3b91c5200147b040598e2e21aa026c041015a0f2c0ae920c8077054c2b1810708fa0afa01cc47b0071006e02682f1009a00ec00d806701120164050810f0842107c026803b08a2006c01e816b02861994398856924be46fc594864701f646dc84a918901d505ae01d804d021e10e420f86650e6215a492f93d3234e03fc920410fab72013202cc059021e56e4050842305164c5401e93f1249601449b895910d9216dc24c846308ca030418c810d00c64a3c19c85d50b521daa087d5b90142108c9f8924b00a2564436485b7093223fc18c80c18e6e108420f842308a20bbc23183d927a5016621c95b8809b013401d801b00ce016404f80c1071e37bc6d4826d105637946ee816b048237b2060c059013e00ec00d80670ac206240608b9308b2361c6f0815d043d03060c4856100b2027c01d801b00ce02240608dcf0d2611646ed81d51afd03062b0804d00b2027c00d80410076114403380c1021e1a4c12c410f9ba2368c23d931314021fda060c189011205ac0ea82411baa11646c24059809a0844033803b05164c5402c80c121ba00ec00d806701120a6c116810f033a09ca060c03b00b22e4c033931508a24dc4130405980ce00ec145931500b20a9c0c6838f07ce3a4c0a780790ef61de43f387a521a6158c37b80c103e24f9c1c184cf02f655c20c6c56103120b3c179818d21710b3e74886931d090a9e02c806700760a2c98a845100360224087819d04e6267486d42738ac206242b58b18821f10e4228879a80b3019c01d931508a2492c9b8931700b20e3c873815304e5016624993710ac2)) (q (ReplayFast.packedGroup 6 0x5ec2b486168163004c055874f09de113c03c877b0ef21db43f387a501620f9c07c817b0332064c0de855b0ac6436448a8d231e2a032a07cc01328960cf490c83830dee420a058c013218e07e42c290bf219e1b2c82840ab9d5a3a8474785630dee09b40a9945702a60f9c40c881b0fce1e9c1c1885b27cd0236046874f015643c47c68b930ac6505c8be837c815705540bc852500f21dec3bc87e70f4a02ac05885631f06033608380fa81630f9c0aa837d238e3e0c0bd86f7297a1d82055d0c71eea158c0838fc7145502367568ea11d1e00ec714405f80b2113c00a84390f36004c00a801b00ce016402f874f09de113c046899d1f150236227842d010e0f9c03c87790f4a159408381b902f6154414a842d00f21de43d28107037205eca058ba1014647140b84087933a433a02fc44f04e5016600a801b00ce004c02c805f0e9e09c4043808d21e20bcc87b408d80260b3c03c87790f4a44bc8e3818921d611ecaad4087802608ec863405f9d5a02347504059803e00540448059007a02b40b08993126e1bcc0728a8b01fa4a0c11e806280b3006c00980ab002a006c033801300b21d3c216808700f2041c3bc8f751f0e1e942ab4059802a006c03380131c523a3c753810702960f9c248948c803f005400d806700260224082805909ee158c02f80b1019a3ab45c995410e9e007ca0b40cd8a4a02b42b184f7020a03343a78271282e04743bc817b0f4a262c0e082a501b20f9c7e3847b00c208a2066c5631d1e054c23d82be8163005400d8067002602c40468eac8163158c27b80150036019c009874f282e0bcc3bc838f0f4a0f9c13881c0811b3a3c3498ea680bf158c27b80150036019c04482a90b962b5c0bc8061036d016608280150036019c009808900b2042c02d8ea105da431c13883e700f21de43d281c10372156c167817b089e185a02dc43909d2058479b8937217a214c4354059802a006c033801301120aa42e5805902f205541308f8280b3019c00a85cb0112006c1548071002610e402f805b00c201642278765034a177c3288287011a1d3c2168135019a02c44ce90f8816301e43bd87770fe61fe430186050afa1bd496187d103fa0d8c05840cd80e247e409340b19eea463c828408d80263ab474783e704da1ca45b9405980ce00542e581050036004c044866700b20234055c56121be544487a408d802a006c033874f010f004c216811d00f206243bc8f87071e1e941be405980263a3c75383e7031205aa00ac01b00ce004c04480590162021c00a8169013e0a941048563009605fc09d808d033a36fc14780f8811b0224152801307b629c2025c0131b11005604380b100b2006c0338013011204a400a80a1011a158c08680ab0096033412a826f2119033626b84c109d902ae2b1803d00263f9c137941705e61de47f087a5019a05ec7eb8cc3198200f49f880510156018c10a910309f63f92066c569002633047eb81bd24964fc402883e1093212540318215019a3f92086c01300ce006c02c80b1010e005404480a1011a158c0948c9b193238fc0bf80b5021a3a642b48a35007a4fc402880ab00c6085488184c1099613ec597914516750436009801b1d32004c00d806700b202c40438015011202840468129016a15a464c803d24964fc40288499092a018c0cd8215079e3aac066c66d0e0902d60098e3f1d4e470c4088204802b006c02c8087002602c40338089002a02840cf81bf021a042c030805f020a004c09481cd03d60364066820f0f4606ec0e0817f07c2330471f847b24c615a47f282290dea26dc33680b50ecd083e009877513b24b74102d3111c7d07ae0308105002602240f5817f1fce38fc13794170ef21e940e083e1054a06da0f5c1bb14ee29b43d184670eea29e415c82b3057a505c9f48e3e839b04a475082ed1fba05fc08e419f8162019c04480a10216005400d8059010e004c102819b079e067c0dfc563011b43c475082ed1fba4e4c3bd87730eda02349819082833f05ec0308105002604a40dd81b70f4603643ba82d308f643c49118ea0825304a409d81511c7d04a6aa68ea0802b02240508013003601641678087031a04140338015026606ec3d08129025f0a3c83e8707210e113450041298f421dfc3d187750122022c22480011fc243acad68ea6802b0184058803d0026006c02c82cf010e0634044819d020a019c1528129025e0f8400a81bf0d2a1e8c925877521b23a6438787f5162d04be0f58467055504a600d806701120a940098059059e021c0c6819d0162093c142820f05ca2c8434a8467163e07ac259875d164d021e0588059015a057c097843d0082021c09480e5071a1c842d24129816204bc020815f087a021c7a8807100b2006c09481cd0eca0e342f9934723dd04a6033812f087a02c40af8a2d013e46f4194908901120104043812900360a947a8805900260b3c0cf873925c613c4a38838d072a47bc0db827507b609e213acb4504e909e659081a7176109d62338762836f16fc2338adb156e0ac4544412f81120284058812f28fe02240af80ad00b2006c0338013007a039c0728479054a0a142e98275039a0e1c0db8615055a05443948a3d03622dca0dbca1f153a06dc2b48aa084eb006c0338089054a004c167820f152e28f45bb81b116e61d7434d420f80260a3c394870705e6) (q (ReplayFast.packedGroup 6 0x1c00b805d002a017c02e801500260224043813304e20544990805521b1021e00a805d0066004c044808702be4c8402a90d908f6175c86f4055807a01c492593f102820152043c033218e0e3c23d85d680cf1c6c972405f807a01c40098c9b193207c4747924b27e2015638d83c8800f017400b8007006f4eec00a40078026001c7c18e2908e63e1a003c013054e11fc01b83b91d4e43ac9c78ba10ef61dcc006800721621db43bf8183210d005e02e8071002a0224274805506b2017c03380ad02c2264c01e90bd089e016c54592e3062603f4072928503d2005c1ff40678026113422781f1029e3df4017801308fe0ee486f405f80aa0d642748015087e017403882330bbe1e6c9dd801300be3a9c7c39087174220dc12f800d000e1dec3b9876d0efe20b4858405f802611240d58e291ec23dbc019825f202d0156274805d00e20054009808900aa10a402f80ad02c23cdc4c9803d217a1134227893725c60c4c07e80e503d242fc1c6862480bf004c226844f03e2437c0098acf1ef901562748015087e01c404482330bd601540b08f3713261e6c08d929d2642559424183b51ee6459c18b924b04d624da02ac05d002a004c02a85652aca4d7c8674055802a0174009808900be019c1c7816700aa437a033c4e9087e01c411985df002611245678f6f1ec20a3c12a80332245017e02e801301123a3c0f8816700a9017602e8067002a17a421d807108a208cc27484f1099e06b404480a700be027c04380c31bb9021e0a985630bd210ec03884510466133c0c4809080bf005404f8de50ac2062404387a10ace35aa02ec067002a17a421d807108a208cc26781ad00be054c058805d23ba34ea061c4571bd9017600a81ad0bd210ec03884510466133c033805f02a6477400a80b11d264dc475140018312158c81e805d010e4d143d08001094a27e2058c1530312158c048d1e9010e204202fc067002a17a421d807108a208cc27484cf035a017c6f285610312021c3b98d39029e4b7202fc015035a17a421d807108a208cc26784e900ce024486981ad0bd210ec0388451046613a402f4091802a15840c48213029e021c3b992dc810f112432f877f1012024429e828d0e460ada033c0150112019c0538211010e019c00a85e9087601c4228823309d213c427981ad011202c41c7815f039e4c84055822f1d2502c60438067002a17a421d807108a208cc0d680b1018611cc74240c389d2133c2288a010396204409991e8816300542f4843b00e2114411984e909e213cc0d6808902be073c99080ab045e3a52055c5e908a2197c9cd843b232e5672043c21100ce00542f4843b00e2114411984e9035a0224043838f039e434a043c067002a17a421d807108a208cc2748087015642e49b890c2815711240c480150bd210ec0388451046613a404481cf1d2241dc1478255243a0242043c0671a0200542f4843b00e2114411984e90112073c84d4067810e02ac0338111002a17a421d807108a208cc27481ad091202c4083814d0fd211f416540b1810e019c00a85e9087601c4228823309e213cc32f939b1866359c13f82f51add02ae0438067002a17a421d807108a208cc27480891ba217a421d807108a208cc27484f109e6197c9cd827f2b2e0bd46f340878422019e00a85e9087601c4228823309d2133c0d6809f003e019c04391ed1c45021e2b1862705323a8a033c7e900ce387c5fd903c80cf11449b8924b0926424c712401f803e434c02fd37121cd007e00f8f7726e23dfa00fc01f0292084a00fc107089206242b0924513761e840008809077214e40c28bfa8037429473d8acf1ecd005600980670036005400f805f015602c41f380870412158c0618fe70d624d62061c56300260c846c440b18026027c6ec40ab803e10f400a80b102ba02ac22782768157021c03380ab00be006c00982091bee004c3498df08163021c00d80131ae6006c04380131bee02ac033801b00be021c009803b1bd5017e00f80150036019c00980870162017c061934b049e03e604482a507ce36246df828f07ad030e033801b010e02c400a805f07ce004c07a80131bee36240bf813903721e8c3a48dbe8163021c00f843d002a006c033801301120594058886b0a0603d4088805f07ce03e40618a2481f31d540d240b1810e007c00a801b00ce004c04481d501ea044405583e70162030e0a58d7281630594512814323ee15ac3098825145628a43a984af145d02ae0098087003600546ec4087813e007e044801f0141017e0098dd8803f005400d80670026007c02f8087015602c48788fe70ac605fc37787a305f502c603380130036005400f805f010e1d3c05583e7018600f40bb8851011201e43bd87790f8a1e9405885631fba43640bf8051064e06e4163828b020a1b2c0c540b180260bec1978fdc8157431c7e685630685021e0098ead1d4238fc74785630641017e00f80150036019c02f844f01561d3c043814f07ce113c05884c7029e01e43bc87a5089e004c17d822c816301e43bc87a500260902043c013010d02ae227829a80bf007c00a801b00ce004c0c6805f0e9e02341f3814f239e01e2046cfcd256e0e3a02fc0131c7e3a3c0f98ea680b3004c10f8e28803f005400d80670026007c02c844f00be0234055874f04e202c48788b930ac6505c3bc87a5238e) (ReplayFast.packedGroup 6 0x2242b5805d00aa49a4030873f0e020adc57080af0542008c187869680c349a42b58451087617a403682330082197c144942d010201842e192e501221cac27a80af08da1c84ac1811481230b8c3b140618c8e192c25d872b0436085c057802c80ab114421d85e900da08cc342865f00aa4b2c13e873f0511017600a8451087617a402c806d0466017422b847124a9017600a8001004201642b58451087617a403682330082197c044805700ba218ca1680810e7e1c0415b80af05424224390405d800e0054228843b0bd201640368233000200842b58685008202240ce865f2736139c13e823f05121d5c3a8873f056e0f74150846d08e2422431c82650982132c59940598422008604f802080ab114421d85e900da08cc32f868509ce4b2c39f942c804300dc00a93170112001c0ce802110a205dc000803d0876197c2f480551f3e4dc42ad805910c618743a8870d0bba0e9c03080e880b3001c0bb88510112067400a8451087617a4000857d0b1e01640bf88a70466017473b90d303f23a4a02ec105098203a439080d314e501660038e350162016202ac5e90cbe10ec2288055007a56c49cd809102fe229c119868525961cac39984f5015e11b4ac180ed0192484c168861c80ab00f4925834f0d2a08c4a18926b093a17342754021802a4c5c0448007033a114421d865f0bd2000402a8133014e15f40108f9f26e2156c38a91a3049e0e940588e9100b205fc08e810515764dc401e93e1094201741198a7f015e0c9437582fc80bb23ac25388e68043005402a9317000200f402e8020814f10ec32f85e910c60ea430e40919c6a08bc7e74021802a114421d865f0bd2000400387152346187413d857d29da139c05882331f9e3a440108a7f21ce041417c405d8876197c2f4924b27e216d438a91a30c3a0e9413d94ed27c2555c2ce405586b20224003819d262e005421d865f0bd217d4009805526e21c5430e857d01623a4402c817f026e29e453e865501b619ba02cc3471fb1015600a9317000201540448007033a0054228843b0cbe17a438a91a30c3a09ec2be84e7016208cc7e794231d21015601e843b0cbe17a492593f10d2a16d417482e50e2a167430e404b8ab613e2000c0070002017402a8013009635cc00985471bd5015602a805902de001c000805d0026017e6e68dd91b7e094c07c405d813e016600a93bb0002001c009805900ba3cfc95b8f8680bb000400380590026096202ac001000e004c02a809f022203d402e805f021235ca02fc489019a0244513405d8036005202ac001000e0054009801b00aa158c7ee8ea10c9a3e0a02ac0150002001c02a801b06be004c044805d00be041c06680bb215610347e1405f9f060d0c79f405d802638fc71485471d4101560038001002a004c044819d031a006c1af848914e611fc048401b8cd610ec389856b0a3e015499f4001802a4eec00a8001000e006c07285e90876114403682330cbe02fa00dc089002a000402f8451013e044402e8489000e06742f4843b00da08cc32f907501f6029ca168ac9003613d423880fd143a29d42558a7281fb06246ee40a7802a000402f845100ba41d407d85e90cbe029c27c874513d503ee000809f000e051a053c57d011200540008451013e044402e8489000e06742f4843b00da08cc26784c309f205fc0c4855b1fb20e3c0ac8f3c80bf0054000800700be029c072d07502e9029e02f84890112001c0ce80150bd210ec228800100da08cc32f9297013e139c0888863285a09fc0a380a680bf00542f4843b08a2000403682330cbe017c05fc50f01020a2202fc05d0029007e45e84b31195000600a93bb01120004050401b88a2197c2f48a930b5e1cfc3234001802a02fc38086f500be006c0448007033a4c5c244835f02e610ec32f8f9f26e21d443ab873f056e0d4c000801f0bba08d45f684c302fe062413492631fb1007e2c8861b24fe0d92000d317071e000426890b88003001c98b835f002a0e3c00f80011d0902fe00a85e90876197c30e801b00be1644140828880bf0224003819d262e12241af8173002a114421d85e900be1bd405f80c9046622e4453905d02fe498c32140c98e02114432f85e90d0a13d4238924b25961cfc27c40bf8112001c0ce835f02e60444053d3290986287453987510ea612f4185405f8112001c98b80150876197c2f482890c3a029c0fb858d03ce017c05f80a080bf0224003819d06be05cc02f40bf88a208cc0618b31093e1cac27a8475005a0dd42de80be8187492c08093f08037022400a843b0cbe17a41db871504f618742be80a701424c5c9b880b1003641dc00f8e91051e104420b80c920a502c600381f90415029e0448007033a4c5c1af8173002a114421d85e909ce08cc02fd329114d017621d837f0e2615ac02ac51f0a3a4e84236848c800f001c00a8089014e0174009805f022203d402a848901120a946df8dcd29ea0a3c523409188f63e0a02ac05d00be0154003801508860bfc2b583ec80bf027c003c089000e028202ac0131bc5005e274807104660ed408d400780ba004c00b8007089a113c0f8812d08f604f2003c0152776001c01e801700ba015402f8087829e004c167803325ba1dcc3bc87a5010e11ec2eb90b121be01440978558810f42ac2ab90ea80bf004c1678ea103e23a9c2c38e8280ab))))) (q (q (q (ReplayFast.packedGroup 6 0x16c07981331836009405d85611dcd02ee13780ba81e7027c37a8717004a000404f8133021203cc1f3874f0176195c78040f3800238145c9874f01f9016e21c851f0a361c0c38b86f50872166431480fb0212016c07981a90366042c8fb935317de294c29693ef17d1042e5968a370e824fbc5a0852d166d03ce5f5874123ee050ca71853680b700041f381b5034e06c47028b3914ca3adc0ce80f300b504260008dfd1102042207dc7170dea2bbc07d8add0002042c6fe83e71c09042e3a785610213000477380fd8bc2540207dc74123ee14c458440f781b603a432884390ad611a404f85990ca6009407ac0011e4203b638980ec81d3036c04e80e881db10a421393df049e1402074c0011e1a26742268f0681cb000478340db800201dc06d809d1e11036e6e2807781b60394076809d00023bec07a803f0ca6027c7048ee1006601dc32b877b0eee03a43f9876d00ce1e34789912110aa0b5c172800d1d760524ad240f5813a027c00086530bc23bc470492910ef61fcca3c40e980020f9c77040e581b603b404e800101ca3ca433580010c523bec15285e505222de404f8e091dc210dc09f87c31de209ec3f140e5813a000407286511e5210ec2cc8f1a81cb027c04e80010ab63ca470485691dc2039401f803d1de23aec0a4911b1df503960008f25088e3c9c7708e090066019432880e501d2164411a8efb077e17642f2829127aa10dc78985a30ee61e8c41e852f0fae14d431d40e98002382477892910ef61db419140e580023c947708ebb0292024478d8ecd01624fc492580710791036e074800101ea354c69c856901b6376c02993ab069e36dc00080e524361dec3b68d531b2a01bc90588551b4e00340e18ba1005a01146b540f5800203dc6a98453013634e407a8653263a37a207bc65101ea03a469c40f581ea37a407b8da726b61dec3b681e481ef03dc6db40f98cda1b4c2ee40f781ea37a407692230ef61fcc39291210d3a1db43e281d30522195c1959373058650540e386df06c208944d887b081eb00046a980ed01ea36dc14882c50f861dd404d921b1a7103d607b80f51ba209ec33587152782379a07bc0011aa6369c6db85e50522026c09f8d3881eb0f9c6ca40ed800203b404e809f080e3822076c0e901ca34e2074c0010136354a072c2551b6d036e1488db6817f0cfc05f40d3860e2192066c251152d032634585f31159031e6c685e52475030e2448b74817f1edc12440bb80f2444c39240b5a4464e3424240b1818e492a057c4390a3102ae3298dc8814f000479840918ac24b749238773101212d4a42408d89ae4772045c77d00bd02260bd9046810f05341b6879126210216146860881072004033c2910ca61fcc3e2876d22420b0c42a857d157d000e14891bb000649ca030c47b0a25017e9c781ee80bb0304228873110be219a02cc151045501560af9320809b06bc02680850105012e2099496808f012c3ad403787ce1bdc1c1402b8afa1802011c5b100550076a6582030465004e0ab847d2ae648da004c8071be500164718f9e8003004c00080051b3a000400980050046000400e8013000a40b423d8009006640444409027206a01449f88a930ab60d0c3ee80370e12400a01bccdf19c240b431393b71e9a09c403385728013000400980051b3a004c00080050012008e04f8e528013000400980051b3a000400e8013000a40b423d9035206e404444081ef236a1d343bd87731fe615f4813876d0d96492c9f880f70b66400c3bf8cdf19c20a3c291930320620024290808a800f198c22885af0812191c8f18548800b0004002809f000e17a432f80891b32364c010c4510b29001e002809f000236340038005013e10f400080211b2636646c78807008e2c34adc8d96804300046cd4007800a027c00e80011b29001604480a1000a008421d85e908a20074000802308f600dc9af93710ab61d6c3ee80710466133c27984f1000e22049db8cd302b602ac8094037804610ec32f85e908a20224806888103de0f1481187790afa1664897861d0ab61bd43ad850d0a0a1f740998f49099e073c1aa4023a0524dc480f40218002393c69680010041001604480a10002008c02a93711ff200049b89025200e2b540f780050ef61dcc224876d0efe00dc8104055a06640347ff888103de00143bd877308921db43bf902f006f4c0c00482ba804700047278021a6e2392200ec01300024c5c00e809f1b39007600e801300024c5c4399034803b004c00093171ca640c48088881089210e401981ef0ee61dfc8139003051e4a3489187dd0bbe0bfa00ac07109d208ca003d007000300dc00a80070002008402c82110042001c02a801d002a001c0008021007a004c011866908761134477805124960d3c951805d00be021c046405f8e2a089c30e92e50d7901760098129016a3a82011c01d002a001c010802315260152011c015003a001c00080210112067405085910cd200f42308013031a0224152805511de4b942e28023018501560f880130c62437a00ec01d00020054003802100b1007604480a1000200f40098021000e02240ce818d21c6113492593f1003a0a9402a810080b3027c00989f500bd01560d0875911b5008e47b81a111b60acc46a4021802a13e42b4801509f20054228843b0bd20164036823300020104010865f000e) (ReplayFast.packedGroup 6 0x79c1f3812f0296073c13582d901f6059410783790259006e04f812f0236072c03f807702de006a03fc11b0056027c21e8629029a021c107812d29aa058c14881cf054a033201ac4f700e6034a015c09f0462049c096802b04fe01ac2f290c50f761efc3d481cb03ce00d42be81df025e4eec0a08447291248ec107809700ed00d614881cb0056431489987c104fe079c01a822300fe020413e843d00da2b240f3810903ca19a49dd85d90bba07cc0a085ad25ca1b4422694890d220404107824303ad00ae13e81ce804b009404f8231033a0664329819301fa10f404f85e103ce073c0a986f707ce09b4ae2804311ba20bc41a8839025a050489987e50f8e0a44227832b070a0b0416e81c305ae088c097802b040106760cc80fd013e079c10795c5105e0dec0964199832603f421e809f03320674516820f010e04ba0cec09f039d066621e809f29aa073a0c9c09f0395046e04f823081fb027c039886501b60c1ca8881f2804b027c1189187025900860fb81b5249606d40c981b90042067c0d98653004a19b40db4025889a0094117811b01fa23bc23d81b70b5a08d412c8563033206cc0c981b903560a941488282833344fc82481db0bb9064e0c981b6804306640dc85e90cbe00840db4199836e06cc3148025045e046c334859103560a9423d8291036a08d430686cd04b2158c0fb924b0d9602c42499049020a0efc5a58283099a07f415e880f02a6501a012c025036d008601081f68327064c0da4025836a13dc01281b903274dc40fb411b83ee046c0da400b8016274208dc11b032606dc22688ef0b5e06e4012825f08fa06e40d984fd033e09640cc93bb0339066612f81b9063a06aa0c9c1b70236066422688ef0b5e06cc0dc81a3033a13440c941a3889a06cc08d88ef0b5e06e40cc847b04b2158c2b78217292606ac13c8818833300940dc9371036d064e2238acb035504568248698817b06fc933815880bb02f40e292dd0ef61fcc08a91ad044e448402e81a6822b02f408a843908c611940e280130afa10f4050803f08ca0174152818b040604a43ac865303fe2af20c5c43d014200fc231897308ca107c20d823501f252ac0c581e30aa21cd44948cea831706640f6405d88ca108402e4115887a10e42318465038a004c96e877b006610ec142828901821204a5f40c18872030408b91b4818310f405084630842107c20d81eb03a6073432991ad00ea04542be8731018219842d8833301f308dc07c401382ce05a48d684810912158c00985f917f102f60e292dd0ef61db42328463087610e421e8421083e108c20d815f00aa5474056955f217a0cf4050859f007a4e141428aa7034625cc0c9921305ce0c642648a97017a070c3de8aa5270218b40c541a3807a42f435c81a308f20bdc8da81c3270207520e2c033087210f420f815102ae08a402c82652abe05a419e82632ada1dec3b69381038a04342cf80a0851f09bc13181708513089c40181cc850312d48248c1084f31db486242779b8251a213ac06f06ed09ce018941e83ff09bc03c877b0eda4c040e187f3223e4fb42be81fe80030004424427180023cba135c001095909a600083f484cb0004a9940dd8002037208bc001022d09860008ca884bf00046fc4259800237f2128c0011ab109260008d5a84830004766418f8002063a11fc0011e4108f60008f0e84770004773423180023532117c0011c1108b60008ec08457000475e422980023aba113c0011d69087e0008f22843700047634217800237ea109c0011da908460008ec8841f00046a2420b80023b2a104c0011da108160008ece8407000478641fd800238120fbc0011c0d07d60008eb883e700046a841f180023c6a0f7c001194907ae0008eec83d300046a941e78002353a0f2c001186107560008eea83a7000464e41cf800235220e6c0011d61072e0008d46837f000476d41b9800238420dbc0011c1906d60008d268367000470141b180023b4a0d7c0011e4d06ae0008e008353000475f41a780023b0a0cfc0011c1d06760008e0a831b0004788418b80023c0a0c4c0011dd106160008f2a8307000478b417f80023b720bac0011dc105c60008ef882d7000477f416980023b620b3c0011d6505860008f1c82b30004785415580023b8a0a3c0011df9050e0008f2c828300046aa413d80023c7a09cc0011dbd04d60008f34825f00046a1412d8002352a094c0011e65049e0008d56824b0004772411b800237fa08ac0011ded04360008ed6821700047804109800230ba07ec00118e103ee0e98a9905aa556493f945881eb00345d040f388fa1eb201bc26d02a600dc3f387e5103220d491a40ed832e4bba05dd03f097e1304535405b817613dc21c8469013e016c076802480b713dc07b80e90ad6016a05dc001087206942cc8f1c80b710e42348427013e069402d80f301760094000843908d2109c05781a5013e111402d81330b3218a403280f50bc209bc03c877b0ee61fcc42191210d7e1a7455484d909ba136c07d89e1182214cc1fd9211183a18cc14992710ada2f7465181f481f7149c2f0843908d2111435f8427015e16640d284d909ba136c295852907f6484431982930ada03ec4f08b3681f70674092816702c247dc3b585c90b822f345ed82c903e903d621c859901ea11a205dc001087211a421381a5013e)) (q (ReplayFast.packedGroup 6 0x35ba04dcc6718c6010432985e1011e1494301809b0f9202fc03c877b10861db46dd8657018e446c42a83e9038e089404487af104e4f5a04dc0410ca61784302812701220d64047811927ca35bc37281490ef61db46dd80978cae031c88d937310aa0fa41f19443038e4d541124091811e01046ea83e7029e01e43bd87c51bea4b1c6dd40898cae0f8c1f482910bca0954a3a8635082210543bd87730eda445c12288552826003443e811f02fa1f52020c0071be619b4003808f034a37a40208df71b96009469f82510ac6017c8f683430ef6378420884171b0e210c02994370782168c146863b0e4615a457d40818ad201f602195b8808301040038251009b45746f04041800e37ca01dc56100fd00a62ae87cc800f001c0148dba800f4eec026807f008200d40148007007637d43ce877325b637b201dc04d00fe01f401d8041006a09ec03580251a8234ec69a85e509a2111c0a9930e8077013403f803b004a34bc6d380411b5e001c3ce877325b64eec6d4407da776013403f8041006a00a40128df500fa1bd404092631a7502062f2804d00fe010401a806b0abe11ec4e3407d8cd6013403f8041006a00a4012861f0afa01f40fc8d3a80fb00943208d3c809b19ac2b58080807700a46dd803b009a010401a800700fa446c6fa407d82a201fa026c1270cd610ec04b4017804a0084047814d002e34a2024c15100921422020c02900fe00e40208029007501060e49317099e47b46f3403b804a34f201cc025014100a601280290072457405040398052010401280a1286e16b42d993ab0d1e01fc01c8a930ab619a401d8007009a05ec38e868726a601f401a8151271e0d0c3bc80bf0f4a44bc0ca93e7037a1b4c1f087630dea1c548ab838e80fb4bdc014404d869e1a3c2ad921f25f20a8c24e867929fa02fc1a1856b006901060148569152500e60148a930ad20094014802122ba35049d5849300fe00ac549855b089a34ec4ce8d39007211ec22380250bbe10c40348d311a5601ac18e92ed26324b846944039a2ba4eac21d931b0a9611c454a921e805300e42b4802880770c5c1828311062a1a0c362951b0d46164411c4029807215ac014807f1bba376c26891ec807319a40404029804a34da00bc025026604ec4208d2a800f0094699807f002e35ec3e493ad0ef244bc01480391aca08c403f80251a66005c6bd93ad0ee610ec229806f000e08cc2ef81c91b9a519c6e3807d189e0ed499d403980fe009469980170c9a35ea003c07f004a34cc00b8d7b275a1de489787c9000e371c2718029a6223712003c43100fe009469980171af61f2404884471b8637240038dcc802f01fc0128d33002e37140a8938f0ef244bc01484cf23d100a6118807f004a34cc00b8dc51b62114c0e48dcd0c82371c0148d650ad203b2014c2311b6201fc0128d33002e37140e48dcd0c82371c0cb843b08a601bc11985df271e1de43d287770f1a1dec3b68151006631246268038802f0094699823100fe114c21d807d189e005c6b28149106e1de43d280411b8e02241188511007608c46e194370052487a01dc43b0462114c03e8c4f002e3594274807f004a00ec6994041887608c4229807d189e005c6b284e900fe009469981970aca502cab291c5007704c40518ba080730464083847d0ac62e7406281bb0382028c00680a506360ef4098818f067a1e7c12682970fa9009604d82310136009403f80cd03d200e4107813b007604bc41182f1028100ee04d807f019a07a401c820f0276158c21e801b04a211ec98888150ff24c4c0e78a2d03ce048c0964039813610f406681e90036094401d94d5025a00e40e7403b813603340f4801b04a201fc01281e704da054c1f386f7007604bc020815d009a02b40a0917b13de0c7a066c09b262e0092063c255052210dc19b40c38dea18fa012c0c3004a0922061c01b04a102fe05f8d2b0136083a05fcd7b156a4b743bc912f0ef6210c61a8c37041e36145578d8108f6415ca34926323ba1a746bf8411082e134c26a915d286e36242d180bf1b0e15fc2fc80b5107618cc149887b288102fe6c28aaf1b022ad496e8779225e11eca3493bb1b05025e2b5891c8087108402140959bda19cc6f340818876247400d80a080ff021c21d80811b3a072c229866b013611a4696856b00fe3652043c0811b3a023c0438d9a811f02046ce81cb013634b403f8d9510e63662045c45309de065c2584081839636648ae8d9280ff01fc040808f1b35020622380651b1e017c3be80c680ff01fc04040878396026c6968453010236544ce8d988103365c6c784470bc20194045923a80ff366433681cb08a650ac0d28d95039630f421080330ad2363c329805f111e1dec6c887f3233e36646c58d93286e4eac07785b3092a126437f8d8d07c2195a03bd4172262455a036c2550215010e3988094806b036c6f5401b80361144221806d0bd208cc01a809f000e07ca01ac09f024d006e00d809f049100ae036806f0041006e08d802b013e10f4036801b13ea165c9a58077041e079c31482a5025a0a44129820d067e111400e8b708037027c0e5802b013e006c0f3811b006a04bc03b84810c520a94096829104a6030a01ac035023600ac04f801b03ce0f9c097814b0cd201fc02193c1282204b437a820f0bca0a4412980be80ff046c015809f0036) (ReplayFast.packedGroup 6 0x475c3bc912f0ef61fcc0ab803b000a01fca3e8ddd000a371c630800f006e4574a1b8df10b46194c0448724807700ac007801d006e001403f951f0ef244bc6f3947d1bd900ae0038087000a35b400e8d6b09a247b4007401da62e007421c800f006e114c00a8005000e00ac6e58def1b7a37dc6b882910bca486c09f87731b5a519c022806b1b0d00ae229899d1b7637d4055800f003a005403f8dc91ade195c1f380171ba90076007802f006e001498b807f029201ec3bd876d003a371c6f88db901ea215200ec00f006e01fc05b8111000e00940158561020e0072015c00f006e489405f401d8ad6043c06b400f800a009469d800f00a634e42b5802a801f00940038d3f1a6634c412b80051a76114c0378015001e014c69c843900d634ac03e82871a6a0cfc00e856b00762e2203ec025002a014c00b8d3880d736ac3cd4053804a34dc035802500a6201c69e406b800a009469d84d1000e34fc6988d331a8207ec2d194371a6d003e01280071a7e34cc00780451a5e461c6a08d3d100e34da034c0050ef61dcc3f989d11b8e57141c74029800a009401a8df11bb23504268815b006600a2015c0251a5201fc00a8111020e158423f8a56802f15ac9d44015802a07cc229806b133a377a00ac007010e113400b8005002a050402993ab08d600aa00ac015002e1134035899d1be900ae24e80ff01310056226806b002a26740934015802a111c040800500d2178432992230ef61dcc4219467286e4eac05f85a30d1e11ac24e802b0c6d01a600a84470102113403482910bca10dc41e943729c201ac21c865106dd01a60038dbc802b009469b8015103a009400b8d41000a34ec22380071a7e178461580210102519c69594372756168c235849d090a00ae1818313010900560038087004a34dc0128479000e34fc04080171a8213f469780051a76158422385e1004201ac00a84832756011400280251a7630ac61680210056124c1a7849d00d224ec1819498802b0094003878900d610e40108453002e11e42e78d2904ba298c695807d002901ae00b8035010211e40028007004a01ac6fb8df11a8209bc339808680d7005c01a8007004a01ac69f808f000a001c0358def002e00d40128d3f006611e42eb406b891201ac23c8017006a001c0418087000a009469d92670f6a2042041c06b0102194c23c84fd002e00d4002803304de022c447807b1b520e3c3bd804505ca019c6dc406b802e00d40028007004a1224035808f1a7501ae2238017006a13442f08479010213f4012807f02a2054c6978d35008a0b94698806b04ae020a040c01708f2001400380251b8e34cc6e58dcd010200d4045808f82a2021a045c4d1088e178403280332476274420c877d0fee01ec2ff8404810300146e380171b9a111c0038dcb004a34cc019807f01021f2405f84dd0ebe36c2040c081087208c42298015002e001c6e1807d80fa4eaa040c231000a264c0c8926b0f2d005e01c807f002e00dc23c8005262e02548ae8ddd0ce6376a021cdc922ba370a020c07f000a001c6f786731bd100de003803708ee36f201bc00704c609546e54017804a34f4012802122ba34da002c0250086001469c84390aca005c7cf8d3c802f023c0128043000a34e469980411a82194c6988257002e4b0c37a94bb10721f1ca6187171a69005e01280431a66350469882910082095c00b86530042023c0028d39087209d42ef8c2b185a00dca7780451a56520469a816d04ce0b9443585710af2080437a8223019e181201bc0250086001c01080051a7210e413a803709c61594015844f0102153c39680c9091902060038025008600840028d39087209d403ed153006f19d4aa24017804a010c69980411a5e35048c38d30800b00940218d3d000a020401280430042010401b86f71a6a01f49f28d2b011e158c0489493102a1fe40458569002e13dc3368aef01c64c4c5e7898f05023062040c0250086023c2b180910ad2001404040918982022e23d80250086008402080370dee34d403e93e51a561bd404785690ac6005ca49881b0f4e07040dd83e102f600140458091010302045fc4091a37a15a401280430042036406f83af15de1994151921f1a6d022e53280818cda34f203ec08f0ad2158c02184f7004a34a4088825d08fa122452b4037811e15a42b18043002e13dc0128021006e34a4088825d00fa11f4534933714ae11ac2454037804a010c699808f006e0f9c69a8563002e00849f28d2b09ae142440c87f3011635043328080811700940218d330082194ca684037811e15a42b18043002e00946998041000e024404580b3006e0a1c5504091811e158c0218017004a34a412e847d2929022e04785630086005c02080251a6600849f28d2b09ae142440c87f329a200162b48043004a34cc02086531a8234f40028d36806f023c2b184f7004a010c6998021008205e40bb808b006e194c6a0407d82e6044412e8a2a806f00940218d330042010404793e52ac234d419e803680870104247807d089e00942b4866d133a11a40508043243600d43bc912f011e0544020847b0ac607e41b3808f08f6158c9888bf915de02fc24480d9022a4cda044c0790ef61db442187c52986025c42a81c7011101f62b481270122199403e40919b9237d4048808f0082049c04d88390efa4e4c3728d8527ca))) (q (q (ReplayFast.packedGroup 6 0x31fc3bb87790056058440687a52496124c0aa81070ac62e840e091ed24c60df417584cd001a1354310896103ba52ba01bc005006e06bc0018039a6e207c201bc005000d00d6147806d047900c60ab8010800b0014092899d089a04e2016d3710271005e137806c800b00140fa844d002d00160019317000900ae1388142805308249b8820a804b15ac336805a800b001421c856b0cda166402d821e800b10e404f8021029204f49f892dd0eee1e34002836d2af20bfc104402381d2063200fc021003b027c0014017933a06a2007c56301e5002698b856b00b604a2002c005009e086400785730022002400ac073024a08240d78345011900260078011009e08642b98009000a0c3418081250412080c9d687790f4a15ac00b83f903060f9c3678be7028600549614011813e0082007c005001e11fc0d4400f803a002400283010626003c36a8015262e19e433b92c30b721274925400faa76007427b80110012001400f8057001e119c05d80f70251003e226924b042a013c031803f013e008421c831506261664011849d09ca02bc007851a8047113496184e30fda003e05c8133001d007e00e84392a76004400480050626007c42b84a11386069434588ad0c7a16e200fc56b003b54ec0028215009e027c0318021007e06bc0d4937f0eee1fe463f923302864eec06e4011842a54ec0089242802b1aa436a4009802a0024a9d4015842a027c0108301000a570c1868309062a0c4c675803f007a122400a91b70ad6298200ac4790626492c935829502664eec007c0dd20ad00260048215009e027c010800504320c341898573007a066c031941b01b20344211800f002a492c8a681a528161cf44354015a36e007c09281371fa5003e1898175000e09042db8137236e007a004c215009e027c0108005043a086427b84890ae600f402c806328360364068801f11624fbc02b87590405001600285b30271001610a809f004216cc10c821d004600140048007001719b40054009862616cc8db8215043a086402784f702a2122401e800900c6171c06c801f01a1002601e806301b2034445481a1118e0acc45840058012027c01085b300090026336804f04320024a9d821d042a008c0038439001e11a48d880d52429003e10c821d042a008c2b580068013086410e82150046001c2d9831310e61284004800b843e15ac02d40098b8e119c42b400781b60612002c47b02a2158c10a8219009e081c0f7926325ba0d0c0fc87770ef2082c3c687a50ae654ec0fa8ba1020e03140528a3b037607040ec85ec800700e40028007001e019401b803500fe054403c87730006371c6e589d10085000e0048035001e01fc1978003006a003c03f8151001201a403580288007002401a800f0056000c03f8151006e01e43b9877b00ca0054003802528ba057c142800b0abe01dc5508467154e17dc2fc801d13a236fc6d780310075007600780350056000c03f8151006e01e400a945d001601dc0048025000e0a140af855f1542119c55385f90ef6007401893391b6a45746dd401d80ea45746d2400b806a003c03f8151006e01e43bd80051b72014c6d44009806a003c015800300fe054400a80071b7a0024a2e8dad223637dc0268df2801300d4015800300fe00140038def0abe36f40078151006e01e43bc87a50ef61db4056806f17260f9c8e3817b0082024c00e802d0386002442a8df68013001c02080930012002a00ec02b000e2e4c01a800f000a37bc02280611b59002e012800717260104049802b000601fc01a800f02a200dc03c87790f4a00146f7855f038204143bd87e7015a007400a80e701d60b5c1c0833d202a13c400592870205002e14e829f001601fc01a800f02a200dc03c87790f4a00140038def0abe0704012828718d64b44a6f84a3066204aa020c007243e3782005c40f18ad000e01a800528d6003c24d8037000e000c6dc8db11b7a35e402080870abe06049c986730dde0da408e8773103e445c00594650c9e12ac29d4041800e000c6de80051b7200d4a35800f006e1bdc03f855f0091000e00780350936007401b8453000e009402082870096372c6c38b93067e000c6fb866507e605dc54d404b8082003c01a849b00d200a401b8007006601ec3bd87730eda445c035804b017e021a035cdcf22ba3752034c00f006a00dc032803300d201ea014c01d005101060078035093601fc05f8041000a371c01a800f296e1e72029c0051b8e001c6f7800f0062200a020c07f017e0d6401a800528d6003c24d802b006e01bc00380250abe0604020828500a61e7433980490ef61dcc3bc83690dea1a7c3b691170f4a028c00682cd015204840de833d06820f841d683b105c2038433d806b2602091c63686f90bce38ca035c3e1051a0ad415882ab08ce2d22029c007006a003c6e58da10bc609cc3b9922d088e010e0218dcc808301fc05f800f006a126c0158015000e011417280411b96014c3b98033283d014e01a807f0abe02fc007802b003a00540129117257a028c2dd8105248d01062af879d0ee61de488b87a50d8100d600e803500a6379a01dc7f322421eac6d7402b803a003c01b8007005637a46b88481008100ae015801d006a00ec029d15d1bb500ae015800f006e00140ab92370ef244bc029938b1b71014e015800f090200dc91b87770f1a) (ReplayFast.packedGroup 5 0x24000843b0ad619ac2cc40098002006c09e821f004a0282000c0090002000c101802326e20392004c00f262e0044001800f002610e42b585990016002200bc03d003100260048013803e005c019806508720014328856b0cda029c0a1812924461784223877311c2519c3eb86f50412133c1104011801e113c4ce800f00064c5c227856509c62454002803d003e005c0198439014e04a491185e10ca61dec47087f30dea448409e92c310d614542be80dd00a24fc4241816d28720e82007c0030002003c0d74001803e00040088013028a0432009c00100220a3c27b81bf08f6000c09c8051002609940bf92dd0a16049432988070311004e001813924960144002804509ee0b94009805925ba1dec092880702d2019c0c44013800a0b94022815f0b3e13bc34a4011847600060198151006a01ec0008779225e054405384f7000a158c23d91e903f2556c00a8003099e03742cf8182800300cc0a884f7000a01ec3bc912f000209a411e8171262247a405e80270006039410884cf030e15ba000c00300e600041438005007a0544019807b0ef244bc2b181f924c645a4008810b047e2e4c028855926e20a4409a40118bf207843368ba280030544019807b0ef244bc3bd876d06b2000400181f924c64c440d8821b0052084c2fc80968003000c002805502be00440a8803300f61dec3b684f7000a11ec8ee905b099e557c2cf833d00024dcc0ea4011800a00f40a884f704c2477411f84cf089a492c24b90bd1e29003626784d109ae08cc0388204800b000c0068005035e0034002800f8072001a006c00d00260492006c0030022004c0d48107000600740158525005e003c10484ef005e041c00782090ac611f49bf82eb0c4e1dec3bb8779082e1db43c687a5225e2e740e081bb0a1a028c00680a5077a0c6c0bd83730d4204c40c7833d0f3e05ac8d5824b04b60b6a00ec1510021004e009802b277608fc001801d004200ac01b91ad0afa03e42408013277608ec2b480052496122424c8563020e044c52b40138cda00740108037000600c4015848120b6113c2b48469235a15f49bf8779225e1dcc88b80130eee1e34078802d04de0014244803b02e6158c56f403b8056113c2b484690bea0074010805d03160a2c0608b9a805b00ac0f5818b0421004e001802d005600dc00e8021090200140c481bf1102194c3368569054a004c2448718806f089c001809f004207d49b881a727e2168c114815123da104401b822d016a0a440b34037a6e2069c04f80210162073488d81668057000c0088003006e00ac11584d123da08a2015c037000a045c0158c7f02b100ae0ab91ad25ba)) (q (ReplayFast.packedGroup 3 0x17a4228801b004210ec4ce95b903e204e400691ec800b000400d8021001200140f8803308f604e49dd827702c10016004800b000600049dd801b0042001c152800f000a06240df815502d2191402f4005a7e216b42d9800500a221dc00093bb24961a3c2268a9f1526156c334801b004210ec0a8938f0ef61de43b687a5225e00440e181d10c1a08d4365875d0e8a1d4400b810507ee18740dd824f0bbe05ec1ef833d049645a40a34011a4960d3c0288001000a00f4226801b004210ec35e800d01861872007d3f10b6601440028001003600842be859126ee15cc02c86ba8017000c000801b0042001406580148013) (q (ReplayFast.packedGroup 1 0x6c010800902a20492004c0070002001423d8009041206b40a1801b004200cc2eb40098002006c0238020800f001c000857b0009001e000813d000a) (ReplayFast.packedGroup 0 0x3013a001c0028001262e06ba000c0070002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32029 : (runProg 6 (evenMask 217) (s32029,get4 s32029 0) p32029).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 12] [58] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [58] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [58] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 46] [58] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 51] [24] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 51] [58] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [58] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [58] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6241 := (m.poolC false [12, 20] [24] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6281 := (m.poolC false [12, 53] [24] 0 0 (by decide))
  have Z6283 := (m.poolC false [12, 53] [58] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6297 := (m.poolC false [15, 20] [24] 0 0 (by decide))
  have Z6299 := (m.poolC false [15, 20] [58] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [58] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6327 := (m.poolC false [15, 45] [58] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 45] [58] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h34 h36 h38 h44 h72 h80 h85 h88 h98 h104 h108 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u36 Z1818 36)
  have u35 := (R u44 (R u36 (R u34 Z1820 34) 36) 44)
  have u40 := (R u44 (R u36 (R u34 Z1829 34) 36) 44)
  have u52 := (R u44 (R u36 (R u34 Z1832 34) 36) 44)
  have u4 := (R u44 (R u36 (R u34 Z1833 34) 36) 44)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have good : Claims4 f s32029 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3661,(R (R Z7420 u80 80) u85 85),(R u1 Z3 1)⟩,⟨Z933,Z4690,Z933,Z933⟩,⟨(R u36 (R u34 Z1726 34) 36),Z5808,(R u36 (R u34 Z1726 34) 36),(R u36 (R u34 Z1726 34) 36)⟩,⟨(R Z2774 u38 38),(R Z6888 u85 85),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u72 Z287 72),Z3886,(R Z7620 u85 85),(R u72 Z287 72)⟩,⟨(R (R Z1142 u85 85) u88 88),Z5073,(R (R Z1142 u85 85) u88 88),(R (R Z1142 u85 85) u88 88)⟩,⟨(R u34 Z2135 34),(R Z6054 u88 88),(R u34 Z2135 34),(R u34 Z2135 34)⟩,⟨(R u121 Z2937 121),(R Z6979 u88 88),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u91 Z558 91),Z4250,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1380 91),Z5184,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2345,(R Z6450 u88 88),Z2345,Z2345⟩,⟨(R u128 Z3186 128),(R Z7104 u85 85),(R u128 Z3186 128),(R u128 Z3186 128)⟩⟩,⟨⟨Z728,Z4464,Z728,Z728⟩,⟨Z1521,Z5432,Z1521,Z1521⟩,⟨(R u34 Z2551 34),(R Z6773 u4 4),(R u34 Z2551 34),(R u34 Z2551 34)⟩,⟨Z3384,Z7280,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3756,(R (R Z7456 u35 35) u80 80),(R u65 Z28 65)⟩,⟨Z985,Z4907,Z985,Z985⟩,⟨(R u101 Z1892 101),Z5866,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2802,Z6911,Z2802,Z2802⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),Z4110,(R (R Z7657 u35 35) u88 88),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨(R (R Z1195 u85 85) u88 88),Z5095,(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R Z2221 u108 108),(R Z6122 u88 88),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u57 Z2953 57),Z7025,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z642,Z4304,Z642,Z642⟩,⟨(R u27 Z1399 27),Z5228,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2380,(R Z6660 u52 52),Z2380,Z2380⟩,⟨Z3209,(R Z7142 u35 35),Z3209,Z3209⟩⟩,⟨⟨(R Z774 u80 80),Z4526,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1541,Z5480,Z1541,Z1541⟩,⟨(R Z2593 u98 98),(R (R Z6794 u4 4) u88 88),(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨Z3469,(R Z7308 u88 88),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3823,(R (R Z7503 u35 35) u88 88),(R u65 Z66 65)⟩,⟨(R Z1041 u88 88),Z4959,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u101 Z1940 101),(R Z5973 u4 4),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2841,(R Z6932 u80 80),Z2841,Z2841⟩⟩,⟨⟨Z480,Z4164,Z7718,Z480⟩,⟨Z1223,Z5113,Z1223,Z1223⟩,⟨(R u44 (R u36 Z2238 36) 44),Z6286,(R u44 (R u36 Z2238 36) 44),(R u44 (R u36 Z2238 36) 44)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7050,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z678,Z4354,Z678,Z678⟩,⟨Z1467,Z5309,Z1467,Z1467⟩,⟨Z2414,(R Z6729 u4 4),Z2414,Z2414⟩,⟨(R u128 Z3294 128),(R (R Z7189 u80 80) u85 85),(R u128 Z3294 128),(R u128 Z3294 128)⟩⟩,⟨⟨(R Z803 u8 8),Z4608,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u27 Z1564 27),Z5584,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2674,(R (R Z6818 u4 4) u88 88),Z2674,Z2674⟩,⟨Z3545,(R Z7340 u88 88),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u72 Z184 72),Z3861,(R (R Z7567 u85 85) u88 88),(R u72 Z184 72)⟩,⟨Z1104,Z5029,Z1104,Z1104⟩,⟨(R u104 (R u72 Z2046 72) 104),(R Z6011 u4 4),(R u104 (R u72 Z2046 72) 104),(R u104 (R u72 Z2046 72) 104)⟩,⟨(R u128 Z2890 128),(R Z6955 u52 52),(R u128 Z2890 128),(R u128 Z2890 128)⟩⟩,⟨⟨Z502,Z4206,(R (R Z7791 u35 35) u52 52),Z502⟩,⟨Z1345,Z5159,Z1345,Z1345⟩,⟨(R u37 Z2296 37),(R Z6344 u80 80),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u57 Z3117 57),(R Z7076 u80 80),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z704,Z4406,Z704,Z704⟩,⟨Z1504,Z5387,Z1504,Z1504⟩,⟨(R u44 Z2442 44),(R Z6750 u4 4),(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨(R u128 Z3311 128),(R Z7225 u85 85),(R u128 Z3311 128),(R u128 Z3311 128)⟩⟩,⟨⟨Z910,Z4650,Z910,Z910⟩,⟨Z1606,Z5705,Z1606,Z1606⟩,⟨(R u37 Z2703 37),(R (R Z6853 u4 4) u35 35),(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3596,Z7390,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3668,(R (R Z7428 u80 80) u88 88),(R u1 Z10 1)⟩,⟨(R u27 Z941 27),Z4704,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R Z1812 u100 100),Z5813,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2781,Z6895,Z2781,Z2781⟩⟩,⟨⟨Z300,Z4064,(R (R Z7627 u52 52) u85 85),Z300⟩,⟨(R Z1146 u85 85),Z5081,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R (R Z2165 u98 98) u108 108),(R Z6068 u35 35),(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨(R u121 Z2941 121),Z6987,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u44 Z584 44),Z4258,(R u44 Z584 44),(R u44 Z584 44)⟩,⟨(R u91 Z1384 91),Z5189,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2353 u38 38),(R (R Z6478 u52 52) u88 88),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3193,(R Z7112 u88 88),Z3193,Z3193⟩⟩,⟨⟨Z733,Z4480,Z733,Z733⟩,⟨Z1528,Z5447,Z1528,Z1528⟩,⟨Z2568,(R Z6777 u4 4),Z2568,Z2568⟩,⟨Z3412,(R Z7287 u52 52),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3786,(R (R Z7475 u52 52) u80 80),(R u65 Z32 65)⟩,⟨(R (R Z1015 u4 4) u52 52),Z4913,(R (R Z1015 u4 4) u52 52),(R (R Z1015 u4 4) u52 52)⟩,⟨(R u101 Z1896 101),Z5872,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2806,Z6915,Z2806,Z2806⟩⟩,⟨⟨(R u1 Z424 1),Z4126,(R Z7675 u88 88),(R u1 Z424 1)⟩,⟨(R Z1199 u88 88),Z5099,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u44 Z2226 44),Z6160,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 Z2973 121),(R Z7031 u52 52),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z665,Z4318,Z665,Z665⟩,⟨(R u27 Z1404 27),Z5233,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2385,(R Z6714 u4 4),Z2385,Z2385⟩,⟨(R Z3234 u64 64),Z7160,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z781,Z4536,Z781,Z781⟩,⟨Z1546,Z5497,Z1546,Z1546⟩,⟨(R (R Z2619 u35 35) u52 52),(R Z6801 u4 4),(R (R Z2619 u35 35) u52 52),(R (R Z2619 u35 35) u52 52)⟩,⟨Z3491,(R Z7321 u85 85),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3828,(R Z7509 u88 88),(R u1 Z99 1)⟩,⟨Z1066,Z4972,Z1066,Z1066⟩,⟨(R u37 Z1973 37),(R (R Z5981 u4 4) u88 88),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2854,(R (R Z6937 u35 35) u80 80),Z2854,Z2854⟩⟩,⟨⟨Z484,Z4176,(R Z7723 u52 52),Z484⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5123,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u44 Z2242 44),(R (R Z6297 u80 80) u85 85),(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7056 u88 88),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z682,Z4364,Z682,Z682⟩,⟨Z1476,Z5323,Z1476,Z1476⟩,⟨Z2420,(R Z6734 u4 4),Z2420,Z2420⟩,⟨(R u128 Z3298 128),(R (R Z7198 u52 52) u80 80),(R u128 Z3298 128),(R u128 Z3298 128)⟩⟩,⟨⟨(R u1 Z849 1),Z4616,(R u1 Z849 1),(R u1 Z849 1)⟩,⟨(R u27 Z1572 27),Z5606,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2680,(R (R (R Z6825 u4 4) u52 52) u88 88),Z2680,Z2680⟩,⟨Z3563,(R Z7349 u52 52),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3868,(R (R (R Z7574 u52 52) u85 85) u88 88),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1108,Z5040,Z1108,Z1108⟩,⟨(R u104 (R Z2058 u100 100) 104),(R (R Z6016 u4 4) u52 52),(R u104 (R Z2058 u100 100) 104),(R u104 (R Z2058 u100 100) 104)⟩,⟨(R u104 Z2897 104),(R Z6960 u85 85),(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨Z508,Z4220,Z7834,Z508⟩,⟨Z1352,Z5165,Z1352,Z1352⟩,⟨(R u101 Z2311 101),(R Z6385 u52 52),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z3138 121),(R Z7080 u80 80),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z714,Z4416,Z714,Z714⟩,⟨Z1508,Z5401,Z1508,Z1508⟩,⟨(R u128 (R u104 Z2469 104) 128),(R (R Z6755 u4 4) u35 35),(R u128 (R u104 Z2469 104) 128),(R u128 (R u104 Z2469 104) 128)⟩,⟨(R u128 Z3315 128),(R Z7233 u88 88),(R u128 Z3315 128),(R u128 Z3315 128)⟩⟩,⟨⟨Z918,Z4664,Z918,Z918⟩,⟨Z1623,Z5728,Z1623,Z1623⟩,⟨(R u101 Z2729 101),(R Z6871 u4 4),(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3604,(R (R Z7398 u80 80) u85 85),Z3604,Z3604⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3742,(R (R Z7432 u80 80) u88 88),(R u65 Z20 65)⟩,⟨(R u91 Z967 91),Z4720,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 Z1879 37),Z5819,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2788,Z6899,Z2788,Z2788⟩⟩,⟨⟨(R Z324 u8 8),Z4088,(R Z7637 u88 88),(R Z324 u8 8)⟩,⟨Z1152,Z5085,Z1152,Z1152⟩,⟨(R (R Z2169 u98 98) u108 108),(R Z6086 u52 52),(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨(R u121 Z2945 121),(R Z7003 u35 35),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4280,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u91 Z1389 91),Z5194,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2367,(R Z6577 u35 35),Z2367,Z2367⟩,⟨(R u128 Z3197 128),(R Z7116 u88 88),(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩,⟨⟨Z761,Z4492,Z761,Z761⟩,⟨Z1533,Z5461,Z1533,Z1533⟩,⟨Z2580,(R (R Z6782 u4 4) u80 80),Z2580,Z2580⟩,⟨Z3420,(R (R Z7295 u80 80) u88 88),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3811,(R Z7481 u80 80),(R u1 Z41 1)⟩,⟨Z1029,Z4928,Z1029,Z1029⟩,⟨(R u101 Z1901 101),(R Z5960 u4 4),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2824,(R Z6920 u88 88),Z2824,Z2824⟩⟩,⟨⟨(R u65 Z443 65),Z4134,(R Z7680 u88 88),(R u65 Z443 65)⟩,⟨Z1206,Z5104,Z1206,Z1206⟩,⟨(R u44 Z2230 44),Z6179,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 Z2977 121),Z7039,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z670,Z4334,Z670,Z670⟩,⟨(R u91 Z1424 91),Z5281,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2392,(R (R Z6718 u4 4) u85 85),Z2392,Z2392⟩,⟨(R u128 Z3245 128),(R Z7167 u52 52),(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨Z789,Z4546,Z789,Z789⟩,⟨Z1550,Z5535,Z1550,Z1550⟩,⟨Z2627,(R (R (R Z6806 u4 4) u85 85) u88 88),Z2627,Z2627⟩,⟨Z3509,(R (R Z7328 u52 52) u85 85),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3833,Z7520,(R u65 Z118 65)⟩,⟨Z1096,Z5003,Z1096,Z1096⟩,⟨(R u104 (R u101 Z1987 101) 104),(R Z5985 u4 4),(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,⟨Z2859,(R Z6943 u80 80),Z2859,Z2859⟩⟩,⟨⟨Z489,Z4184,Z7730,Z489⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5132,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u37 Z2278 37),(R (R Z6313 u35 35) u80 80),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u128 Z3089 128),(R Z7064 u52 52),(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩,⟨⟨Z686,Z4376,Z686,Z686⟩,⟨(R Z1495 u85 85),Z5354,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2430,(R (R Z6739 u4 4) u35 35),Z2430,Z2430⟩,⟨(R u128 Z3302 128),(R Z7211 u52 52),(R u128 Z3302 128),(R u128 Z3302 128)⟩⟩,⟨⟨(R Z878 u85 85),Z4626,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u91 Z1586 91),Z5661,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2688,(R Z6833 u4 4),Z2688,Z2688⟩,⟨Z3570,(R Z7365 u35 35),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3876,(R Z7582 u85 85),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1112,Z5059,Z1112,Z1112⟩,⟨(R u121 Z2102 121),Z6030,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z2929 57),(R (R Z6967 u52 52) u85 85),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u91 Z541 91),Z4228,Z7840,(R u91 Z541 91)⟩,⟨Z1356,Z5175,Z1356,Z1356⟩,⟨(R u101 Z2320 101),(R (R Z6402 u85 85) u88 88),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z3150 121),Z7089,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R Z718 u80 80),Z4436,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1512,Z5419,Z1512,Z1512⟩,⟨(R u121 Z2519 121),(R Z6761 u4 4),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3341,Z7242,Z3341,Z3341⟩⟩,⟨⟨Z924,Z4672,Z924,Z924⟩,⟨(R Z1631 u64 64),Z5789,(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨(R u101 Z2740 101),(R Z6876 u4 4),(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3616,(R Z7408 u80 80),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3747,(R (R Z7440 u52 52) u80 80),(R u65 Z24 65)⟩,⟨(R u91 Z977 91),Z4730,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R (R u37 (R Z1888 u33 33) 37) u38 38),Z5847,(R (R u37 (R Z1888 u33 33) 37) u38 38),(R (R u37 (R Z1888 u33 33) 37) u38 38)⟩,⟨Z2796,(R Z6904 u85 85),Z2796,Z2796⟩⟩,⟨⟨Z352,Z4096,(R Z7641 u88 88),Z352⟩,⟨Z1164,Z5089,Z1164,Z1164⟩,⟨Z2214,Z6094,Z2214,Z2214⟩,⟨(R u57 Z2949 57),(R Z7007 u35 35),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z618,Z4290,Z618,Z618⟩,⟨(R u91 Z1393 91),Z5215,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2376,(R (R Z6588 u35 35) u52 52),Z2376,Z2376⟩,⟨Z3201,Z7125,Z3201,Z3201⟩⟩,⟨⟨Z766,Z4508,Z766,Z766⟩,⟨Z1537,Z5476,Z1537,Z1537⟩,⟨Z2589,(R (R (R Z6789 u4 4) u52 52) u80 80),Z2589,Z2589⟩,⟨Z3446,(R (R Z7303 u52 52) u80 80),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3817,(R (R Z7489 u85 85) u88 88),(R u34 (R u1 Z45 1) 34)⟩,⟨(R Z1036 u88 88),Z4934,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u104 (R u101 Z1933 101) 104),(R Z5968 u4 4),(R u104 (R u101 Z1933 101) 104),(R u104 (R u101 Z1933 101) 104)⟩,⟨Z2830,Z6927,Z2830,Z2830⟩⟩,⟨⟨Z471,Z4154,(R Z7699 u35 35),Z471⟩,⟨Z1214,Z5109,Z1214,Z1214⟩,⟨(R u44 (R u36 Z2234 36) 44),(R Z6241 u85 85),(R u44 (R u36 Z2234 36) 44),(R u44 (R u36 Z2234 36) 44)⟩,⟨(R u121 Z2981 121),(R Z7044 u35 35),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z674,Z4344,Z674,Z674⟩,⟨(R u91 Z1429 91),Z5294,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2404,(R Z6725 u4 4),Z2404,Z2404⟩,⟨Z3263,(R Z7176 u88 88),Z3263,Z3263⟩⟩,⟨⟨(R Z798 u8 8),Z4596,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u27 Z1554 27),Z5556,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2641,(R (R Z6813 u4 4) u85 85),Z2641,Z2641⟩,⟨Z3519,(R (R Z7334 u35 35) u88 88),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z139,Z3854,Z7555,Z139⟩,⟨Z1100,Z5025,Z1100,Z1100⟩,⟨(R u101 Z1997 101),(R Z6005 u4 4),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R (R (R Z2884 u40 40) u52 52) u64 64),Z6948,(R (R (R Z2884 u40 40) u52 52) u64 64),(R (R (R Z2884 u40 40) u52 52) u64 64)⟩⟩,⟨⟨Z498,Z4196,(R Z7785 u35 35),Z498⟩,⟨Z1324,Z5139,Z1324,Z1324⟩,⟨(R u37 Z2287 37),(R Z6327 u80 80),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u57 Z3106 57),(R (R Z7069 u80 80) u85 85),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z690,Z4394,Z690,Z690⟩,⟨Z1500,Z5372,Z1500,Z1500⟩,⟨Z2434,(R Z6745 u4 4),Z2434,Z2434⟩,⟨(R u128 Z3307 128),(R Z7221 u85 85),(R u128 Z3307 128),(R u128 Z3307 128)⟩⟩,⟨⟨Z898,Z4638,Z898,Z898⟩,⟨(R u91 Z1596 91),Z5678,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2696 u100 100),(R Z6837 u4 4),(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3579,Z7383,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),Z3881,(R (R Z7600 u35 35) u85 85),(R (R Z271 u8 8) u38 38)⟩,⟨Z1138,Z5069,Z1138,Z1138⟩,⟨Z2117,Z6046,Z2117,Z2117⟩,⟨(R u121 Z2933 121),(R (R Z6973 u35 35) u88 88),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u91 Z550 91),Z4240,(R Z7849 u52 52),(R u91 Z550 91)⟩,⟨(R u27 Z1371 27),Z5179,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2332,(R (R Z6434 u52 52) u85 85),Z2332,Z2332⟩,⟨(R Z3180 u64 64),(R (R Z7095 u85 85) u88 88),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z723 u80 80),Z4448,(R Z723 u80 80),(R Z723 u80 80)⟩,⟨Z1516,Z5427,Z1516,Z1516⟩,⟨(R u121 Z2532 121),(R (R Z6766 u4 4) u85 85),(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3376,(R Z7260 u35 35),Z3376,Z3376⟩⟩,⟨⟨Z929,Z4682,Z929,Z929⟩,⟨(R (R Z1653 u80 80) u88 88),Z5798,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2764,Z6884,Z2764,Z2764⟩,⟨Z3635,(R (R (R Z7414 u35 35) u80 80) u85 85),Z3635,Z3635⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3663,(R (R Z7421 u80 80) u85 85),(R u1 Z5 1)⟩,⟨Z934,Z4692,Z934,Z934⟩,⟨(R u36 (R u34 Z1727 34) 36),Z5809,(R u36 (R u34 Z1727 34) 36),(R u36 (R u34 Z1727 34) 36)⟩,⟨(R Z2776 u38 38),(R Z6889 u88 88),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u72 Z288 72),Z4054,(R Z7621 u85 85),(R u72 Z288 72)⟩,⟨(R (R Z1143 u85 85) u88 88),Z5074,(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,⟨Z2150,(R Z6056 u88 88),Z2150,Z2150⟩,⟨(R u121 Z2938 121),(R Z6980 u88 88),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z560,Z4252,Z560,Z560⟩,⟨(R u91 Z1381 91),Z5185,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2348,(R Z6452 u88 88),Z2348,Z2348⟩,⟨(R u128 Z3187 128),(R Z7105 u85 85),(R u128 Z3187 128),(R u128 Z3187 128)⟩⟩,⟨⟨Z729,Z4468,Z729,Z729⟩,⟨Z1524,Z5441,Z1524,Z1524⟩,⟨(R u34 Z2558 34),(R Z6774 u4 4),(R u34 Z2558 34),(R u34 Z2558 34)⟩,⟨Z3386,Z7281,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3757,(R (R (R Z7457 u35 35) u52 52) u80 80),(R u65 Z29 65)⟩,⟨Z989,Z4908,Z989,Z989⟩,⟨(R u101 Z1893 101),Z5868,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2803,Z6912,Z2803,Z2803⟩⟩,⟨⟨Z406,Z4112,(R (R Z7658 u35 35) u88 88),Z406⟩,⟨(R (R Z1196 u85 85) u88 88),Z5096,(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨Z2222,(R Z6133 u35 35),Z2222,Z2222⟩,⟨(R u57 Z2954 57),(R Z7027 u52 52),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z643,Z4308,Z643,Z643⟩,⟨(R u27 Z1400 27),Z5229,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2381,Z6666,Z2381,Z2381⟩,⟨Z3211,(R Z7143 u35 35),Z3211,Z3211⟩⟩,⟨⟨(R Z775 u80 80),Z4528,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1542,Z5490,Z1542,Z1542⟩,⟨Z2594,(R Z6795 u4 4),Z2594,Z2594⟩,⟨Z3470,(R Z7316 u52 52),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3824,(R Z7506 u88 88),(R u65 Z67 65)⟩,⟨Z1044,Z4963,Z1044,Z1044⟩,⟨(R u101 Z1941 101),(R Z5974 u4 4),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2845,(R (R Z6933 u80 80) u85 85),Z2845,Z2845⟩⟩,⟨⟨Z481,Z4166,(R Z7719 u52 52),Z481⟩,⟨(R Z1224 u8 8),Z5114,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u44 Z2239 44),Z6288,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7051,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z679,Z4356,Z679,Z679⟩,⟨Z1469,Z5312,Z1469,Z1469⟩,⟨Z2415,(R Z6731 u4 4),Z2415,Z2415⟩,⟨(R u128 Z3295 128),(R (R Z7190 u80 80) u88 88),(R u128 Z3295 128),(R u128 Z3295 128)⟩⟩,⟨⟨Z830,Z4610,Z830,Z830⟩,⟨(R u27 Z1565 27),Z5586,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2675,(R (R (R Z6820 u4 4) u35 35) u88 88),Z2675,Z2675⟩,⟨Z3546,(R Z7341 u88 88),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R Z191 u100 100),Z3862,(R (R (R Z7569 u35 35) u85 85) u88 88),(R Z191 u100 100)⟩,⟨Z1105,Z5033,Z1105,Z1105⟩,⟨(R u104 (R u72 Z2052 72) 104),(R (R Z6013 u4 4) u52 52),(R u104 (R u72 Z2052 72) 104),(R u104 (R u72 Z2052 72) 104)⟩,⟨(R u104 Z2891 104),Z6956,(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨Z504,Z4210,(R (R Z7792 u35 35) u52 52),Z504⟩,⟨Z1347,Z5161,Z1347,Z1347⟩,⟨(R u101 Z2304 101),(R Z6350 u85 85),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 Z3118 57),(R Z7077 u80 80),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z705,Z4408,Z705,Z705⟩,⟨Z1505,Z5388,Z1505,Z1505⟩,⟨(R u44 Z2448 44),(R (R Z6751 u4 4) u85 85),(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨(R u128 Z3312 128),(R Z7227 u88 88),(R u128 Z3312 128),(R u128 Z3312 128)⟩⟩,⟨⟨Z911,Z4652,Z911,Z911⟩,⟨Z1614,Z5718,Z1614,Z1614⟩,⟨(R u37 Z2710 37),(R (R Z6854 u4 4) u35 35),(R u37 Z2710 37),(R u37 Z2710 37)⟩,⟨Z3598,(R Z7392 u52 52),Z3598,Z3598⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3670,(R (R Z7429 u80 80) u88 88),(R u1 Z12 1)⟩,⟨(R u27 Z945 27),Z4708,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R Z1813 u100 100),Z5814,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2783,Z6896,Z2783,Z2783⟩⟩,⟨⟨(R Z321 u8 8),Z4066,(R (R Z7628 u52 52) u85 85),(R Z321 u8 8)⟩,⟨(R Z1147 u88 88),Z5082,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z2166 u108 108),Z6078,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u121 Z2942 121),(R Z6988 u52 52),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z593,Z4260,Z593,Z593⟩,⟨(R u91 Z1385 91),Z5190,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2354 u38 38),(R Z6482 u88 88),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3194,(R Z7113 u88 88),Z3194,Z3194⟩⟩,⟨⟨Z737,Z4486,Z737,Z737⟩,⟨Z1529,Z5452,Z1529,Z1529⟩,⟨Z2571,(R (R Z6779 u4 4) u80 80),Z2571,Z2571⟩,⟨Z3413,(R Z7288 u52 52),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3787,(R Z7476 u80 80),(R u65 Z33 65)⟩,⟨Z1018,Z4914,Z1018,Z1018⟩,⟨(R u101 Z1897 101),(R Z5954 u4 4),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2811,(R Z6917 u80 80),Z2811,Z2811⟩⟩,⟨⟨(R u65 Z434 65),Z4128,(R Z7676 u88 88),(R u65 Z434 65)⟩,⟨Z1202,Z5100,Z1202,Z1202⟩,⟨(R u44 Z2227 44),Z6162,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 Z2974 121),(R Z7032 u52 52),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z666,Z4320,Z666,Z666⟩,⟨(R u91 Z1421 91),Z5261,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2386,(R Z6715 u4 4),Z2386,Z2386⟩,⟨(R u128 Z3239 128),Z7161,(R u128 Z3239 128),(R u128 Z3239 128)⟩⟩,⟨⟨Z783,Z4540,Z783,Z783⟩,⟨Z1547,Z5504,Z1547,Z1547⟩,⟨Z2621,(R (R Z6802 u4 4) u52 52),Z2621,Z2621⟩,⟨Z3495,(R (R Z7323 u35 35) u85 85),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3829,(R Z7510 u88 88),(R u1 Z100 1)⟩,⟨Z1067,Z4975,Z1067,Z1067⟩,⟨(R u37 Z1974 37),(R (R Z5982 u4 4) u88 88),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2855,(R Z6940 u80 80),Z2855,Z2855⟩⟩,⟨⟨Z485,Z4178,Z7725,Z485⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5127,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u44 (R u36 Z2243 36) 44),(R (R Z6299 u80 80) u85 85),(R u44 (R u36 Z2243 36) 44),(R u44 (R u36 Z2243 36) 44)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7059 u35 35),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z683,Z4368,Z683,Z683⟩,⟨Z1477,Z5331,Z1477,Z1477⟩,⟨Z2421,(R (R Z6735 u4 4) u85 85),Z2421,Z2421⟩,⟨(R u128 Z3299 128),(R Z7199 u80 80),(R u128 Z3299 128),(R u128 Z3299 128)⟩⟩,⟨⟨(R u65 Z859 65),Z4620,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u91 Z1580 91),Z5618,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2682,(R (R Z6826 u4 4) u88 88),Z2682,Z2682⟩,⟨Z3564,Z7350,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z213 1) 37),Z3873,(R (R Z7575 u85 85) u88 88),(R u37 (R u1 Z213 1) 37)⟩,⟨Z1109,Z5051,Z1109,Z1109⟩,⟨(R u121 Z2093 121),(R Z6018 u4 4),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u128 (R u104 Z2899 104) 128),(R (R Z6962 u35 35) u85 85),(R u128 (R u104 Z2899 104) 128),(R u128 (R u104 Z2899 104) 128)⟩⟩,⟨⟨Z509,Z4222,Z7835,Z509⟩,⟨Z1353,Z5171,Z1353,Z1353⟩,⟨(R u101 Z2313 101),(R Z6387 u52 52),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z3143 121),(R Z7082 u85 85),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z715,Z4420,Z715,Z715⟩,⟨Z1509,Z5410,Z1509,Z1509⟩,⟨(R u128 (R u104 Z2475 104) 128),(R Z6758 u4 4),(R u128 (R u104 Z2475 104) 128),(R u128 (R u104 Z2475 104) 128)⟩,⟨(R u128 Z3316 128),(R (R Z7234 u52 52) u88 88),(R u128 Z3316 128),(R u128 Z3316 128)⟩⟩,⟨⟨Z920,Z4666,Z920,Z920⟩,⟨(R Z1628 u64 64),Z5734,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u101 Z2732 101),(R Z6872 u4 4),(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3613,(R (R Z7399 u80 80) u88 88),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3743,(R (R Z7435 u35 35) u80 80),(R u65 Z21 65)⟩,⟨(R u91 Z970 91),Z4722,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u37 Z1880 37),Z5820,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2790,Z6901,Z2790,Z2790⟩⟩,⟨⟨(R u72 Z332 72),Z4090,(R Z7638 u88 88),(R u72 Z332 72)⟩,⟨Z1157,Z5086,Z1157,Z1157⟩,⟨Z2170,(R Z6088 u52 52),Z2170,Z2170⟩,⟨Z2946,(R Z7004 u35 35),Z2946,Z2946⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4284,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u91 Z1390 91),Z5197,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2368,(R Z6578 u35 35),Z2368,Z2368⟩,⟨(R u128 Z3198 128),Z7122,(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨Z763,Z4502,Z763,Z763⟩,⟨Z1534,Z5462,Z1534,Z1534⟩,⟨Z2582,(R (R (R Z6784 u4 4) u35 35) u80 80),Z2582,Z2582⟩,⟨Z3441,(R Z7296 u80 80),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3813,(R (R Z7483 u52 52) u80 80),(R u34 (R u1 Z42 1) 34)⟩,⟨Z1030,Z4929,Z1030,Z1030⟩,⟨(R u101 Z1902 101),(R Z5962 u4 4),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2827,Z6921,Z2827,Z2827⟩⟩,⟨⟨(R u65 Z450 65),Z4140,(R (R Z7682 u52 52) u88 88),(R u65 Z450 65)⟩,⟨Z1208,Z5106,Z1208,Z1208⟩,⟨(R u44 (R u36 Z2231 36) 44),(R Z6188 u88 88),(R u44 (R u36 Z2231 36) 44),(R u44 (R u36 Z2231 36) 44)⟩,⟨(R u121 Z2978 121),(R Z7040 u85 85),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z671,Z4336,Z671,Z671⟩,⟨(R u91 Z1425 91),Z5282,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2394,(R (R Z6719 u4 4) u88 88),Z2394,Z2394⟩,⟨(R u128 Z3246 128),(R Z7168 u52 52),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨Z790,Z4548,Z790,Z790⟩,⟨Z1551,Z5536,Z1551,Z1551⟩,⟨Z2630,(R (R Z6807 u4 4) u85 85),Z2630,Z2630⟩,⟨Z3510,(R Z7329 u85 85),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3835,(R Z7533 u35 35),(R u65 Z127 65)⟩,⟨Z1097,Z5008,Z1097,Z1097⟩,⟨(R u104 (R u101 Z1988 101) 104),(R Z5987 u4 4),(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,⟨Z2863,(R Z6944 u80 80),Z2863,Z2863⟩⟩,⟨⟨Z495,Z4188,(R Z7782 u35 35),Z495⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5134,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u37 Z2281 37),(R (R Z6314 u35 35) u80 80),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u128 Z3096 128),Z7065,(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩,⟨⟨Z687,Z4380,Z687,Z687⟩,⟨Z1496,Z5364,Z1496,Z1496⟩,⟨Z2431,(R Z6742 u4 4),Z2431,Z2431⟩,⟨(R u128 Z3303 128),Z7212,(R u128 Z3303 128),(R u128 Z3303 128)⟩⟩,⟨⟨Z883,Z4628,Z883,Z883⟩,⟨(R u91 Z1590 91),Z5673,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2691,(R Z6834 u4 4),Z2691,Z2691⟩,⟨Z3572,(R (R Z7366 u35 35) u52 52),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z247,Z3877,(R (R Z7584 u52 52) u85 85),Z247⟩,⟨Z1113,Z5064,Z1113,Z1113⟩,⟨(R u121 Z2106 121),Z6036,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2930 121),(R Z6968 u85 85),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u91 Z544 91),Z4230,(R Z7843 u52 52),(R u91 Z544 91)⟩,⟨Z1357,Z5176,Z1357,Z1357⟩,⟨(R u101 Z2322 101),(R Z6406 u85 85),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3155,(R Z7091 u52 52),Z3155,Z3155⟩⟩,⟨⟨(R Z719 u80 80),Z4442,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1513,Z5420,Z1513,Z1513⟩,⟨(R u121 Z2523 121),(R Z6762 u4 4),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3372,Z7245,Z3372,Z3372⟩⟩,⟨⟨Z926,Z4676,Z926,Z926⟩,⟨(R Z1632 u64 64),Z5792,(R Z1632 u64 64),(R Z1632 u64 64)⟩,⟨(R Z2748 u85 85),(R (R Z6878 u4 4) u52 52),(R Z2748 u85 85),(R Z2748 u85 85)⟩,⟨Z3619,(R Z7409 u80 80),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3749,(R Z7441 u80 80),(R u65 Z25 65)⟩,⟨(R u91 Z979 91),Z4732,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1889 101),Z5848,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2797,(R Z6905 u88 88),Z2797,Z2797⟩⟩,⟨⟨(R u104 (R u72 Z383 72) 104),Z4098,(R (R Z7654 u35 35) u88 88),(R u104 (R u72 Z383 72) 104)⟩,⟨Z1168,Z5090,Z1168,Z1168⟩,⟨(R Z2217 u108 108),Z6096,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u57 Z2950 57),Z7022,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z621,Z4292,Z621,Z621⟩,⟨(R u27 Z1395 27),Z5216,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2377,(R Z6590 u35 35),Z2377,Z2377⟩,⟨Z3202,(R Z7139 u35 35),Z3202,Z3202⟩⟩,⟨⟨(R Z771 u80 80),Z4520,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1538,Z5477,Z1538,Z1538⟩,⟨(R Z2590 u98 98),(R (R Z6790 u4 4) u80 80),(R Z2590 u98 98),(R Z2590 u98 98)⟩,⟨Z3447,(R Z7304 u80 80),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3818,(R Z7495 u85 85),(R u65 Z62 65)⟩,⟨(R Z1037 u88 88),Z4943,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u104 (R u101 Z1934 101) 104),(R (R Z5969 u4 4) u80 80),(R u104 (R u101 Z1934 101) 104),(R u104 (R u101 Z1934 101) 104)⟩,⟨Z2832,(R Z6928 u52 52),Z2832,Z2832⟩⟩,⟨⟨Z472,Z4156,(R Z7700 u35 35),Z472⟩,⟨Z1216,Z5110,Z1216,Z1216⟩,⟨(R u44 Z2235 44),(R Z6248 u88 88),(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u121 Z2982 121),Z7047,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z675,Z4346,Z675,Z675⟩,⟨(R u91 Z1430 91),Z5295,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2405,(R Z6726 u4 4),Z2405,Z2405⟩,⟨(R u128 Z3291 128),Z7182,(R u128 Z3291 128),(R u128 Z3291 128)⟩⟩,⟨⟨(R Z799 u8 8),Z4598,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u27 Z1558 27),Z5568,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2642,(R (R (R Z6814 u4 4) u52 52) u85 85),Z2642,Z2642⟩,⟨Z3521,(R Z7337 u88 88),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),Z3858,(R Z7557 u52 52),(R u72 Z172 72)⟩,⟨Z1101,Z5026,Z1101,Z1101⟩,⟨(R u101 Z1998 101),(R Z6006 u4 4),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2886,(R Z6950 u35 35),Z2886,Z2886⟩⟩,⟨⟨Z499,Z4198,(R (R Z7787 u35 35) u52 52),Z499⟩,⟨Z1329,Z5141,Z1329,Z1329⟩,⟨(R u37 Z2290 37),(R Z6338 u80 80),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u57 Z3110 57),(R (R Z7070 u80 80) u88 88),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z691,Z4396,Z691,Z691⟩,⟨Z1501,Z5383,Z1501,Z1501⟩,⟨Z2435,(R Z6746 u4 4),Z2435,Z2435⟩,⟨(R u128 Z3308 128),(R Z7222 u85 85),(R u128 Z3308 128),(R u128 Z3308 128)⟩⟩,⟨⟨Z901,Z4640,Z901,Z901⟩,⟨(R u91 Z1597 91),Z5683,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2698 u100 100),(R (R Z6850 u4 4) u35 35),(R Z2698 u100 100),(R Z2698 u100 100)⟩,⟨Z3589,(R Z7384 u52 52),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R Z272 u38 38),Z3882,(R (R Z7602 u35 35) u85 85),(R Z272 u38 38)⟩,⟨Z1139,Z5070,Z1139,Z1139⟩,⟨(R u44 (R u34 Z2128 34) 44),Z6048,(R u44 (R u34 Z2128 34) 44),(R u44 (R u34 Z2128 34) 44)⟩,⟨(R u121 Z2934 121),(R Z6976 u88 88),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u91 Z554 91),Z4242,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1377 27),Z5180,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2339,(R Z6438 u85 85),Z2339,Z2339⟩,⟨(R Z3181 u64 64),(R Z7101 u85 85),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z724,Z4452,Z724,Z724⟩,⟨Z1517,Z5428,Z1517,Z1517⟩,⟨Z2537,(R (R Z6767 u4 4) u88 88),Z2537,Z2537⟩,⟨Z3378,(R Z7262 u35 35),Z3378,Z3378⟩⟩,⟨⟨Z930,Z4684,Z930,Z930⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5799,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2766,Z6885,Z2766,Z2766⟩,⟨Z3637,(R (R Z7417 u80 80) u85 85),Z3637,Z3637⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3665,(R (R Z7423 u80 80) u88 88),(R u1 Z6 1)⟩,⟨Z935,Z4696,Z935,Z935⟩,⟨(R (R u34 (R Z1737 u33 33) 34) u38 38),Z5811,(R (R u34 (R Z1737 u33 33) 34) u38 38),(R (R u34 (R Z1737 u33 33) 34) u38 38)⟩,⟨(R Z2777 u38 38),Z6890,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u72 Z289 72),Z4056,(R (R Z7623 u52 52) u85 85),(R u72 Z289 72)⟩,⟨(R (R Z1144 u85 85) u88 88),Z5077,(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨Z2162,Z6058,Z2162,Z2162⟩,⟨(R u121 Z2939 121),(R Z6983 u35 35),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z565,Z4254,Z565,Z565⟩,⟨(R u91 Z1382 91),Z5187,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2350 u38 38),(R (R Z6458 u35 35) u88 88),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u128 Z3188 128),(R Z7107 u88 88),(R u128 Z3188 128),(R u128 Z3188 128)⟩⟩,⟨⟨Z731,Z4470,Z731,Z731⟩,⟨Z1526,Z5443,Z1526,Z1526⟩,⟨(R u34 Z2560 34),(R (R Z6775 u4 4) u52 52),(R u34 Z2560 34),(R u34 Z2560 34)⟩,⟨Z3388,(R Z7283 u52 52),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3776,(R (R Z7458 u35 35) u80 80),(R u65 Z30 65)⟩,⟨(R (R Z1013 u4 4) u52 52),Z4910,(R (R Z1013 u4 4) u52 52),(R (R Z1013 u4 4) u52 52)⟩,⟨(R u101 Z1894 101),Z5869,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2804,(R Z6913 u52 52),Z2804,Z2804⟩⟩,⟨⟨(R u1 Z408 1),Z4114,(R Z7673 u88 88),(R u1 Z408 1)⟩,⟨(R (R Z1197 u85 85) u88 88),Z5097,(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨(R u44 Z2224 44),(R Z6135 u35 35),(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u57 Z2955 57),Z7028,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z647,Z4312,Z647,Z647⟩,⟨(R u27 Z1401 27),Z5231,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2382,Z6702,Z2382,Z2382⟩,⟨(R Z3232 u64 64),Z7158,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z776,Z4530,Z776,Z776⟩,⟨Z1543,Z5491,Z1543,Z1543⟩,⟨(R Z2616 u52 52),(R (R Z6797 u4 4) u35 35),(R Z2616 u52 52),(R Z2616 u52 52)⟩,⟨Z3472,Z7317,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3825,(R Z7507 u88 88),(R u65 Z69 65)⟩,⟨Z1063,Z4968,Z1063,Z1063⟩,⟨Z1958,(R Z5975 u4 4),Z1958,Z1958⟩,⟨Z2850,(R (R Z6934 u80 80) u88 88),Z2850,Z2850⟩⟩,⟨⟨Z482,Z4168,Z7720,Z482⟩,⟨(R Z1225 u8 8),Z5115,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u44 (R u36 Z2240 36) 44),(R Z6293 u80 80),(R u44 (R u36 Z2240 36) 44),(R u44 (R u36 Z2240 36) 44)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7053 u80 80),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z680,Z4358,Z680,Z680⟩,⟨Z1470,Z5318,Z1470,Z1470⟩,⟨Z2417,(R Z6732 u4 4),Z2417,Z2417⟩,⟨(R u128 Z3296 128),(R Z7191 u80 80),(R u128 Z3296 128),(R u128 Z3296 128)⟩⟩,⟨⟨(R u1 Z836 1),Z4612,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R u27 Z1566 27),Z5587,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2677,(R (R Z6823 u4 4) u88 88),Z2677,Z2677⟩,⟨Z3550,Z7347,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3864,(R (R Z7572 u85 85) u88 88),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1106,Z5038,Z1106,Z1106⟩,⟨(R u104 (R u72 Z2053 72) 104),(R (R Z6014 u4 4) u52 52),(R u104 (R u72 Z2053 72) 104),(R u104 (R u72 Z2053 72) 104)⟩,⟨(R u128 (R u104 Z2893 104) 128),Z6957,(R u128 (R u104 Z2893 104) 128),(R u128 (R u104 Z2893 104) 128)⟩⟩,⟨⟨Z506,Z4212,(R Z7794 u35 35),Z506⟩,⟨Z1350,Z5162,Z1350,Z1350⟩,⟨(R u101 Z2307 101),(R Z6354 u88 88),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z3132 121),(R (R Z7078 u52 52) u80 80),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z706,Z4410,Z706,Z706⟩,⟨Z1506,Z5389,Z1506,Z1506⟩,⟨(R u104 Z2463 104),(R (R Z6752 u4 4) u88 88),(R u104 Z2463 104),(R u104 Z2463 104)⟩,⟨(R u128 Z3313 128),(R (R Z7229 u35 35) u88 88),(R u128 Z3313 128),(R u128 Z3313 128)⟩⟩,⟨⟨Z914,Z4656,Z914,Z914⟩,⟨Z1618,Z5721,Z1618,Z1618⟩,⟨(R u37 Z2716 37),(R Z6869 u4 4),(R u37 Z2716 37),(R u37 Z2716 37)⟩,⟨Z3602,(R Z7393 u52 52),Z3602,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3727,(R (R (R Z7430 u52 52) u80 80) u88 88),(R u1 Z15 1)⟩,⟨(R u27 Z954 27),Z4712,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R Z1814 u100 100),Z5815,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2784,(R Z6897 u52 52),Z2784,Z2784⟩⟩,⟨⟨(R Z322 u8 8),Z4072,(R Z7630 u85 85),(R Z322 u8 8)⟩,⟨Z1148,Z5083,Z1148,Z1148⟩,⟨(R (R Z2167 u98 98) u108 108),Z6080,(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨(R u121 Z2943 121),Z6989,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z605,Z4264,Z605,Z605⟩,⟨(R u91 Z1387 91),Z5191,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2355 u38 38),(R Z6484 u88 88),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u128 Z3195 128),(R (R Z7114 u52 52) u88 88),(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩,⟨⟨Z739,Z4488,Z739,Z739⟩,⟨Z1531,Z5456,Z1531,Z1531⟩,⟨Z2574,(R (R (R Z6780 u4 4) u80 80) u85 85),Z2574,Z2574⟩,⟨Z3415,Z7290,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3789,(R Z7477 u80 80),(R u65 Z34 65)⟩,⟨Z1019,Z4917,Z1019,Z1019⟩,⟨(R u101 Z1898 101),(R Z5956 u4 4),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2813,Z6918,Z2813,Z2813⟩⟩,⟨⟨(R u65 Z437 65),Z4130,(R (R Z7678 u52 52) u88 88),(R u65 Z437 65)⟩,⟨Z1203,Z5101,Z1203,Z1203⟩,⟨(R u44 (R u36 Z2228 36) 44),(R Z6176 u80 80),(R u44 (R u36 Z2228 36) 44),(R u44 (R u36 Z2228 36) 44)⟩,⟨(R u121 Z2975 121),Z7034,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z668,Z4324,Z668,Z668⟩,⟨(R u91 Z1422 91),Z5264,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2388,(R (R Z6716 u4 4) u80 80),Z2388,Z2388⟩,⟨(R u128 Z3240 128),(R Z7163 u52 52),(R u128 Z3240 128),(R u128 Z3240 128)⟩⟩,⟨⟨Z784,Z4542,Z784,Z784⟩,⟨Z1548,Z5508,Z1548,Z1548⟩,⟨Z2623,(R Z6803 u4 4),Z2623,Z2623⟩,⟨Z3496,(R Z7326 u85 85),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3830,(R Z7518 u52 52),(R u65 Z116 65)⟩,⟨Z1068,Z4982,Z1068,Z1068⟩,⟨(R u104 (R u101 Z1985 101) 104),(R (R Z5983 u4 4) u88 88),(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,⟨Z2856,(R Z6941 u80 80),Z2856,Z2856⟩⟩,⟨⟨Z486,Z4180,(R Z7727 u52 52),Z486⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5129,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u44 Z2246 44),(R (R Z6302 u80 80) u88 88),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3052,Z7062,Z3052,Z3052⟩⟩,⟨⟨Z684,Z4372,Z684,Z684⟩,⟨Z1483,Z5333,Z1483,Z1483⟩,⟨Z2427,(R (R Z6736 u4 4) u88 88),Z2427,Z2427⟩,⟨(R u128 Z3300 128),(R Z7200 u80 80),(R u128 Z3300 128),(R u128 Z3300 128)⟩⟩,⟨⟨(R u65 Z866 65),Z4622,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u91 Z1584 91),Z5628,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2684,(R (R Z6827 u4 4) u88 88),Z2684,Z2684⟩,⟨Z3566,Z7351,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3874,(R (R Z7576 u85 85) u88 88),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1110,Z5057,Z1110,Z1110⟩,⟨(R u121 Z2096 121),(R Z6019 u4 4),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u128 (R u104 Z2902 104) 128),(R Z6965 u85 85),(R u128 (R u104 Z2902 104) 128),(R u128 (R u104 Z2902 104) 128)⟩⟩,⟨⟨Z510,Z4224,(R Z7837 u52 52),Z510⟩,⟨Z1354,Z5172,Z1354,Z1354⟩,⟨(R u101 Z2316 101),Z6390,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z3144 121),(R Z7083 u88 88),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z716,Z4424,Z716,Z716⟩,⟨Z1510,Z5413,Z1510,Z1510⟩,⟨(R u57 Z2490 57),(R Z6759 u4 4),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3326,(R Z7235 u88 88),Z3326,Z3326⟩⟩,⟨⟨Z921,Z4668,Z921,Z921⟩,⟨(R Z1629 u64 64),Z5735,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R u101 Z2734 101),(R (R Z6874 u4 4) u52 52),(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3614,(R Z7406 u80 80),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3745,(R Z7438 u80 80),(R u65 Z22 65)⟩,⟨(R u91 Z971 91),Z4724,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1881 37),Z5837,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2792,(R Z6902 u80 80),Z2792,Z2792⟩⟩,⟨⟨(R u72 Z334 72),Z4092,(R (R Z7639 u52 52) u88 88),(R u72 Z334 72)⟩,⟨Z1158,Z5087,Z1158,Z1158⟩,⟨Z2207,Z6090,Z2207,Z2207⟩,⟨(R u57 Z2947 57),(R (R Z7005 u35 35) u52 52),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4286,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u91 Z1391 91),Z5204,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2371,(R Z6579 u35 35),Z2371,Z2371⟩,⟨(R u128 Z3199 128),Z7123,(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩,⟨⟨Z764,Z4504,Z764,Z764⟩,⟨Z1535,Z5474,Z1535,Z1535⟩,⟨Z2585,(R (R Z6787 u4 4) u80 80),Z2585,Z2585⟩,⟨Z3443,(R (R Z7298 u35 35) u80 80),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3814,(R (R Z7484 u52 52) u80 80),(R u1 Z43 1)⟩,⟨Z1031,Z4930,Z1031,Z1031⟩,⟨(R u101 Z1903 101),(R Z5965 u4 4),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2828,(R Z6923 u35 35),Z2828,Z2828⟩⟩,⟨⟨Z455,Z4144,(R (R Z7683 u52 52) u88 88),Z455⟩,⟨Z1210,Z5107,Z1210,Z1210⟩,⟨(R u44 (R u36 Z2232 36) 44),(R Z6197 u35 35),(R u44 (R u36 Z2232 36) 44),(R u44 (R u36 Z2232 36) 44)⟩,⟨(R u121 Z2979 121),(R Z7041 u88 88),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z672,Z4340,Z672,Z672⟩,⟨(R u91 Z1426 91),Z5283,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2398,(R Z6720 u4 4),Z2398,Z2398⟩,⟨(R u128 Z3247 128),Z7170,(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩,⟨⟨Z793,Z4592,Z793,Z793⟩,⟨Z1552,Z5552,Z1552,Z1552⟩,⟨Z2632,(R (R (R Z6809 u4 4) u35 35) u85 85),Z2632,Z2632⟩,⟨Z3512,(R Z7330 u85 85),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3837,(R (R Z7535 u35 35) u52 52),(R u65 Z129 65)⟩,⟨Z1098,Z5021,Z1098,Z1098⟩,⟨(R u101 Z1995 101),(R (R Z5994 u4 4) u35 35),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R (R (R Z2880 u40 40) u52 52) u64 64),(R Z6946 u85 85),(R (R (R Z2880 u40 40) u52 52) u64 64),(R (R (R Z2880 u40 40) u52 52) u64 64)⟩⟩,⟨⟨Z496,Z4190,(R (R Z7783 u35 35) u52 52),Z496⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5135,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u37 Z2284 37),(R (R Z6315 u35 35) u80 80),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R Z3102 u108 108),Z7066,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z688,Z4386,Z688,Z688⟩,⟨(R Z1498 u85 85),Z5365,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2432,(R Z6743 u4 4),Z2432,Z2432⟩,⟨(R u128 Z3305 128),(R (R Z7215 u85 85) u88 88),(R u128 Z3305 128),(R u128 Z3305 128)⟩⟩,⟨⟨Z894,Z4632,Z894,Z894⟩,⟨(R u91 Z1591 91),Z5676,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2694 u100 100),(R (R Z6835 u4 4) u52 52),(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3575,(R Z7367 u35 35),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),Z3879,(R Z7585 u85 85),(R (R Z269 u8 8) u38 38)⟩,⟨Z1114,Z5065,Z1114,Z1114⟩,⟨(R u121 Z2109 121),(R Z6042 u80 80),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2931 121),(R Z6969 u85 85),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u91 Z546 91),Z4232,(R Z7844 u52 52),(R u91 Z546 91)⟩,⟨Z1358,Z5177,Z1358,Z1358⟩,⟨Z2325,(R (R Z6414 u35 35) u85 85),Z2325,Z2325⟩,⟨Z3158,Z7092,Z3158,Z3158⟩⟩,⟨⟨(R Z720 u80 80),Z4444,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1514,Z5422,Z1514,Z1514⟩,⟨(R u121 Z2525 121),(R (R Z6764 u4 4) u80 80),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3373,Z7246,Z3373,Z3373⟩⟩,⟨⟨Z927,Z4678,Z927,Z927⟩,⟨(R u128 Z1636 128),Z5793,(R u128 Z1636 128),(R u128 Z1636 128)⟩,⟨Z2753,(R (R Z6879 u4 4) u52 52),Z2753,Z2753⟩,⟨Z3620,(R (R (R Z7411 u80 80) u85 85) u88 88),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3750,(R Z7442 u80 80),(R u65 Z26 65)⟩,⟨(R u91 Z980 91),Z4904,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1890 101),Z5849,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2800,Z6906,Z2800,Z2800⟩⟩,⟨⟨(R u104 (R u72 Z386 72) 104),Z4100,(R (R Z7655 u35 35) u88 88),(R u104 (R u72 Z386 72) 104)⟩,⟨Z1193,Z5091,Z1193,Z1193⟩,⟨(R Z2219 u108 108),Z6114,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u57 Z2951 57),(R Z7023 u52 52),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z639,Z4298,Z639,Z639⟩,⟨(R u27 Z1396 27),Z5224,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2378,(R Z6594 u35 35),Z2378,Z2378⟩,⟨Z3203,(R Z7140 u35 35),Z3203,Z3203⟩⟩,⟨⟨(R Z772 u80 80),Z4522,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1539,Z5478,Z1539,Z1539⟩,⟨(R Z2591 u98 98),(R (R Z6791 u4 4) u80 80),(R Z2591 u98 98),(R Z2591 u98 98)⟩,⟨Z3449,(R Z7305 u80 80),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3820,(R (R Z7497 u52 52) u85 85),(R u65 Z63 65)⟩,⟨(R Z1038 u88 88),Z4952,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u104 (R u101 Z1935 101) 104),(R (R Z5970 u4 4) u80 80),(R u104 (R u101 Z1935 101) 104),(R u104 (R u101 Z1935 101) 104)⟩,⟨Z2833,Z6929,Z2833,Z2833⟩⟩,⟨⟨Z475,Z4158,(R Z7702 u35 35),Z475⟩,⟨Z1219,Z5111,Z1219,Z1219⟩,⟨(R u44 Z2236 44),Z6281,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7048,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z676,Z4348,Z676,Z676⟩,⟨Z1447,Z5305,Z1447,Z1447⟩,⟨Z2406,(R (R Z6727 u4 4) u52 52),Z2406,Z2406⟩,⟨(R u128 Z3292 128),Z7183,(R u128 Z3292 128),(R u128 Z3292 128)⟩⟩,⟨⟨(R Z801 u8 8),Z4600,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u27 Z1559 27),Z5579,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2644,(R (R Z6815 u4 4) u85 85),Z2644,Z2644⟩,⟨Z3524,(R Z7338 u88 88),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z175,Z3859,(R Z7561 u52 52),Z175⟩,⟨Z1102,Z5027,Z1102,Z1102⟩,⟨(R u101 Z1999 101),(R Z6007 u4 4),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u128 Z2887 128),Z6953,(R u128 Z2887 128),(R u128 Z2887 128)⟩⟩,⟨⟨Z500,Z4202,(R Z7788 u35 35),Z500⟩,⟨Z1330,Z5144,Z1330,Z1330⟩,⟨(R u37 Z2291 37),(R Z6340 u80 80),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 Z3111 57),(R Z7071 u80 80),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z702,Z4398,Z702,Z702⟩,⟨Z1502,Z5385,Z1502,Z1502⟩,⟨(R u44 Z2436 44),(R Z6748 u4 4),(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨(R u128 Z3309 128),(R (R Z7223 u52 52) u85 85),(R u128 Z3309 128),(R u128 Z3309 128)⟩⟩,⟨⟨Z906,Z4644,Z906,Z906⟩,⟨(R u91 Z1598 91),Z5689,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2699 u100 100),(R (R Z6851 u4 4) u35 35),(R Z2699 u100 100),(R Z2699 u100 100)⟩,⟨Z3591,Z7386,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u72 Z284 72),Z3883,(R (R Z7603 u35 35) u85 85),(R u72 Z284 72)⟩,⟨Z1140,Z5071,Z1140,Z1140⟩,⟨(R u44 Z2130 44),(R Z6050 u85 85),(R u44 Z2130 44),(R u44 Z2130 44)⟩,⟨(R u121 Z2935 121),(R Z6977 u88 88),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u91 Z555 91),Z4244,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1378 91),Z5181,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2341,(R Z6440 u85 85),Z2341,Z2341⟩,⟨(R Z3182 u64 64),(R Z7102 u85 85),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z725,Z4456,Z725,Z725⟩,⟨Z1518,Z5429,Z1518,Z1518⟩,⟨Z2541,(R Z6768 u4 4),Z2541,Z2541⟩,⟨Z3380,(R Z7263 u35 35),Z3380,Z3380⟩⟩,⟨⟨Z931,Z4686,Z931,Z931⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5805,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2768,(R Z6886 u80 80),Z2768,Z2768⟩,⟨Z3639,(R (R Z7418 u80 80) u85 85),Z3639,Z3639⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3666,(R (R (R Z7425 u35 35) u80 80) u88 88),(R u1 Z9 1)⟩,⟨Z936,Z4700,Z936,Z936⟩,⟨Z1811,Z5812,Z1811,Z1811⟩,⟨(R Z2778 u38 38),(R Z6892 u35 35),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z298,Z4060,(R Z7625 u85 85),Z298⟩,⟨(R (R Z1145 u85 85) u88 88),Z5079,(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨(R (R Z2164 u98 98) u108 108),(R Z6066 u35 35),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u121 Z2940 121),Z6986,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u44 Z578 44),Z4256,(R u44 Z578 44),(R u44 Z578 44)⟩,⟨(R u91 Z1383 91),Z5188,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2351 u38 38),(R Z6472 u88 88),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3192,(R (R Z7109 u35 35) u88 88),Z3192,Z3192⟩⟩,⟨⟨Z732,Z4472,Z732,Z732⟩,⟨Z1527,Z5445,Z1527,Z1527⟩,⟨(R Z2563 u52 52),(R Z6776 u4 4),(R Z2563 u52 52),(R Z2563 u52 52)⟩,⟨Z3390,Z7285,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3784,(R (R Z7459 u35 35) u80 80),(R u65 Z31 65)⟩,⟨(R (R Z1014 u4 4) u52 52),Z4912,(R (R Z1014 u4 4) u52 52),(R (R Z1014 u4 4) u52 52)⟩,⟨(R u101 Z1895 101),Z5871,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2805,Z6914,Z2805,Z2805⟩⟩,⟨⟨(R u1 Z411 1),Z4122,(R (R Z7674 u52 52) u88 88),(R u1 Z411 1)⟩,⟨(R (R Z1198 u85 85) u88 88),Z5098,(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨(R u44 (R u36 Z2225 36) 44),Z6158,(R u44 (R u36 Z2225 36) 44),(R u44 (R u36 Z2225 36) 44)⟩,⟨(R u57 Z2956 57),Z7029,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z650,Z4314,Z650,Z650⟩,⟨(R u27 Z1403 27),Z5232,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2383,(R Z6713 u4 4),Z2383,Z2383⟩,⟨(R Z3233 u64 64),(R Z7159 u52 52),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z780,Z4532,Z780,Z780⟩,⟨Z1544,Z5492,Z1544,Z1544⟩,⟨(R (R Z2618 u35 35) u52 52),(R Z6800 u4 4),(R (R Z2618 u35 35) u52 52),(R (R Z2618 u35 35) u52 52)⟩,⟨Z3475,(R (R Z7320 u85 85) u88 88),Z3475,Z3475⟩⟩⟩,⟨⟨⟨Z88,Z3827,(R (R Z7508 u52 52) u88 88),Z88⟩,⟨Z1065,Z4970,Z1065,Z1065⟩,⟨(R u37 Z1972 37),(R (R Z5978 u4 4) u85 85),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2853,(R Z6935 u80 80),Z2853,Z2853⟩⟩,⟨⟨Z483,Z4174,Z7721,Z483⟩,⟨(R Z1227 u8 8),Z5116,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u44 (R u36 Z2241 36) 44),(R Z6295 u80 80),(R u44 (R u36 Z2241 36) 44),(R u44 (R u36 Z2241 36) 44)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7055 u85 85),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z681,Z4360,Z681,Z681⟩,⟨Z1473,Z5320,Z1473,Z1473⟩,⟨Z2418,(R (R Z6733 u4 4) u80 80),Z2418,Z2418⟩,⟨(R u128 Z3297 128),(R Z7196 u80 80),(R u128 Z3297 128),(R u128 Z3297 128)⟩⟩,⟨⟨(R u1 Z842 1),Z4614,(R u1 Z842 1),(R u1 Z842 1)⟩,⟨(R u27 Z1571 27),Z5596,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2678,(R (R Z6824 u4 4) u88 88),Z2678,Z2678⟩,⟨Z3551,Z7348,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3866,(R (R Z7573 u85 85) u88 88),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1107,Z5039,Z1107,Z1107⟩,⟨(R u104 (R u72 Z2057 72) 104),(R (R Z6015 u4 4) u52 52),(R u104 (R u72 Z2057 72) 104),(R u104 (R u72 Z2057 72) 104)⟩,⟨(R u128 Z2896 128),(R (R Z6959 u85 85) u88 88),(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩,⟨⟨Z507,Z4218,(R Z7833 u52 52),Z507⟩,⟨Z1351,Z5163,Z1351,Z1351⟩,⟨(R u101 Z2310 101),(R Z6366 u35 35),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z3136 121),(R Z7079 u80 80),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z707,Z4412,Z707,Z707⟩,⟨Z1507,Z5390,Z1507,Z1507⟩,⟨(R u128 Z2464 128),(R Z6753 u4 4),(R u128 Z2464 128),(R u128 Z2464 128)⟩,⟨(R u128 Z3314 128),(R Z7232 u88 88),(R u128 Z3314 128),(R u128 Z3314 128)⟩⟩,⟨⟨Z916,Z4662,Z916,Z916⟩,⟨Z1620,Z5722,Z1620,Z1620⟩,⟨(R u37 Z2719 37),(R (R Z6870 u4 4) u52 52),(R u37 Z2719 37),(R u37 Z2719 37)⟩,⟨Z3603,Z7395,Z3603,Z3603⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3732,(R (R Z7431 u80 80) u88 88),(R u65 Z19 65)⟩,⟨(R u91 Z964 91),Z4716,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1817,Z5816,Z1817,Z1817⟩,⟨Z2786,Z6898,Z2786,Z2786⟩⟩,⟨⟨(R Z323 u8 8),Z4078,(R (R Z7634 u35 35) u88 88),(R Z323 u8 8)⟩,⟨Z1151,Z5084,Z1151,Z1151⟩,⟨(R Z2168 u98 98),Z6084,(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R u121 Z2944 121),Z6990,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z612 u80 80),Z4272,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u91 Z1388 91),Z5192,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2365,(R Z6486 u88 88),Z2365,Z2365⟩,⟨(R u128 Z3196 128),(R Z7115 u88 88),(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨Z750,Z4490,Z750,Z750⟩,⟨Z1532,Z5457,Z1532,Z1532⟩,⟨Z2578,(R (R (R Z6781 u4 4) u80 80) u88 88),Z2578,Z2578⟩,⟨Z3417,(R (R Z7294 u80 80) u85 85),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3810,(R (R Z7479 u52 52) u80 80),(R u1 Z40 1)⟩,⟨Z1025,Z4918,Z1025,Z1025⟩,⟨(R u101 Z1899 101),(R Z5958 u4 4),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2815,(R Z6919 u85 85),Z2815,Z2815⟩⟩,⟨⟨(R u65 Z441 65),Z4132,(R Z7679 u88 88),(R u65 Z441 65)⟩,⟨Z1205,Z5103,Z1205,Z1205⟩,⟨(R u44 Z2229 44),Z6177,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 Z2976 121),(R Z7038 u80 80),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z669,Z4328,Z669,Z669⟩,⟨(R u91 Z1423 91),Z5278,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2389,(R Z6717 u4 4),Z2389,Z2389⟩,⟨(R u128 Z3241 128),Z7165,(R u128 Z3241 128),(R u128 Z3241 128)⟩⟩,⟨⟨Z787,Z4544,Z787,Z787⟩,⟨Z1549,Z5533,Z1549,Z1549⟩,⟨Z2626,(R Z6804 u4 4),Z2626,Z2626⟩,⟨Z3508,(R Z7327 u85 85),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3832,Z7519,(R u65 Z117 65)⟩,⟨Z1095,Z4993,Z1095,Z1095⟩,⟨(R u104 (R u101 Z1986 101) 104),(R (R Z5984 u4 4) u88 88),(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,⟨Z2857,(R (R Z6942 u52 52) u80 80),Z2857,Z2857⟩⟩,⟨⟨Z488,Z4182,(R Z7728 u52 52),Z488⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5131,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2276,(R (R Z6304 u80 80) u88 88),Z2276,Z2276⟩,⟨(R (R Z3074 u52 52) u64 64),Z7063,(R (R Z3074 u52 52) u64 64),(R (R Z3074 u52 52) u64 64)⟩⟩,⟨⟨Z685,Z4374,Z685,Z685⟩,⟨(R Z1494 u85 85),Z5338,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2429,(R Z6737 u4 4),Z2429,Z2429⟩,⟨(R u128 Z3301 128),(R Z7203 u88 88),(R u128 Z3301 128),(R u128 Z3301 128)⟩⟩,⟨⟨(R u65 Z872 65),Z4624,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u91 Z1585 91),Z5634,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2686,(R (R Z6830 u4 4) u35 35),Z2686,Z2686⟩,⟨Z3568,(R Z7364 u35 35),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3875,(R (R Z7579 u35 35) u85 85),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1111,Z5058,Z1111,Z1111⟩,⟨(R u121 Z2100 121),(R Z6022 u4 4),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 Z2915 57),(R Z6966 u85 85),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z511,Z4226,(R Z7838 u52 52),Z511⟩,⟨Z1355,Z5174,Z1355,Z1355⟩,⟨(R u101 Z2317 101),Z6394,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z3149 121),(R Z7086 u35 35),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z717,Z4428,Z717,Z717⟩,⟨Z1511,Z5417,Z1511,Z1511⟩,⟨(R u121 Z2516 121),(R (R Z6760 u4 4) u52 52),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3339,(R Z7236 u88 88),Z3339,Z3339⟩⟩,⟨⟨Z922,Z4670,Z922,Z922⟩,⟨(R Z1630 u64 64),Z5749,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u101 Z2738 101),(R Z6875 u4 4),(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3615,(R (R Z7407 u52 52) u80 80),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3746,(R Z7439 u80 80),(R u65 Z23 65)⟩,⟨(R u91 Z973 91),Z4728,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 Z1885 37),Z5841,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2793,Z6903,Z2793,Z2793⟩⟩,⟨⟨(R u72 Z335 72),Z4094,(R Z7640 u88 88),(R u72 Z335 72)⟩,⟨Z1161,Z5088,Z1161,Z1161⟩,⟨Z2211,Z6092,Z2211,Z2211⟩,⟨(R u57 Z2948 57),(R Z7006 u35 35),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4288,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u91 Z1392 91),Z5208,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2374,(R (R Z6586 u35 35) u52 52),Z2374,Z2374⟩,⟨(R u128 Z3200 128),(R Z7124 u52 52),(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩,⟨⟨Z765,Z4506,Z765,Z765⟩,⟨Z1536,Z5475,Z1536,Z1536⟩,⟨(R Z2588 u98 98),(R (R Z6788 u4 4) u80 80),(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨Z3445,(R Z7301 u80 80),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3816,(R Z7486 u80 80),(R u34 (R u1 Z44 1) 34)⟩,⟨Z1035,Z4933,Z1035,Z1035⟩,⟨(R u101 Z1904 101),(R Z5967 u4 4),(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2829,Z6926,Z2829,Z2829⟩⟩,⟨⟨Z459,Z4148,(R Z7685 u88 88),Z459⟩,⟨Z1212,Z5108,Z1212,Z1212⟩,⟨(R u44 Z2233 44),Z6210,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z2980 121),Z7042,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z673,Z4342,Z673,Z673⟩,⟨(R u91 Z1428 91),Z5288,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2401,(R (R Z6722 u4 4) u35 35),Z2401,Z2401⟩,⟨Z3257,(R Z7173 u80 80),Z3257,Z3257⟩⟩,⟨⟨Z796,Z4594,Z796,Z796⟩,⟨Z1553,Z5555,Z1553,Z1553⟩,⟨Z2639,(R (R Z6812 u4 4) u85 85),Z2639,Z2639⟩,⟨Z3517,(R Z7332 u88 88),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3841,(R Z7553 u52 52),(R u65 Z130 65)⟩,⟨Z1099,Z5022,Z1099,Z1099⟩,⟨(R u101 Z1996 101),(R (R Z5996 u4 4) u35 35),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R (R Z2881 u52 52) u64 64),(R Z6947 u88 88),(R (R Z2881 u52 52) u64 64),(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨Z497,Z4194,(R Z7784 u35 35),Z497⟩,⟨Z1307,Z5136,Z1307,Z1307⟩,⟨(R u37 Z2285 37),(R Z6325 u80 80),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3105,(R Z7068 u80 80),Z3105,Z3105⟩⟩,⟨⟨Z689,Z4388,Z689,Z689⟩,⟨(R Z1499 u85 85),Z5366,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2433,(R (R Z6744 u4 4) u52 52),Z2433,Z2433⟩,⟨(R u128 Z3306 128),(R (R Z7218 u35 35) u85 85),(R u128 Z3306 128),(R u128 Z3306 128)⟩⟩,⟨⟨Z896,Z4636,Z896,Z896⟩,⟨(R u91 Z1592 91),Z5677,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2695,(R Z6836 u4 4),Z2695,Z2695⟩,⟨Z3577,(R Z7368 u35 35),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),Z3880,(R (R Z7599 u35 35) u85 85),(R (R Z270 u8 8) u38 38)⟩,⟨Z1115,Z5066,Z1115,Z1115⟩,⟨Z2112,(R Z6044 u80 80),Z2112,Z2112⟩,⟨(R u121 Z2932 121),(R Z6971 u88 88),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u91 Z548 91),Z4238,Z7846,(R u91 Z548 91)⟩,⟨(R u27 Z1363 27),Z5178,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2329,(R Z6428 u85 85),Z2329,Z2329⟩,⟨Z3178,Z7093,Z3178,Z3178⟩⟩,⟨⟨(R Z721 u80 80),Z4446,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1515,Z5424,Z1515,Z1515⟩,⟨(R u121 Z2529 121),(R Z6765 u4 4),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3375,(R Z7259 u35 35),Z3375,Z3375⟩⟩,⟨⟨Z928,Z4680,Z928,Z928⟩,⟨(R u128 Z1645 128),Z5796,(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨Z2755,(R Z6881 u4 4),Z2755,Z2755⟩,⟨Z3632,(R (R Z7412 u80 80) u85 85),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3752,(R (R Z7455 u35 35) u80 80),(R u65 Z27 65)⟩,⟨(R u91 Z982 91),Z4906,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1891 101),Z5864,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2801,(R Z6908 u35 35),Z2801,Z2801⟩⟩,⟨⟨(R u104 (R u72 Z392 72) 104),Z4108,(R (R (R Z7656 u35 35) u52 52) u88 88),(R u104 (R u72 Z392 72) 104)⟩,⟨Z1194,Z5093,Z1194,Z1194⟩,⟨(R Z2220 u108 108),(R Z6118 u85 85),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u57 Z2952 57),Z7024,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z640,Z4300,Z640,Z640⟩,⟨(R u27 Z1398 27),Z5227,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2379,(R Z6596 u35 35),Z2379,Z2379⟩,⟨Z3204,(R (R Z7141 u35 35) u52 52),Z3204,Z3204⟩⟩,⟨⟨(R Z773 u80 80),Z4524,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1540,Z5479,Z1540,Z1540⟩,⟨(R Z2592 u98 98),(R (R Z6793 u4 4) u85 85),(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3463,(R Z7307 u85 85),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3821,(R Z7498 u85 85),(R u65 Z64 65)⟩,⟨(R Z1040 u88 88),Z4957,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u101 Z1939 101),(R (R Z5971 u4 4) u80 80),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2839,Z6930,Z2839,Z2839⟩⟩,⟨⟨Z478,Z4162,(R Z7703 u35 35),Z478⟩,⟨(R Z1222 u8 8),Z5112,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u44 (R u36 Z2237 36) 44),Z6283,(R u44 (R u36 Z2237 36) 44),(R u44 (R u36 Z2237 36) 44)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7049 u52 52),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z677,Z4352,Z677,Z677⟩,⟨Z1455,Z5308,Z1455,Z1455⟩,⟨Z2409,(R Z6728 u4 4),Z2409,Z2409⟩,⟨(R u128 Z3293 128),Z7186,(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩,⟨⟨(R Z802 u8 8),Z4604,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u27 Z1560 27),Z5582,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2646,(R (R Z6816 u4 4) u85 85),Z2646,Z2646⟩,⟨Z3525,(R (R Z7339 u52 52) u88 88),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u72 Z178 72),Z3860,(R Z7562 u52 52),(R u72 Z178 72)⟩,⟨Z1103,Z5028,Z1103,Z1103⟩,⟨(R u101 Z2000 101),(R Z6008 u4 4),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u104 Z2888 104),Z6954,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨Z501,Z4204,(R Z7789 u35 35),Z501⟩,⟨Z1331,Z5158,Z1331,Z1331⟩,⟨(R u37 Z2294 37),(R Z6342 u80 80),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u57 Z3112 57),(R (R Z7073 u35 35) u80 80),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z703,Z4400,Z703,Z703⟩,⟨Z1503,Z5386,Z1503,Z1503⟩,⟨Z2439,(R (R Z6749 u4 4) u80 80),Z2439,Z2439⟩,⟨(R u128 Z3310 128),(R Z7224 u85 85),(R u128 Z3310 128),(R u128 Z3310 128)⟩⟩,⟨⟨Z908,Z4648,Z908,Z908⟩,⟨Z1603,Z5703,Z1603,Z1603⟩,⟨Z2700,(R (R (R Z6852 u4 4) u35 35) u52 52),Z2700,Z2700⟩,⟨Z3593,(R Z7388 u52 52),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u72 Z285 72),Z3884,(R (R Z7619 u52 52) u85 85),(R u72 Z285 72)⟩,⟨Z1141,Z5072,Z1141,Z1141⟩,⟨(R u44 (R u34 Z2132 34) 44),(R Z6052 u85 85),(R u44 (R u34 Z2132 34) 44),(R u44 (R u34 Z2132 34) 44)⟩,⟨(R u121 Z2936 121),(R (R Z6978 u52 52) u88 88),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u91 Z557 91),Z4246,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1379 91),Z5182,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2342,(R Z6442 u85 85),Z2342,Z2342⟩,⟨(R Z3184 u64 64),(R (R Z7103 u52 52) u85 85),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨Z726,Z4460,Z726,Z726⟩,⟨Z1520,Z5431,Z1520,Z1520⟩,⟨(R u34 Z2547 34),(R (R Z6770 u4 4) u35 35),(R u34 Z2547 34),(R u34 Z2547 34)⟩,⟨Z3382,(R Z7279 u52 52),Z3382,Z3382⟩⟩,⟨⟨Z932,Z4688,Z932,Z932⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5807,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2771,Z6887,Z2771,Z2771⟩,⟨Z3641,(R (R (R Z7419 u52 52) u80 80) u85 85),Z3641,Z3641⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32029 ok32029)
