import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s31978 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440955) (lf 57349) (lf 57349)) (node (lf 125906229469349) (lf 9297870667660967264284) (lf 125906229469349) (lf 125906229469349)) (node (lf 8486466157489704943750) (lf 1112516664597741638) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 8255283307)) (node (node (lf 1206988890263601156) (lf 13087506460) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 1417261) (lf 9298167911833444024360) (lf 1417261) (lf 1417261)) (node (lf 134155184283858) (lf 96766418878476) (lf 134155184283858) (lf 134155184283858)) (lf 141303419363505)) (node (node (lf 3825475609) (lf 1144021520621748288) (lf 3825475609) (lf 3825475609)) (node (lf 1080969475564880040) (lf 1080989269122383956) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 9298154428528259072156) (lf 8560280123490093989908) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 16980599019)) (node (node (lf 105014166282383) (lf 138550008840236) (lf 105014166282383) (lf 105014166282383)) (node (lf 8389091357) (lf 98415820800014) (lf 8389091357) (lf 8389091357)) (node (lf 59930162520101) (lf 17180917840) (lf 59930162520101) (lf 59930162520101)) (lf 141304224751857))) (node (node (node (lf 1597575) (lf 3342673) (lf 1597575) (lf 1597575)) (node (lf 11342766215) (lf 8486276978811053899804) (lf 11342766215) (lf 11342766215)) (node (lf 12175328519692063621130) (lf 1112518865231642718) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 1639378441399517284)) (node (node (lf 113261375897743) (lf 16644595832) (lf 113261375897743) (lf 113261375897743)) (node (lf 15906218125) (lf 8264952087519248678956) (lf 15906218125) (lf 15906218125)) (node (lf 6510272597) (lf 1152998479011381260) (lf 6510272597) (lf 6510272597)) (lf 2056439)) (node (node (lf 14698143901) (lf 1144037463741677664) (lf 14698143901) (lf 14698143901)) (node (lf 1098979476296319140) (lf 806222407751811080) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 140202833862815) (lf 1044923081460154400) (lf 140202833862815) (lf 140202833862815)) (lf 141304224719085)) (node (node (lf 87046201075363972919820312) (lf 123158187999296) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 4362592303) (lf 16577200160) (lf 4362592303) (lf 4362592303)) (node (lf 1062977070778040484) (lf 990900775847329862) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3178761))) (node (node (node (lf 11074117765) (lf 3408231) (lf 11074117765) (lf 11074117765)) (node (lf 97318121824421) (lf 8265105201110486532124) (lf 97318121824421) (lf 97318121824421)) (node (lf 1695823) (lf 90169080578056) (lf 1695823) (lf 1695823)) (lf 9298240007368016167084)) (node (node (lf 83418980840614172431630340) (lf 1026927928699289640) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 105015240155279) (lf 9371909854331165917228) (lf 105015240155279) (lf 105015240155279)) (node (lf 794649) (lf 120955809267726) (lf 794649) (lf 794649)) (lf 7852564533)) (node (node (lf 2214830093) (lf 94568200896536) (lf 2214830093) (lf 2214830093)) (node (lf 2023591) (lf 806222408020246540) (lf 2023591) (lf 2023591)) (node (lf 8657838175) (lf 130852890460196) (lf 8657838175) (lf 8657838175)) (lf 141304358887647)) (node (node (lf 8265006124671624773784) (lf 16107995236) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 4362543153) (lf 98418102501424) (lf 4362543153) (lf 4362543153)) (node (lf 9076870068535266394278) (lf 1071986461069115472) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3326223))) (node (node (node (lf 13355901063) (lf 3252619) (lf 13355901063) (lf 13355901063)) (node (lf 6789194545579406164104) (lf 1080989265498505246) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 16040714383) (lf 1044909887320621064) (lf 16040714383) (lf 16040714383)) (lf 140203907735759)) (node (node (lf 1237015) (lf 131954483036212) (lf 1237015) (lf 1237015)) (node (lf 11215908654132681343016) (lf 1080969475765305396) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1810525) (lf 96766955749396) (lf 1810525) (lf 1810525)) (lf 2023655)) (node (node (lf 121506572181645) (lf 138549069316126) (lf 121506572181645) (lf 121506572181645)) (node (lf 16711622825) (lf 999897532962947084) (lf 16711622825) (lf 16711622825)) (node (lf 123710025212065) (lf 990888681219424304) (lf 123710025212065) (lf 123710025212065)) (lf 70927023611969)) (node (node (lf 55528894341157) (lf 1080958478769815576) (lf 55528894341157) (lf 55528894341157)) (node (lf 1153027620231119008) (lf 16577708126) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 136905372803303) (lf 3260709)))) (node (node (node (node (lf 90119) (lf 3326269) (lf 90119) (lf 90119)) (node (lf 125906229436549) (lf 6862945485923151052828) (lf 125906229436549) (lf 125906229436549)) (node (lf 860231) (lf 135804584968272) (lf 860231) (lf 860231)) (lf 15906726115)) (node (node (lf 94568470126724) (lf 13087653934) (lf 94568470126724) (lf 94568470126724)) (node (lf 3288702989) (lf 1080990365681238056) (lf 3288702989) (lf 3288702989)) (node (lf 134155184283796) (lf 120955675049996) (lf 134155184283796) (lf 134155184283796)) (lf 141303419314353)) (node (node (lf 88520954912905) (lf 1135023667417153620) (lf 88520954912905) (lf 88520954912905)) (node (lf 483379) (lf 1135039062526099552) (lf 483379) (lf 483379)) (node (lf 53332690034719) (lf 792721500716531744) (lf 53332690034719) (lf 53332690034719)) (lf 17114816731)) (node (node (lf 14966579351) (lf 16107552814) (lf 14966579351) (lf 14966579351)) (node (lf 4362444829) (lf 1044933529370951694) (lf 4362444829) (lf 4362444829)) (node (lf 107598678076773038304280612) (lf 130856648556636) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 141304224686273))) (node (node (node (lf 873787397950718084) (lf 3277149) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 11745419399) (lf 9371720694350722990108) (lf 11745419399) (lf 11745419399)) (node (lf 1925325) (lf 630578719991365640) (lf 1925325) (lf 1925325)) (lf 1639378441399468076)) (node (node (lf 10134659219) (lf 878307490654584856) (lf 10134659219) (lf 10134659219)) (node (lf 130303739076749) (lf 9150422824656682041388) (lf 130303739076749) (lf 130303739076749)) (node (lf 794711) (lf 8781650055176219508748) (lf 794711) (lf 794711)) (lf 2056419)) (node (node (lf 12550660243) (lf 1135032463510175844) (lf 12550660243) (lf 12550660243)) (node (lf 1515699) (lf 806241099449761800) (lf 1515699) (lf 1515699)) (node (lf 9371954918371161194702) (lf 8191345248612301635616) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 9445872513900345131228)) (node (node (lf 88521357631641) (lf 138551351017536) (lf 88521357631641) (lf 88521357631641)) (node (lf 8523341855) (lf 1112518861070893088) (lf 8523341855) (lf 8523341855)) (node (lf 1892455) (lf 1153030364848586822) (lf 1892455) (lf 1892455)) (lf 3293449))) (node (node (node (lf 1006706695) (lf 3244397) (lf 1006706695) (lf 1006706695)) (node (lf 128104984289447) (lf 9150593952646429409308) (lf 128104984289447) (lf 128104984289447)) (node (lf 5436465167) (lf 108860778528776) (lf 5436465167) (lf 5436465167)) (lf 9298240007367613317292)) (node (node (lf 99516339626131) (lf 1116999921246863400) (lf 99516339626131) (lf 99516339626131)) (node (lf 16040452263) (lf 9371954890327439704108) (lf 16040452263) (lf 16040452263)) (node (lf 6376104027) (lf 130851414065166) (lf 6376104027) (lf 6376104027)) (lf 16712114357)) (node (node (lf 51129237020685) (lf 16107372568) (lf 51129237020685) (lf 51129237020685)) (node (lf 4362543157) (lf 1112477078286237708) (lf 4362543157) (lf 4362543157)) (node (lf 70925010329633) (lf 1071946878650286116) (lf 70925010329633) (lf 70925010329633)) (lf 140203773386943)) (node (node (lf 1335331) (lf 16644964472) (lf 1335331) (lf 1335331)) (node (lf 8657575969) (lf 13288529990) (lf 8657575969) (lf 8657575969)) (node (lf 1908841) (lf 9445732885811436437596) (lf 1908841) (lf 1908841)) (lf 3277077))) (node (node (node (lf 92919001325703) (lf 3187075) (lf 92919001325703) (lf 92919001325703)) (node (lf 8560118009301034107016) (lf 7084324435803647606824) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 14698586323) (lf 78074720927756) (lf 14698586323) (lf 14698586323)) (lf 140203773452463)) (node (node (lf 14429659287) (lf 878307492936286266) (lf 14429659287) (lf 14429659287)) (node (lf 132503030849709) (lf 1135039059573309492) (lf 132503030849709) (lf 132503030849709)) (node (lf 12839492374438441861148) (lf 120956211920916) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 141303956283625)) (node (node (lf 52229017165847) (lf 105564391079976) (lf 52229017165847) (lf 52229017165847)) (node (lf 1414197357364863026) (lf 1112518859728715788) (lf 1414197357364863026) (lf 1414197357364863026)) (node (lf 123709958095008) (lf 13288210502) (lf 123709958095008) (lf 123709958095008)) (lf 70926620958785)) (node (node (lf 88255274414894044026257412) (lf 8265006119719660945432) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 581699) (lf 16577790056) (lf 581699) (lf 581699)) (lf 132506789388457) (lf 3522857)))) (node (node (node (node (lf 286739) (lf 3162439) (lf 286739) (lf 286739)) (node (lf 8412526037914533249156) (lf 6420241642551826022428) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 663561) (lf 135805524607056) (lf 663561) (lf 663561)) (lf 16846282987)) (node (node (lf 918828892453707908) (lf 14228676692) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 7315234853) (lf 1135039058768003112) (lf 7315234853) (lf 7315234853)) (node (lf 122609976631447) (lf 130851279847436) (lf 122609976631447) (lf 122609976631447)) (lf 1153054011597586608)) (node (node (lf 6789122479188201341064) (lf 131955758227542) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1466515) (lf 9150621013826612281444) (lf 1466515) (lf 1466515)) (node (lf 69825364451359) (lf 122056528871456) (lf 69825364451359) (lf 69825364451359)) (lf 2072701)) (node (node (lf 122608365592719) (lf 16107601972) (lf 122608365592719) (lf 122608365592719)) (node (lf 8389042221) (lf 806234503185203220) (lf 8389042221) (lf 8389042221)) (node (lf 130307766132963) (lf 130856782774366) (lf 130307766132963) (lf 130307766132963)) (lf 9482770506747171700960))) (node (node (node (lf 2483101701) (lf 3277151) (lf 2483101701) (lf 2483101701)) (node (lf 1384489) (lf 8264952078723155656732) (lf 1384489) (lf 1384489)) (node (lf 1794243) (lf 8781289765007005958152) (lf 1794243) (lf 1794243)) (lf 132507057823949)) (node (node (lf 1728659) (lf 1144021517937393688) (lf 1728659) (lf 1728659)) (node (lf 61027123585039) (lf 9150449846254446313516) (lf 61027123585039) (lf 61027123585039)) (node (lf 8120885273) (lf 87970459942926) (lf 8120885273) (lf 8120885273)) (lf 1859763)) (node (node (lf 119857371906194) (lf 1135033563021803622) (lf 119857371906194) (lf 119857371906194)) (node (lf 2023609) (lf 16577003528) (lf 2023609) (lf 2023609)) (node (lf 9371954918370892693662) (lf 7305703376888051138596) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 1139548161054703836)) (node (node (lf 123705863954585) (lf 138552693194836) (lf 123705863954585) (lf 123705863954585)) (node (lf 17114341567) (lf 891811143516471332) (lf 17114341567) (lf 17114341567)) (node (lf 131407277777123) (lf 1062970465587003472) (lf 131407277777123) (lf 131407277777123)) (lf 3260685))) (node (node (node (lf 4764852231) (lf 3162479) (lf 4764852231) (lf 4764852231)) (node (lf 128104984289445) (lf 9298275991627431346204) (lf 128104984289445) (lf 128104984289445)) (node (lf 7449862223) (lf 127552476479496) (lf 7449862223) (lf 7449862223)) (lf 13503584176538450182222)) (node (node (lf 117110136316053) (lf 131954482970668) (lf 117110136316053) (lf 117110136316053)) (node (lf 131403384938639) (lf 1117024660526923820) (lf 131403384938639) (lf 131403384938639)) (node (lf 14832853203) (lf 1062927584633421838) (lf 14832853203) (lf 14832853203)) (lf 16443547861)) (node (node (lf 10805813389) (lf 105563585773596) (lf 10805813389) (lf 10805813389)) (node (lf 12953526453) (lf 9396215820) (lf 12953526453) (lf 12953526453)) (node (lf 70925010313297) (lf 11811815472) (lf 70925010313297) (lf 70925010313297)) (lf 9445881518900173848766)) (node (node (lf 1368227) (lf 139654620758136) (lf 1368227) (lf 1368227)) (node (lf 141300197744817) (lf 974928) (lf 141300197744817) (lf 141300197744817)) (lf 8121032807) (lf 3178785))) (node (node (node (lf 92368171745412) (lf 3383707) (lf 92368171745412) (lf 92368171745412)) (node (lf 12550774947) (lf 7084360464600666636328) (lf 12550774947) (lf 12550774947)) (node (lf 14698569875) (lf 666609716033650700) (lf 14698569875) (lf 14698569875)) (lf 9372026984762365821102)) (node (node (lf 14429708439) (lf 1144021520219095098) (lf 14429708439) (lf 14429708439)) (node (lf 106114751766697) (lf 8486529196882861523002) (lf 106114751766697) (lf 106114751766697)) (node (lf 139103322218709) (lf 130851816718356) (lf 139103322218709) (lf 139103322218709)) (lf 1153058410315284664)) (node (node (lf 52231030431759) (lf 136350717116456) (lf 52231030431759) (lf 52231030431759)) (node (lf 4362559533) (lf 806225706689396750) (lf 4362559533) (lf 4362559533)) (node (lf 6913040483) (lf 129755660517446) (lf 6913040483) (lf 6913040483)) (lf 141304359002361)) (node (node (lf 125905424130211) (lf 9150548914451132366872) (lf 125905424130211) (lf 125905424130211)) (node (lf 1630279) (lf 16577822828) (lf 1630279) (lf 1630279)) (lf 9150666052579048063144) (lf 3260721)))) (node (node (node (node (lf 1335429) (lf 3293515) (lf 1335429) (lf 1335429)) (node (lf 6912548903) (lf 7822194192156302082076) (lf 6912548903) (lf 6912548903)) (node (lf 745551) (lf 140754065293392) (lf 745551) (lf 745551)) (lf 1941613)) (node (node (lf 9961593105864873598986) (lf 15436636262) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 11879686285) (lf 9150368781461153497132) (lf 11879686285) (lf 11879686285)) (node (lf 1108007568553951382) (lf 999876089399083020) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 2056437)) (node (node (lf 828750302635278472) (lf 1035951072684589152) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 101716973625493) (lf 1144050660901109880) (lf 101716973625493) (lf 101716973625493)) (node (lf 105785658228184424664121374) (lf 140748226822176) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 8389501021)) (node (node (lf 53330676293663) (lf 123157785346106) (lf 53330676293663) (lf 53330676293663)) (node (lf 11658900736126495391788) (lf 990890334245060628) (lf 11658900736126495391788) (lf 11658900736126495391788)) (node (lf 130307766132901) (lf 140753058660456) (lf 130307766132901) (lf 130307766132901)) (lf 9482770504547611443392))) (node (node (node (lf 9463472261) (lf 3391845) (lf 9463472261) (lf 9463472261)) (node (lf 57727112224777) (lf 7896071240443822080028) (lf 57727112224777) (lf 57727112224777)) (node (lf 15906611405) (lf 666607517010395144) (lf 15906611405) (lf 15906611405)) (lf 132507057627309)) (node (node (lf 46732801187861) (lf 878304193193394216) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879702671) (lf 9150539918246993887276) (lf 11879702671) (lf 11879702671)) (node (lf 991317) (lf 96766553096206) (lf 991317) (lf 991317)) (lf 8389599349)) (node (node (lf 1286173) (lf 1135043458626453624) (lf 1286173) (lf 1286173)) (node (lf 1564839) (lf 1044933528968298504) (lf 1564839) (lf 1564839)) (node (lf 53332690051153) (lf 120957285662756) (lf 53332690051153) (lf 53332690051153)) (lf 115457138711704186634747966)) (node (node (lf 123708011454621) (lf 136354475212896) (lf 123708011454621) (lf 123708011454621)) (node (lf 12819226783) (lf 1071955128611618852) (lf 12819226783) (lf 12819226783)) (node (lf 128108608413863) (lf 1062971565098647632) (lf 128108608413863) (lf 128108608413863)) (lf 3211535))) (node (node (node (lf 13355786375) (lf 3309935) (lf 13355786375) (lf 13355786375)) (node (lf 101716705222793) (lf 8264916051025648255006) (lf 101716705222793) (lf 101716705222793)) (node (lf 16040714439) (lf 891787498379329544) (lf 16040714439) (lf 16040714439)) (lf 140203907735787)) (node (node (lf 7822230220957885309074) (lf 1116999921649516590) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 26941189365801) (lf 1080987067548958766) (lf 26941189365801) (lf 26941189365801)) (node (lf 16846151899) (lf 87970862596116) (lf 16846151899) (lf 16846151899)) (lf 1040503)) (node (node (lf 14832345229) (lf 16107405340) (lf 14832345229) (lf 14832345229)) (node (lf 12953526441) (lf 98415686582284) (lf 12953526441) (lf 12953526441)) (node (lf 6510223393) (lf 129754184122416) (lf 6510223393) (lf 6510223393)) (lf 70927023841377)) (node (node (lf 29140078370853) (lf 8264843990133075312664) (lf 29140078370853) (lf 29140078370853)) (node (lf 141300197695649) (lf 14764925020) (lf 141300197695649) (lf 141300197695649)) (lf 66527500738601) (lf 3293473))) (node (node (node (lf 106507) (lf 3277185) (lf 106507) (lf 106507)) (node (lf 128654538801314) (lf 7084387486198430908456) (lf 128654538801314) (lf 128654538801314)) (node (lf 6241820693) (lf 720652911562194956) (lf 6241820693) (lf 6241820693)) (lf 141303419363565)) (node (node (lf 18143619751945) (lf 1026927930309902400) (lf 18143619751945) (lf 18143619751945)) (node (lf 864788446912544936) (lf 1117024661869101120) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 9298167940976811344076) (lf 1044916484390387732) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 8389615675)) (node (node (lf 12819112095) (lf 116559775957036) (lf 12819112095) (lf 12819112095)) (node (lf 3959857181) (lf 806241099852414990) (lf 3959857181) (lf 3959857181)) (node (lf 15772475619) (lf 14898937936) (lf 15772475619) (lf 15772475619)) (lf 141304358969585)) (node (node (lf 99517413531813) (lf 6346391615862070296604) (lf 99517413531813) (lf 99517413531813)) (node (lf 1035945575865442498) (lf 17181892736) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 1117024664621449384) (lf 3359031))))) (node (node (node (node (node (lf 155653) (lf 3195197) (lf 155653) (lf 155653)) (node (lf 125905424130181) (lf 9371657643955939688476) (lf 125905424130181) (lf 125905424130181)) (node (lf 663623) (lf 1112519963132674118) (lf 663623) (lf 663623)) (lf 7449960547)) (node (node (lf 1206988891270258698) (lf 13087522846) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 3288703013) (lf 8486529186987256873000) (lf 3288703013) (lf 3288703013)) (node (lf 120960574963860) (lf 792710505600253964) (lf 120960574963860) (lf 120960574963860)) (lf 141303419347177)) (node (node (lf 88520954929301) (lf 1008922877850550356) (lf 88520954929301) (lf 88520954929301)) (node (lf 1080969475564863656) (lf 9150593984532266614870) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 9298167940976408625308) (lf 9445723839029763080212) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 16980599003)) (node (node (lf 122606352326799) (lf 139649520484396) (lf 122606352326799) (lf 122606352326799)) (node (lf 4362510381) (lf 135799216144398) (lf 4362510381) (lf 4362510381)) (node (lf 59930430971941) (lf 122060555403356) (lf 59930430971941) (lf 59930430971941)) (lf 141304224751841))) (node (node (node (lf 1335443) (lf 3178845) (lf 1335443) (lf 1335443)) (node (lf 15503532199) (lf 1080958479038251036) (lf 15503532199) (lf 15503532199)) (node (lf 1695949) (lf 1153057309863182440) (lf 1695949) (lf 1695949)) (lf 1639370194860933164)) (node (node (lf 927837191354310790) (lf 16913031292) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 97318390243469) (lf 1080962878158569516) (lf 97318390243469) (lf 97318390243469)) (node (lf 712789) (lf 8191345237617185357836) (lf 712789) (lf 712789)) (lf 2023651)) (node (node (lf 12550643859) (lf 1035953271707844708) (lf 12550643859) (lf 12550643859)) (node (lf 1098979476296319124) (lf 806225706286743560) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 140202699612375) (lf 1062937480238071840) (lf 140202699612375) (lf 140202699612375)) (lf 141304224719069)) (node (node (lf 10625756967207516225564) (lf 125357211287616) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 8523358271) (lf 1112497970349654048) (lf 8523358271) (lf 8523358271)) (node (lf 1099005867797004452) (lf 999907975236288582) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3211529))) (node (node (node (lf 11074183301) (lf 3457383) (lf 11074183301) (lf 11074183301)) (node (lf 92919941079177) (lf 1080981568782778396) (lf 92919941079177) (lf 92919941079177)) (node (lf 5436465223) (lf 738665111048454152) (lf 5436465223) (lf 5436465223)) (lf 8855504637150434525356)) (node (node (lf 83418980840616371454885892) (lf 1035935127954047016) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 131404458762415) (lf 8412724198492798189612) (lf 131404458762415) (lf 131404458762415)) (node (lf 8120967193) (lf 122055320911886) (lf 8120967193) (lf 8120967193)) (lf 16980582645)) (node (node (lf 51129505521677) (lf 105563317338136) (lf 51129505521677) (lf 51129505521677)) (node (lf 2023575) (lf 1112467182681440268) (lf 2023575) (lf 2023575)) (node (lf 6510338081) (lf 140748495257636) (lf 6510338081) (lf 6510338081)) (lf 141304358887615)) (node (node (lf 1008911880453079196) (lf 16108011622) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 4362543137) (lf 990890336124108848) (lf 4362543137) (lf 4362543137)) (node (lf 9076843046387410583718) (lf 1153051255569743952) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3178773))) (node (node (node (lf 13356032135) (lf 3375481) (lf 13356032135) (lf 13356032135)) (node (lf 8560118009301034123428) (lf 1080990365010149406) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1071978770998018190) (lf 1062924286098538504) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 140203907735727)) (node (node (lf 10268893331) (lf 1116999922052169780) (lf 10268893331) (lf 10268893331)) (node (lf 1369121227842879528) (lf 9298023803242437673012) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 53332555767837) (lf 792714903646765076) (lf 53332555767837) (lf 53332555767837)) (lf 2023639)) (node (node (lf 990879889489035404) (lf 94569274638376) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 16711622809) (lf 1112511163147206668) (lf 16711622809) (lf 16711622809)) (node (lf 141302345490593) (lf 999895880608383024) (lf 141302345490593) (lf 141302345490593)) (lf 70926889590881)) (node (node (lf 88253503491431971867082756) (lf 9150359763266782461976) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1153027620231053472) (lf 15570108467) (lf 1153027620231053472) (lf 1153027620231053472)) (lf 132506789404841) (lf 3309861)))) (node (node (node (node (lf 155655) (lf 3350935) (lf 155655) (lf 155655)) (node (lf 6641602578041397330052) (lf 7084306414808068325404) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 581641) (lf 127555362160720) (lf 581641) (lf 581641)) (lf 16846266603)) (node (node (lf 112160656171140) (lf 13087703092) (lf 112160656171140) (lf 112160656171140)) (node (lf 7315267629) (lf 9150620980841263448104) (lf 7315267629) (lf 7315267629)) (node (lf 1761367) (lf 122055186694156) (lf 1761367) (lf 1761367)) (lf 1085498367919587504)) (node (node (lf 101715631349909) (lf 1144030866671910996) (lf 101715631349909) (lf 101715631349909)) (node (lf 1482931) (lf 1144046261780856928) (lf 1482931) (lf 1482931)) (node (lf 69825498701911) (lf 108862389141536) (lf 69825498701911) (lf 69825498701911)) (lf 17114816699)) (node (node (lf 12819095695) (lf 102266661453876) (lf 12819095695) (lf 12819095695)) (node (lf 8389140525) (lf 1062947927880466446) (lf 8389140525) (lf 8389140525)) (node (lf 13134568226422340206628) (lf 140752253354076) (lf 13134568226422340206628) (lf 13134568226422340206628)) (lf 141304224555201))) (node (node (node (lf 1089541) (lf 3293533) (lf 1089541) (lf 1089541)) (node (lf 15503581351) (lf 7084360458003596869660) (lf 15503581351) (lf 15503581351)) (node (lf 1695939) (lf 9445363544462503018504) (lf 1695939) (lf 1695939)) (lf 139104396091627)) (node (node (lf 1220755) (lf 963877532842246168) (lf 1220755) (lf 1220755)) (node (lf 1062946280693858444) (lf 9297996777246626889772) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 8120967255) (lf 9445777877827245113356) (lf 8120967255) (lf 8120967255)) (lf 2056403)) (node (node (lf 14698143891) (lf 1144039662764933220) (lf 14698143891) (lf 14698143891)) (node (lf 1564857) (lf 9127223304) (lf 1564857) (lf 1564857)) (node (lf 8265145767599913156766) (lf 9445723845626832846880) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 1153060609606975724)) (node (node (lf 106113677910173) (lf 139650862661696) (lf 106113677910173) (lf 106113677910173)) (node (lf 12953575611) (lf 1071955128343183392) (lf 12953575611) (lf 12953575611)) (node (lf 61029942616135) (lf 8781650087062056714310) (lf 61029942616135) (lf 61029942616135)) (lf 3178765))) (node (node (node (lf 4764803079) (lf 3260781) (lf 4764803079) (lf 4764803079)) (node (lf 128104447402121) (lf 9371954881531346681884) (lf 128104447402121) (lf 128104447402121)) (node (lf 6375989319) (lf 9127460872) (lf 6375989319) (lf 6375989319)) (lf 1957999)) (node (node (lf 99516339658901) (lf 1135014319756378152) (lf 99516339658901) (lf 99516339658901)) (node (lf 12819226767) (lf 8486529189186280128556) (lf 12819226767) (lf 12819226767)) (node (lf 6376087635) (lf 140747018862606) (lf 6376087635) (lf 6376087635)) (lf 16980549861)) (node (node (lf 6241361941) (lf 94568469331996) (lf 6241361941) (lf 6241361941)) (node (lf 8120639541) (lf 1112485874379390988) (lf 8120639541) (lf 8120639541)) (node (lf 6510321745) (lf 8191345250811324891172) (lf 6510321745) (lf 6510321745)) (lf 9445881521099734106334)) (node (node (lf 11208532131) (lf 16913399932) (lf 11208532131) (lf 11208532131)) (node (lf 70922862469153) (lf 16577511494) (lf 70922862469153) (lf 70922862469153)) (lf 66527500755045) (lf 3293461))) (node (node (node (lf 92919001325701) (lf 3219847) (lf 92919001325701) (lf 92919001325701)) (node (lf 11745468579) (lf 8412490009113151242280) (lf 11745468579) (lf 11745468579)) (node (lf 14295916691) (lf 639588118269378572) (lf 14295916691) (lf 14295916691)) (lf 9372026984762366017742)) (node (node (lf 10671546515) (lf 1008913531397734458) (lf 10671546515) (lf 10671546515)) (node (lf 106114751783081) (lf 1144046258828066868) (lf 106114751783081) (lf 106114751783081)) (node (lf 12839492372788973043740) (lf 122055723565076) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 141303956185273)) (node (node (lf 52229017165839) (lf 123156577386536) (lf 52229017165839) (lf 52229017165839)) (node (lf 1564859) (lf 1071955127001006092) (lf 1564859) (lf 1564859)) (node (lf 1153045214564941984) (lf 120959567364166) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 14167680482238421467232)) (node (node (lf 88255274414894044227608580) (lf 8265096191712208519192) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1630403) (lf 15838576691) (lf 1630403) (lf 1630403)) (lf 136904835899561) (lf 3359023)))) (node (node (node (node (lf 548883) (lf 3408201) (lf 548883) (lf 548883)) (node (lf 8412526040113556504708) (lf 6641602571436743295004) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7047094281) (lf 130853897093200) (lf 7047094281) (lf 7047094281)) (lf 1958123)) (node (node (lf 1171471) (lf 14362894422) (lf 1171471) (lf 1171471)) (node (lf 59926403915789) (lf 1144046258022760488) (lf 59926403915789) (lf 59926403915789)) (node (lf 118211661586583) (lf 140746884644876) (lf 118211661586583) (lf 118211661586583)) (lf 958563)) (node (node (lf 720660063086346376) (lf 1117010368419266646) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1482805) (lf 1117024664285020260) (lf 1482805) (lf 1482805)) (node (lf 69825364418591) (lf 127554087092256) (lf 69825364418591) (lf 69825364418591)) (lf 70926889492573)) (node (node (lf 8191210140627843072142) (lf 138550545711156) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8389042205) (lf 9932529684) (lf 8389042205) (lf 8389042205)) (node (lf 128108474425509) (lf 140752387571806) (lf 128108474425509) (lf 128108474425509)) (lf 9482770506747171700928))) (node (node (node (lf 1409392645) (lf 3293535) (lf 1409392645) (lf 1409392645)) (node (lf 31339370061861) (lf 9371756723147742019612) (lf 31339370061861) (lf 31339370061861)) (node (lf 1925315) (lf 6051198663690790535176) (lf 1925315) (lf 1925315)) (lf 132507057823917)) (node (node (lf 1220629) (lf 878307490923020316) (lf 1220629) (lf 1220629)) (node (lf 11142112670088899641358) (lf 9298023798844391161900) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 794709) (lf 720654011073822734) (lf 794709) (lf 794709)) (lf 1728691)) (node (node (lf 119859250970780) (lf 136355549569144) (lf 119859250970780) (lf 119859250970780)) (node (lf 1564851) (lf 891811141637423112) (lf 1564851) (lf 1564851)) (node (lf 9371950412022486253726) (lf 792723699739787300) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 1153060609204256988)) (node (node (lf 123708011454623) (lf 16107880534) (lf 123708011454623) (lf 123708011454623)) (node (lf 12819325103) (lf 98417297195044) (lf 12819325103) (lf 12819325103)) (node (lf 128108608643271) (lf 1071977664975962192) (lf 128108608643271) (lf 128108608643271)) (lf 3293453))) (node (node (node (lf 9597689991) (lf 3211631) (lf 9597689991) (lf 9597689991)) (node (lf 101716168319113) (lf 9372062967922403770396) (lf 101716168319113) (lf 101716168319113)) (node (lf 6375989263) (lf 129751499767816) (lf 6375989263) (lf 6375989263)) (lf 13503516619794991923246)) (node (node (lf 117110136348821) (lf 1116999921515298860) (lf 117110136348821) (lf 117110136348821)) (node (lf 131404458745999) (lf 9298276000423524368428) (lf 131404458745999) (lf 131404458745999)) (node (lf 16846135515) (lf 1071934784022380558) (lf 16846135515) (lf 16846135515)) (lf 16443547829)) (node (node (lf 14832378013) (lf 116558702215196) (lf 14832378013) (lf 14832378013)) (node (lf 12416622761) (lf 16577036300) (lf 12416622761) (lf 12416622761)) (node (lf 53332555735073) (lf 120958090969136) (lf 53332555735073) (lf 53332555735073)) (lf 9408965512754617893054)) (node (node (lf 15235080355) (lf 139654889193596) (lf 15235080355) (lf 15235080355)) (node (lf 141300197744801) (lf 2023504) (lf 141300197744801) (lf 141300197744801)) (lf 66527500754985) (lf 3211553))) (node (node (node (lf 756688309476966532) (lf 3408255) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 15772115117) (lf 8264952085320225423400) (lf 15772115117) (lf 15772115117)) (node (lf 8043744303020015894674) (lf 8559955859918876213260) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 9372026984762097385646)) (node (node (lf 14429642887) (lf 954870336271843392) (lf 14429642887) (lf 14429642887)) (node (lf 132503030833321) (lf 9298194943326812946490) (lf 132503030833321) (lf 132503030833321)) (node (lf 123709890928797) (lf 140747421515796) (lf 123709890928797) (lf 123709890928797)) (lf 1121531563521933496)) (node (node (lf 86441664369572614550765582) (lf 98967589650476) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 4362559517) (lf 806232303759261710) (lf 4362559517) (lf 4362559517)) (node (lf 15504023779) (lf 130855172161606) (lf 15504023779) (lf 15504023779)) (lf 141304359002353)) (node (node (lf 99517413499043) (lf 9150593950447406153752) (lf 99517413499043) (lf 99517413499043)) (node (lf 6912925767) (lf 15973376110) (lf 6912925767) (lf 6912925767)) (lf 1080992019110461608) (lf 3309873)))) (node (node (node (node (lf 1597573) (lf 3178833) (lf 1597573) (lf 1597573)) (node (lf 6912598055) (lf 7895981168451274506268) (lf 6912598055) (lf 6912598055)) (node (lf 876623) (lf 999920075568562268) (lf 876623) (lf 876623)) (lf 68726792478821)) (node (node (lf 95668115988614) (lf 1966091) (lf 95668115988614) (lf 95668115988614)) (node (lf 15906250925) (lf 6862999537914772619308) (lf 15906250925) (lf 15906250925)) (node (lf 1108003719927611542) (lf 1044912086343876620) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 2007267)) (node (node (lf 828750302635262088) (lf 131956429316192) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 134702591025317) (lf 1144052859924365436) (lf 134702591025317) (lf 134702591025317)) (node (lf 105785658228184424395685918) (lf 891800692518862880) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 141304224768237)) (node (node (lf 53330676293661) (lf 16107651130) (lf 53330676293661) (lf 53330676293661)) (node (lf 11658900736126495326236) (lf 10737836064) (lf 11658900736126495326236) (lf 11658900736126495326236)) (node (lf 134705812644005) (lf 130857722298476) (lf 134705812644005) (lf 134705812644005)) (lf 9482761497348356702400))) (node (node (node (lf 10000343173) (lf 3424613) (lf 10000343173) (lf 10000343173)) (node (lf 57727649128457) (lf 1080969474154692636) (lf 57727649128457) (lf 57727649128457)) (node (lf 14832738445) (lf 8191020976244990836744) (lf 14832738445) (lf 14832738445)) (lf 139104127590605)) (node (node (lf 83417800140907063963435012) (lf 878307491728326696) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16040468655) (lf 9298113870836938735660) (lf 16040468655) (lf 16040468655)) (node (lf 696345) (lf 8781442890692871716878) (lf 696345) (lf 696345)) (lf 8121131061)) (node (node (lf 18143888187405) (lf 1144050657881211000) (lf 18143888187405) (lf 18143888187405)) (node (lf 1564823) (lf 1062947927477813256) (lf 1564823) (lf 1564823)) (node (lf 70925010329693) (lf 122056797306916) (lf 70925010329693) (lf 70925010329693)) (lf 115457138711704186634616894)) (node (node (lf 123708011454617) (lf 138553498501216) (lf 123708011454617) (lf 123708011454617)) (node (lf 17114325167) (lf 12013928496) (lf 17114325167) (lf 17114325167)) (node (lf 131407143526599) (lf 1071978764487606352) (lf 131407143526599) (lf 131407143526599)) (lf 3244303))) (node (node (node (lf 10134610055) (lf 3342703) (lf 10134610055) (lf 10134610055)) (node (lf 128105521225897) (lf 1080958479172468766) (lf 128105521225897) (lf 128105521225897)) (node (lf 13893165199) (lf 8560181037701221892104) (lf 13893165199) (lf 13893165199)) (lf 132507192090799)) (node (node (lf 7822230218758660702340) (lf 878304193998700596) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 35737416622121) (lf 7084387492795500675124) (lf 35737416622121) (lf 35737416622121)) (node (lf 1827035) (lf 720657309608706068) (lf 1827035) (lf 1827035)) (lf 974951)) (node (node (lf 88521223348365) (lf 136349911810076) (lf 88521223348365) (lf 88521223348365)) (node (lf 12953526425) (lf 990890333708189708) (lf 12953526425) (lf 12953526425)) (node (lf 8657838113) (lf 130853695766576) (lf 8657838113) (lf 8657838113)) (lf 70927023841345)) (node (node (lf 55528357437477) (lf 6641584554839210524696) (lf 55528357437477) (lf 55528357437477)) (node (lf 141300197630113) (lf 16577691740) (lf 141300197630113) (lf 141300197630113)) (lf 7047258153) (lf 3326241))) (node (node (node (lf 122891) (lf 3309953) (lf 122891) (lf 122891)) (node (lf 128655344124076) (lf 9297996775047603634216) (lf 128655344124076) (lf 128655344124076)) (node (lf 7852433429) (lf 90169349013516) (lf 7852433429) (lf 7852433429)) (lf 132507192107185)) (node (node (lf 2214797333) (lf 131954483134528) (lf 2214797333) (lf 2214797333)) (node (lf 8855301943827497320616) (lf 1135039060378615872) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 8265136760400524181660) (lf 1062930883168305172) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 8523833435)) (node (node (lf 14966595743) (lf 123156845821996) (lf 14966595743) (lf 14966595743)) (node (lf 8389091381) (lf 12013649934) (lf 8389091381) (lf 8389091381)) (node (lf 15504007331) (lf 15570108496) (lf 15504007331) (lf 15504007331)) (lf 141304358969537)) (node (node (lf 95119098552453) (lf 7895918118056491204636) (lf 95119098552453) (lf 95119098552453)) (node (lf 963883583311200390) (lf 108863664291910) (lf 963883583311200390) (lf 963883583311200390)) (lf 1925227) (lf 3408183))))) (node (node (node (node (node (lf 286725) (lf 3277117) (lf 286725) (lf 286725)) (node (lf 99517413499013) (lf 6346436651858344083484) (lf 99517413499013) (lf 99517413499013)) (node (lf 7047094343) (lf 1153030368271532102) (lf 7047094343) (lf 7047094343)) (lf 8255299691)) (node (node (lf 9887652997285959254020) (lf 13087604776) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 26941055082509) (lf 1080989266169593896) (lf 26941055082509) (lf 26941055082509)) (node (lf 1098999269653364884) (lf 108861046964236) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 132507057856689)) (node (node (lf 84122774184073) (lf 1026937276360065108) (lf 84122774184073) (lf 84122774184073)) (node (lf 1466419) (lf 1080990369439334496) (lf 1466419) (lf 1466419)) (node (lf 1826911) (lf 90170691190816) (lf 1826911) (lf 1826911)) (lf 16980598971)) (node (node (lf 122608365609119) (lf 116559910174766) (lf 122608365609119) (lf 122608365609119)) (node (lf 4362510365) (lf 990890333842407438) (lf 4362510365) (lf 4362510365)) (node (lf 64328745918501) (lf 127558113624156) (lf 64328745918501) (lf 64328745918501)) (lf 141304224751809))) (node (node (node (lf 1597587) (lf 3195229) (lf 1597587) (lf 1597587)) (node (lf 11745419427) (lf 9150359765465805717532) (lf 11745419427) (lf 11745419427)) (node (lf 1679555) (lf 1071986465699643500) (lf 1679555) (lf 1679555)) (lf 1639378441399517228)) (node (node (lf 1204243) (lf 17047249022) (lf 1204243) (lf 1204243)) (node (lf 130304007577765) (lf 9297969755648862617644) (lf 130304007577765) (lf 130304007577765)) (node (lf 8120885333) (lf 8560280119092047478796) (lf 8120885333) (lf 8120885333)) (lf 2023635)) (node (node (lf 14698127507) (lf 131956697751652) (lf 14698127507) (lf 14698127507)) (node (lf 1098977826827436180) (lf 806232303356608520) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 122610245099679) (lf 1071944679627030560) (lf 122610245099679) (lf 122610245099679)) (lf 141304224653533)) (node (node (lf 10625756967207516225560) (lf 16107700288) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 8523341883) (lf 1112510064977739808) (lf 8523341883) (lf 8523341883)) (node (lf 1099008066820260004) (lf 1044943972181082182) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3227913))) (node (node (node (lf 738671712145571973) (lf 3178861) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 128104447402149) (lf 9371909845535072895004) (lf 128104447402149) (lf 128104447402149)) (node (lf 6376005711) (lf 96766150443016) (lf 6376005711) (lf 6376005711)) (lf 9298240007368015970476)) (node (node (lf 83418980840616371656237060) (lf 131952670171176) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 131403519221903) (lf 1080987067414741036) (lf 131403519221903) (lf 131403519221903)) (node (lf 991257) (lf 127552879132686) (lf 991257) (lf 991257)) (lf 16712114405)) (node (node (lf 6241394717) (lf 116558433779736) (lf 6241394717) (lf 6241394717)) (node (lf 9076653869361316282518) (lf 806225706555179020) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 70925010329681) (lf 990882084149657636) (lf 70925010329681) (lf 70925010329681)) (lf 141304358756543)) (node (node (lf 1008911880453079192) (lf 136354877866086) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 4362477601) (lf 13288128563) (lf 4362477601) (lf 4362477601)) (node (lf 9076870068535266164902) (lf 1153052355081388112) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3195157))) (node (node (node (lf 1122313) (lf 3408249) (lf 1122313) (lf 1122313)) (node (lf 8560081976655523119240) (lf 6641602578033813061672) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 184724396580942) (lf 1071931485487497224) (lf 184724396580942) (lf 184724396580942)) (lf 132507191861423)) (node (node (lf 10671562903) (lf 1135014320561684532) (lf 10671562903) (lf 10671562903)) (node (lf 1369129474381430828) (lf 1080980470881746996) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 12839492374438441861204) (lf 108861583835156) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 8658034793)) (node (node (lf 1302559) (lf 98967321215016) (lf 1302559) (lf 1302559)) (node (lf 9150449853405299277976) (lf 1044933529236733964) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 141302345474209) (lf 1044931877553176624) (lf 141302345474209) (lf 141302345474209)) (lf 70926889590849)) (node (node (lf 88255274414894044227608610) (lf 1080959578281459736) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 9445602264933327044768) (lf 15570722920) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 136904835915945) (lf 3326245)))) (node (node (node (node (lf 286727) (lf 3375425) (lf 286727) (lf 286727)) (node (lf 8412526040113757855906) (lf 8486258964412544385052) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 7047012361) (lf 135805256138832) (lf 7047012361) (lf 7047012361)) (lf 1941739)) (node (node (lf 112161729912964) (lf 13087752250) (lf 112161729912964) (lf 112161729912964)) (node (lf 59926672416781) (lf 9298194933431208296488) (lf 59926672416781) (lf 59926672416781)) (node (lf 6376054855) (lf 127552744914956) (lf 6376054855) (lf 6376054855)) (lf 1153054011731837104)) (node (node (lf 101715094446217) (lf 1008923977362178134) (lf 101715094446217) (lf 101715094446217)) (node (lf 1532083) (lf 9372081019704308629600) (lf 1532083) (lf 1532083)) (node (lf 53332690001951) (lf 10738073632) (lf 53332690001951) (lf 53332690001951)) (lf 16846119099)) (node (node (lf 14966579343) (lf 105565196386356) (lf 14966579343) (lf 14966579343)) (node (lf 8389140509) (lf 1112518859862933518) (lf 8389140509) (lf 8389140509)) (node (lf 13134604255219359170596) (lf 127558247841886) (lf 13134604255219359170596) (lf 13134604255219359170596)) (lf 141303956250817))) (node (node (node (lf 872488965) (lf 3342685) (lf 872488965) (lf 872488965)) (node (lf 15503515783) (lf 7822230220953321111580) (lf 15503515783) (lf 15503515783)) (node (lf 1794255) (lf 78074452492296) (lf 1794255) (lf 1794255)) (lf 139104127639781)) (node (node (lf 14161191059) (lf 1008913529116033048) (lf 14161191059) (lf 14161191059)) (node (lf 1433647) (lf 8265006130714777223212) (lf 1433647) (lf 1433647)) (node (lf 991319) (lf 81373390077966) (lf 991319) (lf 991319)) (lf 2056371)) (node (node (lf 14698373279) (lf 131956831969382) (lf 14698373279) (lf 14698373279)) (node (lf 1515687) (lf 12013600776) (lf 1515687) (lf 1515687)) (node (lf 9371954918371161194654) (lf 9445732852826087604256) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 1153060609606975708)) (node (node (lf 123705863954589) (lf 117661971955796) (lf 123705863954589) (lf 123705863954589)) (node (lf 12953575599) (lf 12013830180) (lf 12953575599) (lf 12953575599)) (node (lf 108203214782563847118798886) (lf 999920069864292432) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3195149))) (node (node (node (lf 1543626759) (lf 3309933) (lf 1543626759) (lf 1543626759)) (node (lf 101716705222821) (lf 8486529180390187106332) (lf 101716705222821) (lf 101716705222821)) (node (lf 7449731143) (lf 120955406614536) (lf 7449731143) (lf 7449731143)) (lf 69826438324271)) (node (node (lf 117108525703317) (lf 1144021519011135528) (lf 117108525703317) (lf 117108525703317)) (node (lf 16040583343) (lf 9150611975841031946284) (lf 16040583343) (lf 16040583343)) (node (lf 8255168603) (lf 990869989521752078) (lf 8255168603) (lf 8255168603)) (lf 16980549845)) (node (node (lf 6241361933) (lf 98966515908636) (lf 6241361933) (lf 6241361933)) (node (lf 4362543145) (lf 9395658764) (lf 4362543145) (lf 4362543145)) (node (lf 8657838173) (lf 8781650068370359042084) (lf 8657838173) (lf 8657838173)) (lf 9445881521099734106302)) (node (node (lf 1351843) (lf 17047617662) (lf 1351843) (lf 1351843)) (node (lf 96718788228421268019740704) (lf 655411) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 7047274597) (lf 3326229))) (node (node (node (lf 756688309476966532) (lf 3416479) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 12550791341) (lf 8486276985408123666472) (lf 12550791341) (lf 12550791341)) (node (lf 14698602707) (lf 8781289767206029213708) (lf 14698602707) (lf 14698602707)) (lf 9372026984762366017710)) (node (node (lf 14429642899) (lf 1116999922454822970) (lf 14429642899) (lf 14429642899)) (node (lf 132503030849705) (lf 1080969476167958586) (lf 132503030849705) (lf 132503030849705)) (node (lf 12839492374438441811996) (lf 127553281785876) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 1153058410315284712)) (node (node (lf 52231030448159) (lf 126455112319016) (lf 52231030448159) (lf 52231030448159)) (node (lf 2056379) (lf 1112519959240359948) (lf 2056379) (lf 2056379)) (node (lf 140752589668512) (lf 122059079008326) (lf 140752589668512) (lf 140752589668512)) (lf 14167680482238421270592)) (node (node (lf 95119098552483) (lf 1080980469002698776) (lf 95119098552483) (lf 95119098552483)) (node (lf 1728707) (lf 15839158380) (lf 1728707) (lf 1728707)) (lf 136905372803241) (lf 3178801)))) (node (node (node (node (lf 1106053) (lf 3162443) (lf 1106053) (lf 1106053)) (node (lf 8412526040113757855876) (lf 6862963500321660567580) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 860169) (lf 135805658841168) (lf 860169) (lf 860169)) (lf 1925347)) (node (node (lf 9961593097067773902854) (lf 15033983072) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 7315234829) (lf 9298275998224501112872) (lf 7315234829) (lf 7315234829)) (node (lf 122609976533143) (lf 891789697402585100) (lf 122609976533143) (lf 122609976533143)) (lf 111830139851395718072385586)) (node (node (lf 828750302635278484) (lf 1135024766928781398) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 3557072917) (lf 1117024664419237990) (lf 3557072917) (lf 3557072917)) (node (lf 105785658228184424664186958) (lf 129753110380576) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 8658067565)) (node (node (lf 1318945) (lf 105565599039546) (lf 1318945) (lf 1318945)) (node (lf 8388976669) (lf 12013699092) (lf 8388976669) (lf 8388976669)) (node (lf 130307497681061) (lf 129757942218856) (lf 130307497681061) (lf 130307497681061)) (lf 9482770506747171569856))) (node (node (node (lf 2483134469) (lf 3318163) (lf 2483134469) (lf 2483134469)) (node (lf 26940786647049) (lf 9150422815860589019164) (lf 26940786647049) (lf 26940786647049)) (node (lf 1925339) (lf 6493920521460625080328) (lf 1925339) (lf 1925339)) (lf 139104396091597)) (node (node (lf 29139004497941) (lf 1116999920575774750) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879702695) (lf 9371810775139363586092) (lf 11879702695) (lf 11879702695)) (node (lf 8120967253) (lf 90169483231246) (lf 8120967253) (lf 8120967253)) (lf 9224480056518695862450)) (node (node (lf 119859250954386) (lf 138554572824700) (lf 119859250954386) (lf 119859250954386)) (node (lf 1466535) (lf 98415418146824) (lf 1466535) (lf 1466535)) (node (lf 1843297) (lf 108862657576996) (lf 1843297) (lf 1843297)) (lf 2089087)) (node (node (lf 106113677893785) (lf 125359358771296) (lf 106113677893785) (lf 106113677893785)) (node (lf 12819325087) (lf 990890335318802468) (lf 12819325087) (lf 12819325087)) (node (lf 131407277777095) (lf 1153042459476590672) (lf 131407277777095) (lf 131407277777095)) (lf 3326221))) (node (node (node (lf 10134560903) (lf 3260783) (lf 10134560903) (lf 10134560903)) (node (lf 128105521160357) (lf 9297915704756752678942) (lf 128105521160357) (lf 128105521160357)) (node (lf 7449731087) (lf 130851011411976) (lf 7449731087) (lf 7449731087)) (lf 13503584176538449985582)) (node (node (lf 6641530511650192507012) (lf 1135014320024813612) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 8781505959783715618958) (lf 9372062976718496792620) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1810651) (lf 1152999578523009038) (lf 1810651) (lf 1810651)) (lf 16443416757)) (node (node (lf 10537312397) (lf 117658213859356) (lf 10537312397) (lf 10537312397)) (node (lf 12416622745) (lf 891811141905858572) (lf 12416622745) (lf 12416622745)) (node (lf 70925010313249) (lf 122057602613296) (lf 70925010313249) (lf 70925010313249)) (lf 2105473)) (node (node (lf 1859747) (lf 6346382606463792283672) (lf 1859747) (lf 1859747)) (node (lf 106115288670369) (lf 14764703795) (lf 106115288670369) (lf 106115288670369)) (lf 7047274537) (lf 3244321))) (node (node (node (lf 92369178402950) (lf 3441023) (lf 92369178402950) (lf 92369178402950)) (node (lf 12550791331) (lf 9150395800859894513704) (lf 12550791331) (lf 12550791331)) (node (lf 1744981) (lf 9445399575458545303564) (lf 1744981) (lf 1744981)) (lf 9372022478413690945710)) (node (node (lf 7895918115861830975622) (lf 963877535526600768) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 132504104607917) (lf 1080987068756918336) (lf 132504104607917) (lf 132504104607917)) (node (lf 139103322218653) (lf 990873288056635412) (lf 139103322218653) (lf 139103322218653)) (lf 1153058410315186360)) (node (node (lf 10805829783) (lf 102266124582956) (lf 10805829783) (lf 10805829783)) (node (lf 8389140539) (lf 1112477078420455438) (lf 8389140539) (lf 8389140539)) (node (lf 15772459235) (lf 140750776959046) (lf 15772459235) (lf 15772459235)) (lf 141304359002337)) (node (node (lf 125905692565667) (lf 9298167903037351002136) (lf 125905692565667) (lf 125905692565667)) (node (lf 98531217821735768159698950) (lf 16577839214) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1117020816129425576) (lf 3326257)))) (node (node (node (node (lf 1204359) (lf 3211601) (lf 1204359) (lf 1204359)) (node (lf 11342766243) (lf 8264916049926136627228) (lf 11342766243) (lf 11342766243)) (node (lf 647179) (lf 1112511168515915868) (lf 647179) (lf 647179)) (lf 68726792478765)) (node (node (lf 113260302033030) (lf 1966147) (lf 113260302033030) (lf 113260302033030)) (node (lf 11611185293) (lf 7084360466799689891884) (lf 11611185293) (lf 11611185293)) (node (lf 1108007568553853078) (lf 1062926485121794060) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 2007251)) (node (node (lf 10671595667) (lf 1117015865977405536) (lf 10671595667) (lf 10671595667)) (node (lf 134702322458773) (lf 806221308240166920) (lf 134702322458773) (lf 134702322458773)) (node (lf 140202833862871) (lf 990879885126402080) (lf 140202833862871) (lf 140202833862871)) (lf 141304224768221)) (node (node (lf 10625612834976808796184) (lf 136351925076026) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 11658900732827557789724) (lf 12013797408) (lf 11658900732827557789724) (lf 11658900732827557789724)) (node (lf 134706081079461) (lf 140753327095916) (lf 134706081079461) (lf 134706081079461)) (lf 3547567))) (node (node (node (lf 11074084997) (lf 3539301) (lf 11074084997) (lf 11074084997)) (node (lf 89464347826477860678582308) (lf 9298023790048298139676) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 15906480269) (lf 87970057289736) (lf 15906480269) (lf 15906480269)) (lf 139104127590573)) (node (node (lf 83418980732527781374738436) (lf 963877533915988008) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 97318524477583) (lf 8265105209906579554348) (lf 97318524477583) (lf 97318524477583)) (node (lf 8120868889) (lf 108861181181966) (lf 8120868889) (lf 8120868889)) (lf 8389566565)) (node (node (lf 2214830101) (lf 1144052856904466556) (lf 2214830101) (lf 2214830101)) (node (lf 2023615) (lf 1071955126732570632) (lf 2023615) (lf 2023615)) (node (lf 53332690051105) (lf 127554355527716) (lf 53332690051105) (lf 53332690051105)) (lf 141304358985967)) (node (node (lf 864779649745649816) (lf 139653010145376) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 17114325151) (lf 16577331248) (lf 17114325151) (lf 17114325151)) (node (lf 131407143297191) (lf 1153043558988234832) (lf 131407143297191) (lf 131407143297191)) (lf 3260687))) (node (node (node (lf 11208351879) (lf 3482023) (lf 11208351879) (lf 11208351879)) (node (lf 128104984289417) (lf 9371720695450234617886) (lf 128104984289417) (lf 128104984289417)) (node (lf 16040845519) (lf 990866690986868744) (lf 16040845519) (lf 16040845519)) (lf 140203907735783)) (node (node (lf 7822230220957683957892) (lf 878307492533633076) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 35737416605737) (lf 9297996781644673400884) (lf 35737416605737) (lf 35737416605737)) (node (lf 1794259) (lf 90169885884436) (lf 1794259) (lf 1794259)) (lf 2040055)) (node (node (lf 121506840682645) (lf 138548935098396) (lf 121506840682645) (lf 121506840682645)) (node (lf 16711688377) (lf 1112510063635562508) (lf 16711688377) (lf 16711688377)) (node (lf 70925010214945) (lf 140749300564016) (lf 70925010214945) (lf 70925010214945)) (lf 70927023808609)) (node (node (lf 55528894308389) (lf 7822194189957278826520) (lf 55528894308389) (lf 55528894308389)) (node (lf 869299194036617376) (lf 14898937907) (lf 869299194036617376) (lf 869299194036617376)) (lf 8121032745) (lf 3195173))) (node (node (node (lf 1155085) (lf 3342721) (lf 1155085) (lf 1155085)) (node (lf 128655344107682) (lf 9298023796645367906344) (lf 128655344107682) (lf 128655344107682)) (node (lf 121510330785941) (lf 738667310071709708) (lf 121510330785941) (lf 121510330785941)) (lf 141303419363561)) (node (node (lf 1677893641) (lf 1116999922857476160) (lf 1677893641) (lf 1677893641)) (node (lf 1080961229026328744) (lf 1144046259633373248) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 9298167940976811344028) (lf 1071938082557263892) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 8523833403)) (node (node (lf 88521357582479) (lf 16107536428) (lf 88521357582479) (lf 88521357582479)) (node (lf 3959791645) (lf 16577052686) (lf 3959791645) (lf 3959791645)) (node (lf 8634112179769926238370) (lf 15838576720) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 141304358904033)) (node (node (lf 125905692598437) (lf 8264852999531353325596) (lf 125905692598437) (lf 125905692598437)) (node (lf 1035941177349128326) (lf 135802974240838) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 7449976939) (lf 3424567))))) (node (node (node (node (node (lf 548869) (lf 3309885) (lf 548869) (lf 548869)) (node (lf 125906229502117) (lf 6641584557038233780252) (lf 125906229502117) (lf 125906229502117)) (node (lf 5436399625) (lf 122057803939920) (lf 5436399625) (lf 5436399625)) (lf 16040960235)) (node (node (lf 112711552966797) (lf 13087637548) (lf 112711552966797) (lf 112711552966797)) (node (lf 59926672416805) (lf 9150611973642008690728) (lf 59926672416805) (lf 59926672416805)) (node (lf 134154714497172) (lf 9395896332) (lf 134154714497172) (lf 134154714497172)) (lf 141303419347121)) (node (node (lf 88520954929289) (lf 131955624009812) (lf 88520954929289) (lf 88520954929289)) (node (lf 434227) (lf 1117024664016584800) (lf 434227) (lf 434227)) (node (lf 69825498701915) (lf 96767761055776) (lf 69825498701915) (lf 69825498701915)) (lf 17114816747)) (node (node (lf 10671546511) (lf 123156980039726) (lf 10671546511) (lf 10671546511)) (node (lf 8389140533) (lf 1112510063769780238) (lf 8389140533) (lf 8389140533)) (node (lf 13134604257418583777378) (lf 129757136912476) (lf 13134604257418583777378) (lf 13134604257418583777378)) (lf 141304224686305))) (node (node (node (lf 1597603) (lf 3244381) (lf 1597603) (lf 1597603)) (node (lf 15503515811) (lf 9297933718055750565916) (lf 15503515811) (lf 15503515811)) (node (lf 1794253) (lf 76974940848136) (lf 1794253) (lf 1794253)) (lf 13429788191944845590572)) (node (node (lf 5570207763) (lf 878294296514854936) (lf 5570207763) (lf 5570207763)) (node (lf 130304007577741) (lf 7084387488397454164012) (lf 130304007577741) (lf 130304007577741)) (node (lf 5839167513) (lf 9445723834631716569100) (lf 5839167513) (lf 5839167513)) (lf 2023603)) (node (node (lf 14698373277) (lf 1117018065000661092) (lf 14698373277) (lf 14698373277)) (node (lf 93696104730989123072213014) (lf 806234502379896840) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 140202699579551) (lf 1153009474127659040) (lf 140202699579551) (lf 140202699579551)) (lf 139104664527069)) (node (node (lf 10625756967207516209176) (lf 136352327729216) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 8523341871) (lf 1062947929088426016) (lf 8523341871) (lf 8523341871)) (node (lf 1099008067021611172) (lf 1071965570347958342) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 3260681))) (node (node (node (lf 1105927) (lf 3195245) (lf 1105927) (lf 1105927)) (node (lf 97318121824393) (lf 1080987066340999196) (lf 97318121824393) (lf 97318121824393)) (node (lf 7449747535) (lf 792708306576998408) (lf 7449747535) (lf 7449747535)) (lf 9298226494919463764140)) (node (node (lf 99516071190675) (lf 131954482937896) (lf 99516071190675) (lf 99516071190675)) (node (lf 11745419407) (lf 9298167914032467279916) (lf 11745419407) (lf 11745419407)) (node (lf 1794139) (lf 129751902421006) (lf 1794139) (lf 1794139)) (lf 16712114389)) (node (node (lf 1946329101) (lf 123155503644696) (lf 1946329101) (lf 1946329101)) (node (lf 1515577) (lf 806232303625043980) (lf 1515577) (lf 1515577)) (node (lf 53332689952801) (lf 1062939679261327396) (lf 53332689952801) (lf 53332689952801)) (lf 140204578824383)) (node (node (lf 1008911880453062808) (lf 139653412798566) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 8657575985) (lf 13289021510) (lf 8657575985) (lf 8657575985)) (node (lf 9076870067985174806694) (lf 8781650099156684619868) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3227925))) (node (node (node (lf 9740061028098481635332) (lf 3449251) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 8560118009301034123400) (lf 6862963506918730334248) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 14430150867) (lf 1152996279988125704) (lf 14430150867) (lf 14430150867)) (lf 131407411994799)) (node (node (lf 10268893319) (lf 1144021519816441908) (lf 10268893319) (lf 10268893319)) (node (lf 1369129474381414440) (lf 9298167918430513791028) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 12839366271999406669852) (lf 9932767252) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 113643749955258445950943288)) (node (node (lf 18144022421519) (lf 102265856147496) (lf 18144022421519) (lf 18144022421519)) (node (lf 1531963) (lf 1062947927746248716) (lf 1531963) (lf 1531963)) (node (lf 140752589668572) (lf 8781650074967428808752) (lf 140752589668572) (lf 140752589668572)) (lf 70926889394241)) (node (node (lf 88255274378863047984037892) (lf 8264979098121896673304) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1153027619828400288) (lf 15570231400) (lf 1153027619828400288) (lf 1153027619828400288)) (lf 136905372803301) (lf 3375401)))) (node (node (node (node (lf 548871) (lf 3547567) (lf 548871) (lf 548871)) (node (lf 8412490009117514285188) (lf 9297915703657241051164) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 860241) (lf 129754385449040) (lf 860241) (lf 860241)) (lf 16040943843)) (node (node (lf 112161730035853) (lf 13087801408) (lf 112161730035853) (lf 112161730035853)) (node (lf 3020201997) (lf 1117024660258488360) (lf 3020201997) (lf 3020201997)) (node (lf 122609976631495) (lf 129751768203276) (lf 122609976631495) (lf 122609976631495)) (lf 1153054011731804336)) (node (node (lf 101715631349897) (lf 1026938375871692886) (lf 101715631349897) (lf 101715631349897)) (node (lf 1466531) (lf 1080990369707769956) (lf 1466531) (lf 1466531)) (node (lf 69825498701855) (lf 120957017227296) (lf 69825498701855) (lf 69825498701855)) (lf 9372081034554964132026)) (node (node (lf 14966841503) (lf 123157382692916) (lf 14966841503) (lf 14966841503)) (node (lf 3557138461) (lf 1071955127135223822) (lf 3557138461) (lf 3557138461)) (node (lf 13134604257418583777316) (lf 129757271130206) (lf 13134604257418583777316) (lf 13134604257418583777316)) (lf 141303419248833))) (node (node (node (lf 1409359877) (lf 3162463) (lf 1409359877) (lf 1409359877)) (node (lf 8486285992611741450374) (lf 7896017197248293535772) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1925327) (lf 639585919246123016) (lf 1925327) (lf 1925327)) (lf 139104396091621)) (node (node (lf 1237139) (lf 131954482806808) (lf 1237139) (lf 1237139)) (node (lf 61026184060943) (lf 1080969475228434476) (lf 61026184060943) (lf 61026184060943)) (node (lf 712729) (lf 666610815545278478) (lf 712729) (lf 712729)) (lf 1859795)) (node (node (lf 102265185861778) (lf 1117019164512288870) (lf 102265185861778) (lf 102265185861778)) (node (lf 1515671) (lf 9127780360) (lf 1515671) (lf 1515671)) (node (lf 9371954918371161129118) (lf 96768029491236) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 1153060609606910172)) (node (node (lf 106113677910169) (lf 16107864148) (lf 106113677910169) (lf 106113677910169)) (node (lf 12953575583) (lf 16577232932) (lf 12953575583) (lf 12953575583)) (node (lf 108203214755541699262988326) (lf 1044956066809086032) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3244301))) (node (node (node (lf 2617368583) (lf 3342701) (lf 2617368583) (lf 2617368583)) (node (lf 97318121808009) (lf 1144046257217454108) (lf 97318121808009) (lf 97318121808009)) (node (lf 5302181903) (lf 122054918258696) (lf 5302181903) (lf 5302181903)) (lf 69826438291503)) (node (node (lf 99516071190661) (lf 878307491996762156) (lf 99516071190661) (lf 99516071190661)) (node (lf 16040452239) (lf 9150620983040286703660) (lf 16040452239) (lf 16040452239)) (node (lf 14967087323) (lf 999877188910710798) (lf 14967087323) (lf 14967087323)) (lf 16980549813)) (node (node (lf 10805813397) (lf 102265050841116) (lf 10805813397) (lf 10805813397)) (node (lf 8120705081) (lf 12013633548) (lf 8120705081) (lf 8120705081)) (node (lf 6510321697) (lf 108863462883376) (lf 6510321697) (lf 6510321697)) (lf 9445881521099733975230)) (node (node (lf 15235063971) (lf 138555109113976) (lf 15235063971) (lf 15235063971)) (node (lf 106115691323553) (lf 1466448) (lf 106115691323553) (lf 106115691323553)) (lf 57731273498665) (lf 3440927))) (node (node (node (lf 83572078723204) (lf 3359103) (lf 83572078723204) (lf 83572078723204)) (node (lf 15772016813) (lf 6862999535715749363752) (lf 15772016813) (lf 15772016813)) (node (lf 14430134419) (lf 81373255860236) (lf 14430134419) (lf 14430134419)) (lf 8855513644349823500462)) (node (node (lf 10671546503) (lf 1135014320964337722) (lf 10671546503) (lf 10671546503)) (node (lf 132504104607919) (lf 9298023806540972556346) (lf 132504104607919) (lf 132504104607919)) (node (lf 123709890928845) (lf 129752305074196) (lf 123709890928845) (lf 123709890928845)) (lf 9445854497302812360888)) (node (node (lf 52228882882575) (lf 16107503656) (lf 52228882882575) (lf 52228882882575)) (node (lf 4362559541) (lf 1153057303689166860) (lf 4362559541) (lf 4362559541)) (node (lf 140752589652128) (lf 127556637229126) (lf 140752589652128) (lf 140752589652128)) (lf 14167680481138641207360)) (node (node (lf 99517145063587) (lf 8265105198911463276568) (lf 99517145063587) (lf 99517145063587)) (node (lf 1859779) (lf 15838666860) (lf 1859779) (lf 1859779)) (lf 1117024664621465828) (lf 3211569)))) (node (node (node (node (lf 1204357) (lf 3195211) (lf 1204357) (lf 1204357)) (node (lf 3154452519) (lf 7084324429206577840156) (lf 3154452519) (lf 3154452519)) (node (lf 1477237857751449608) (lf 140749501890640) (lf 1477237857751449608) (lf 1477237857751449608)) (lf 2056427)) (node (node (lf 9961593105863866925062) (lf 15302418532) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 11879686309) (lf 9372080988917983051816) (lf 11879686309) (lf 11879686309)) (node (lf 1108007568553951430) (lf 990868890010124300) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 2023669)) (node (node (lf 828746454143238280) (lf 1026943873429831776) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 93091568007182266614972436) (lf 1135043461646352504) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 105784551419033653416149022) (lf 130852622024736) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 8658067549)) (node (node (lf 53328528793629) (lf 116560715481146) (lf 53328528793629) (lf 53328528793629)) (node (lf 11658630516849915559964) (lf 16577101844) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 134706081112293) (lf 130857453863016) (lf 134706081112293) (lf 134706081112293)) (lf 9482770506746634698944))) (node (node (node (lf 2483200005) (lf 3342687) (lf 2483200005) (lf 2483200005)) (node (lf 57727649128485) (lf 7822284264148849655836) (lf 57727649128485) (lf 57727649128485)) (node (lf 1053962173398220994) (lf 81372987424776) (lf 1053962173398220994) (lf 1053962173398220994)) (lf 139104396091565)) (node (node (lf 46732801155093) (lf 878300894658461736) (lf 46732801155093) (lf 46732801155093)) (node (lf 12819243183) (lf 1080980470344876076) (lf 12819243183) (lf 12819243183)) (node (lf 6510256153) (lf 8191093037137563779086) (lf 6510256153) (lf 6510256153)) (lf 2007157)) (node (node (lf 119859250970770) (lf 139654084452478) (lf 119859250970770) (lf 119859250970770)) (node (lf 1466519) (lf 990890333439754248) (lf 1466519) (lf 1466519)) (node (lf 6510338141) (lf 11006509092) (lf 6510338141) (lf 6510338141)) (lf 70927023726687)) (node (node (lf 123705863938201) (lf 16107962464) (lf 123705863938201) (lf 123705863938201)) (node (lf 17114325179) (lf 1062947929356861476) (lf 17114325179) (lf 17114325179)) (node (lf 131407277777063) (lf 1044957166320730192) (lf 131407277777063) (lf 131407277777063)) (lf 3162383))) (node (node (node (lf 11208302727) (lf 3285391) (lf 11208302727) (lf 11208302727)) (node (lf 128104447385737) (lf 7895981169550786134046) (lf 128104447385737) (lf 128104447385737)) (node (lf 14966972615) (lf 140746616209416) (lf 14966972615) (lf 14966972615)) (lf 13503584176538181550126)) (node (node (lf 7822122132367603810436) (lf 1144021519279570988) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1450033) (lf 9372080991117006307372) (lf 1450033) (lf 1450033)) (node (lf 14967070931) (lf 8781650056275731136526) (lf 14967070931) (lf 14967070931)) (lf 991351)) (node (node (lf 14832345237) (lf 123155772080156) (lf 14832345237) (lf 14832345237)) (node (lf 16711622837) (lf 1112497969007476748) (lf 16711622837) (lf 16711622837)) (node (lf 8657838161) (lf 127555160834096) (lf 8657838161) (lf 8657838161)) (lf 70927023841401)) (node (node (lf 1351717) (lf 7822122132363240767512) (lf 1351717) (lf 1351717)) (node (lf 141300197695665) (lf 14765416540) (lf 141300197695665) (lf 141300197695665)) (lf 8121032805) (lf 3277089))) (node (node (node (lf 92369178402948) (lf 3211649) (lf 92369178402948) (lf 92369178402948)) (node (lf 102266259734690) (lf 9297969753449839362088) (lf 102266259734690) (lf 102266259734690)) (node (lf 6241820755) (lf 87970325725196) (lf 6241820755) (lf 6241820755)) (lf 132507192107241)) (node (node (lf 1253401) (lf 1008913531800387648) (lf 1253401) (lf 1253401)) (node (lf 132504104607913) (lf 9298167925027583557696) (lf 132504104607913) (lf 132504104607913)) (node (lf 139103053717661) (lf 999880487445594132) (lf 139103053717661) (lf 139103053717661)) (lf 8523849851)) (node (node (lf 10805829775) (lf 105564659515436) (lf 10805829775) (lf 10805829775)) (node (lf 3959857197) (lf 806234502782550030) (lf 3959857197) (lf 3959857197)) (node (lf 15369789603) (lf 14764703824) (lf 15369789603) (lf 15369789603)) (lf 141304359002305)) (node (node (lf 125906229436579) (lf 1144046256949018648) (lf 125906229436579) (lf 125906229436579)) (node (lf 127008023044231) (lf 17181335680) (lf 127008023044231) (lf 127008023044231)) (lf 1117024664621465768) (lf 3522869)))) (node (node (node (node (lf 1335431) (lf 3293521) (lf 1335431) (lf 1335431)) (node (lf 11745435815) (lf 8412490002516081475612) (lf 11745435815) (lf 11745435815)) (node (lf 876635) (lf 1153042462899437660) (lf 876635) (lf 876635)) (lf 68726792429613)) (node (node (lf 113261375774854) (lf 1966275) (lf 113261375774854) (lf 113261375774854)) (node (lf 15906218149) (lf 7822230229749414133804) (lf 15906218149) (lf 15906218149)) (node (lf 9076798001593970114710) (lf 1071933684510752780) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2007219)) (node (node (lf 12550660253) (lf 1135030264486920288) (lf 12550660253) (lf 12550660253)) (node (lf 828761849185206420) (lf 1112466082901360648) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 123710025162911) (lf 999887084515360800) (lf 123710025162911) (lf 123710025162911)) (lf 139105067180253)) (node (node (lf 10625756950164884652056) (lf 138550948364346) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 11658900736126092673052) (lf 10738393120) (lf 11658900736126092673052) (lf 11658900736126092673052)) (node (lf 1099008067021611234) (lf 140753461313646) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 3383707))) (node (node (node (lf 10000375941) (lf 3359079) (lf 10000375941) (lf 10000375941)) (node (lf 89464347826477860678582280) (lf 1080980469271134236) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 129757137707148) (lf 720650712538939400) (lf 129757137707148) (lf 129757137707148)) (lf 9298240007368016167116)) (node (node (lf 83418980840616371656237074) (lf 1008913530189774888) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 131403519221927) (lf 1080981569856520236) (lf 131403519221927) (lf 131403519221927)) (node (lf 991329) (lf 9530114062) (lf 991329) (lf 991329)) (lf 7852564565)) (node (node (lf 51129505521685) (lf 85772107743256) (lf 51129505521685) (lf 51129505521685)) (node (lf 1368215) (lf 1153057303420731400) (lf 1368215) (lf 1368215)) (node (lf 6510338129) (lf 129753378816036) (lf 6510338129) (lf 6510338129)) (lf 141304358985951)) (node (node (lf 1008894837821505688) (lf 126459138850916) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 1581121) (lf 891811144321777712) (lf 1581121) (lf 1581121)) (node (lf 9076870068535266394310) (lf 1062977062656868432) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3293455))) (node (node (node (lf 13355835527) (lf 3391859) (lf 13355835527) (lf 13355835527)) (node (lf 128105521160329) (lf 8265096195010743402526) (lf 128105521160329) (lf 128105521160329)) (node (lf 14966972559) (lf 999873890375827464) (lf 14966972559) (lf 14966972559)) (lf 132507192058031)) (node (node (lf 7822230220957885309060) (lf 1008913530995081268) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 11215908654132681343016) (lf 8265006135112823734324) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 2056411) (lf 738671708118220820) (lf 2056411) (lf 2056411)) (lf 2089207)) (node (node (lf 121506840682637) (lf 123155906297886) (lf 121506840682637) (lf 121506840682637)) (node (lf 12416524441) (lf 999876089398845452) (lf 12416524441) (lf 12416524441)) (node (lf 141302345490653) (lf 891809488611885104) (lf 141302345490653) (lf 141302345490653)) (lf 70927023808577)) (node (node (lf 55528088969221) (lf 8264916047727113371672) (lf 55528088969221) (lf 55528088969221)) (node (lf 1153027620231119024) (lf 14899634270) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 128108608659625) (lf 3227941))) (node (node (node (lf 1206980094170578948) (lf 13087473688) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 128655344124066) (lf 1080987067146305576) (lf 128655344124066) (lf 128655344124066)) (node (lf 134705007206549) (lf 8191093036038052151308) (lf 134705007206549) (lf 134705007206549)) (lf 132507192074417)) (node (node (lf 2214797321) (lf 1135014321366990912) (lf 2214797321) (lf 2214797321)) (node (lf 1080969475564880044) (lf 1080987070099095636) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 9298167940976811278492) (lf 1153002877057892372) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 17114833147)) (node (node (lf 122606352326807) (lf 136350985551916) (lf 122606352326807) (lf 122606352326807)) (node (lf 8389091373) (lf 891811142040076302) (lf 8389091373) (lf 8389091373)) (node (lf 1876069) (lf 15972810832) (lf 1876069) (lf 1876069)) (lf 141304358904001)) (node (node (lf 99517145063557) (lf 1080950782456741916) (lf 99517145063557) (lf 99517145063557)) (node (lf 1035945575395639430) (lf 999907980940656710) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 7315742819) (lf 3473719))))))
set_option maxRecDepth 524288 in
private def p31978 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3db62a180ff033d3dae07d802f01793da677f881c9ecf06347684f65908e21ac40e4f63855a0b927b0c7a30f8b21ac3e24f5f86760f72717c0e51c5d3d763d887d7034d398e3718e629eb703ec05e4f5990c21f1a7abc03319093d560e682109ea70fbc30a84369ea3185c30a86b49e9f007c13b4f4d859e3bea738c4cf1ce13d2e01c80708fb7202c3ed4e618dc639827a4c6110c1e1ad27a3c15909fd3d160c18eaa9e8706340504f41878a068a79fc27f003e028a79ece97068a1bac3cd4f3b88520844189839706ce09fa79cc03b00e53cde0c68ee69e6b3cd42248d689e6b3cd46b484451ad93cd66b48cbd088e11046b98f33831a3bd2798c31906893cbe17281a31b4f0ab40b280a29b4736ac6d384511b4536ae22384451b553aae2b18eaa9e5b1d2429746a98d361aa43984f2b8e8219c2781c0411e053ca61f786b49e4f00e40454f258c260a744f14f23839a09da790c54301fe069a78fc1cd04153c560a88f150115200e43588029e3b29ec1b78a769e370d6c1ee4f198a7613a278bc10d06893c5621381309e2710d413f4f1188823bd2776c041039a3bb2787c4db026d3c3614e82769e17063476e4f0990ae20123dac80b0f693c1e1cc81a5062603dc06a4ed3883a3b4a782c053013d3c0e14e80908faf215c3eb4f018fde0b9275bc61304fe3adc13d4eff90d6209277ec67d1df7184c3384ef98c2609fc01384369def007c76c4ef5859e0282779cecb002a0272778c84b1c1213a2777c613086d3bb614e820a9dd7133c2974ee7899e1d047734ee9899e3b9e2af852e9dcb0b3c30989e29dc7112465e4ee18d9a1caa76fc14509d13b7605587329db700b47624ed987360d9c76bc61304fd3b56029809c9da705040414ed181563b3e26d81309d9b13d44d44ecb8876057c04546598cb21a32764c02d01013b1e743881e9d8b106c7504ec38dc61b7c2994ec18dc61b7c2944ebf839a00a275ec3350d62170275dc25300e53ae6162809e9d6f07341554eb58d0219c2759c1cd04fd3ac62ac8c769d5f152c756c5591a1d3aae3a0852e9d5301641fe4ea7846e385a752c429084619f42da866a9d4707341074ea19d22020274fc719052a053474ec6251bbe020a74dc6251d3339dc4154e9787a60f641a24e95884a3a4e188830f00513a466ef86249d1f152c2ac8d289947152c6514e15805a08ec70a4e8d8b6a0ff2745c23105cd3a26167809e9d0f20d43f94e859d0a3a1c29f854b1b913a1e7428db50a6e36f2742c5410aae15346d64e8384be3a0608680729c0b10e47024e7f80f200cc09d807e9cfb01c4037835f022939ee0be8181068939e601980851bbe188a73bc835109914c61af81188a5b14c4216852c8cc310bc21a852a8cb3198432c84369ceb03b424c47f98dbe0edc3fc474f8dbe1d3a739c7050e551ede18580cb06aa0c8a3d0c7b710d21e82738c56109fd39be3da880b104139b61d883de8f4b21843d246f58dba1bd2735c86b108d37de36e8df69cd317b4733486f90e221ba733c6dd06c21bba732c1b907c5398e0788e6188ce126a72fc82f10d2206a72ec5e31cb7088c2e14e598b221ad271fc6dd06c238fa72bc6dd0bd61bba724c3bb0cdd1fde3658e488f3b1e743fb4e558dbe1bfc3a54e5386160d4436783229ca31b2c396432586160c92727c6ff0e55393618583510645392e31982109c9318bc3954e47833e1eb4722c86b0fa52176367872c908721744214e438dba1b241ab86ee9c8315cc2e147f98e161d3a3cfc79f0ff20c9a41fc871107d38fe36186ee9c7b1ab41a24e3b861a1b7c38586b486430c2c1904e218dfe1d3270ec60d13c7073413c49dd93c612d44ee4def81d2045a58cc1cb045d1f2642b87c8962f119c243473389aa04c218fc30b063d1cbe39986990e5d282e5058a7106f229e2406c6e301d2119c24c45a78dba1b1471043cd87420f341938def1019168636e8e1c87cf1b84113857b0b81046e2d0869b0b4d044e08d832f02250f8e1f3832b07c52be657c8b170eb62c6271cc17b1c6f02ac0984e3586be099a719c15b1c6300fc0454e2f86b606bc08c4e2d87ae0f441a24e2b855210f4020808c9c530d641338e2786720f7a712c43b007e058404543fd87d60ff2711c6dd06c21bd2244c35906be0712241c4830d3a12222e2c6990d561202134c2230b890996132832d04d138861b086f29c3f03442434e1d86c61bca70dc22b0ae6170270cc6c50dd9385e01a82851c2b0204709c2e31c231eb443587ee9c1f027404f807100de03c41dc835f1bb1383615d866e9c171ec4704c8571051381e11382250cdd381630684369c07181c21b4e0183aa1ad26ffc2a10c8537f608480d48fc720d43f144d789ae1ad26fdc2af012d37e626d843683cf00d40f3808180f202026fbc6c30de1025e03d80969beb0ae404f4df3803e006412e80709be301c4037835f04c5204643488109bdf21c43fc4ded849e01c26f5c027003e16d41fe4de980a2025a6f3c25700e1376e1de86ff1bb537963d58de390d21eda6f0c1070689377e42688350f65079e0f387df8f5e21843ef4ddd8b06188a6edc6df0a421dd43a74dd98dc2088c1a24dd788c2028a6eac1f1040600a26e9c6df0cd2374611585c69b9f2c542e78a8e9b9b088c2e04dcb81d21262124c25b04920d122d6c5710b5907ee0f681fb0051) (ReplayFast.packedGroup 6 0x3cd40d0831b088621342208ed50cb20f1c1df8a39147a370c609c4db1e8928f60d08f350886110476d8ca10ac61d047a284d918261cc43618a3d0f31304e3cb8a3d8cfa103464d4a3988861c4451c87191b86158c3a087970cfa10346df4a39888636d42b1874118d61e5a32cc3c70896110c220865918be3b9c633484d8516351a32cc3c7077e112c221841d0cb232646dc8dbd1db600b42b280830e221ebc43087c702a6135427e8733038211d405280ab01ee02f467b4659878e110c2208ee71b010c6e226844b0886107420d8dc1193e36ec0c18e9f1b660c6c09c81470cb10c6e20d8443089a37041458c9f0882112c6dd81831daa319401680810f6620d442686230afe1ebc43087c7100e1fcc76d87151b8a107474f8db31dd21cfc3a284cf0ac214ac3888c15182628e417282e7055a08c411a80a31a92005400f805d00b6084479d8345063613e47a984670d6928e6225844d088636ec2b083bf070e054c39981c10cb2029407b80ba9287094c740485f9de21892414c2ab059e1a563098eb28c23217c34a41a19e6a1134227844b0886110420d8419034218444a18dad1b7636e46678d1f0e32051414583c50c4a211c425886b10ae1f4c4028829073e0e6c275831308ea28e40b28cd319aa33da4a1c1a11e6a113c221894319a20634221844f19a211346e08d471b621104221844f19a211346e08a391a463b5463183c5028a10641678a3d07362024402880b10ae20b43f884e905ce155411d8dc31b7e2e0e3a08efc947b110c38b8dc3088611346e087410882113c6688ed518c6110c2278cd1089a37041678441081a3bf46df49438c22068479a844f0886106c20c828b12860f1451e81651706333438c81450c4a211c425886b10ae1f4c4028829073e13ac189847519a632bc66ac0b70339334e01f8155015603725c1c18d147b0f14145844d089e110c220841b08323b3451e8b83199a334c38c8625108e212c43588570fde2014414839b09d20d9c29a855519aa1d0429784351ec619d4338827f0cfa07540e885c29d9b04e409e81451d873b4467a4a3d88820f14145844d0886106c51e84411daa0f14145841b1b66319438c8625108e212c43588570fde201417282e707360ab411a83670146352400f8f0c947b3b0c312884b10ae201451e4ec38886110476a871908163172659c01f041d31ae33e840d1b5d28f61cd8a3986ce0b3c3098f3e92873de479a461183423cd42258443083a106c30888b39b5a326474f8db88c23068479a844f0886107420d861118d6333474f8cd08c233cd422181a10c220f142208f77031a3cd4221844d03423c4420e841b1b663a7c64f4611883a106c6918d1d1d3e31e20d0ca3d1da615b479a81a1089e110c66884410816318c258c18d1da9068679a8a3d19663b4c16b83e31ef20f142678535089a113c221844108360a2c3088cd319aa1c543128847109621ac42b87d310ee20143b788b302ca147c0d08139027a32bc055803f026a0d9c78341a19166059429a81a1128612c451c48b3916604e409e8edd195d22ce21d894311663bba4a1c43b09ea23fc77746119e6a28f47698f790a6a18440c6813d02720a2c1e284cf1e6a110c220841b1d86196c38a8625108e21ac43b876d0e6a14cc39980b1015e126a32dcedd19fd196676e8cfc8c233cd451e8cb31da60b5c1f18f79078a113422184411e6e06341e284cf05ae0f8c21d8ed51d86250c4598a3b086e196432d86110a66028c02d849b0d3a119c395850092870f140b081131d9a319c07f89429da73cd451e855f1ee132ce29a844f08860b5c799855f07c63b4c6358cd1196633540a083c512a23b3638a8ecc9da714d4799855f0886110478583c51ee6327414481411df23b4a7b9c443089a14d4799855f1e160f1416b8441031a0f8c0508f730272050409e8edd18e13dce1678f379b8a1a3438a8a3b09ea2bea799c44f0896110c2208c991b72333c68f828d02820f147ba8ef98f661eb441a886b0fe61f4c17281a3055a05940504a3d9e6a113c225844305ae106c79b83e31e6610ec77c8ccf19a232cc66a84cf05160f1438a86251096215c4028a3d027204f427f84fb195e1b34055872b1e871c1409a4a3d8896110c2278ccf099e11346698b81170610ec220839b06ce28f277ccf330876112c221841b1e8636f46dc8d1f0e2a0f1c14586251096215c4028ef9027204f47b98cf709aa02ac27d81350d9a39ca77cc44b089a110c6dd8441073613541b3843b1df128f60ac8a3d116604d427d843701621b347a44f439e863df26a3c28105063b946a34f7d888635f27a1c44108360a2c7bc83c51ef61894423886b0fde3d0a7bdc4430e2a36027bcc4431a193cce227844308363de47998c6b19a232cc66a828d0e2a3a447694f798896110c20d8c991b7a36e414687151d223dd2799c44308823c2c1e28f331eef32741448ed30f6620d43f98f429e67063414583c5089a110c220841b01420ab479987150c4a3c06423886b1e013cce7998dc49e17106c6918d2718f20a2c38a8625109a20d43d98f770272051c7858cda9eef10740414ef9859e3be27a1c2e5055a3d0a7bac44b088632647698d1e9ee704e426a84fe9e6f3cdc79a4f718896110c6bc4f37889e110c65f844b088635e4226844308823cdc6bf4f6f8ab6068a73ec0e51cf9)) (q (ReplayFast.packedGroup 6 0x2227d3c0491bf5164e0e78592838b0f6c0e24fa59d860c5a7d1c14f1c6d3e8612e8f9f821201d27cec25d06013e6e0298efc9f3319d429685a909160c5a7cbc45b00be0ab40514f95839600a27c9c3db0d020c027c8c149006602127c7c6251f1b107c2744f8b829e3aaa7c4c01904f11cee26d873a9f0f1d043cb4f85820e33da79ac0431e693e0e42c86529f0301640384f7f8ffa21d27bec47909cd3dee01e824f00d93b4e1e78ed29ef300b403f4f3982123ce27bbc6131eeb11647b9c5b50cdd3dc6024809482170a3476441038206042c1a245938b2616c42be4f6388c202827a6c049012d3cb621782789dcf116c02f8e889d7b116c02f80a29d5702ac06b4e8d88b20fea741c0810002025a73cc2af1bd1387e2fe82af0ca9383e02f883a9b5701d467bc24704b20d1264dc45b00be0272632c0490f56378c04b487b80b20fac786487980a6383a438c0791cf121b614b8f6290d700ec741473b88ba3aaa373c45d1e5916be36a8e1e8b5b1b6c2d643698db616ba184c30906d11b5e36b86e68e731b6439d43f58db21ce218bc3e907e9026603d8098860f0c1c18b409580f6025203fc07900fd020e03c8082810b01e40424869829e3192428c85119ed219e2308f4c90af117c64d4851888636aa41dc4591d19203e22e8ee68fd3203c3f447fd90ce1ff2405c8671075202640588088fcb202c3f247cd90161f323e0c80b0f81108643584208fbb21ac3ee461190da184241cc86d10711fae43887ea906b20d443d4807906a201a417c85710f11ffe43487fe903321a4428481790d220ba210c8170841205640c84208fff205421043278ffe0c9a3fec7fd064d1fee3fd83269bd3113c03d8de89cb71b8472d4e5d8dc2397273ac46f1ce9388636f8e209caf0d8472b4e418dc2390270cc6dd1c31386e3708e1a84d31b84134440187d610021fcc3eb07f11d2e36f874a8ea71b7c3a9474d8dbe1d32239c3ed08e51bce36e86f28ddf1b7437746ed8dba1bb23a8c6df0ea11bc636e86f086470c2c19145c38dc2170a6e8c6e11ba1171e37085c68b7f1b842df4dcd8dc237322e0c6e10b810ffe1f583fe87f70fac1fd457d87de15f26f5c4591bd5372e3718dca892f1b8c24b449f8dc6127a24cc6e309311276371849c9b6f11846db46a78d4e3af270ec29f1c39169e2f585a69ec70ae40bb80a1085e278a7a4c05f08b637d2418c85710613d162de822e9e7f008c13881349e7700f46f64f37852e278a79ac34502160c6406a4f33852e083a788c459086d348e2698d229e1b00f475f4f0b84b2091c0bc817506893c1e02c8efd82123be601d806e90c30db435a47c790c21f1c05e4ef7884610b427d4ef1857a0d1242cc83510b13b6e39b86549d73118475c4ed98b0618a2769c3d51d013b46021820e9d9b1c1413e4e8180aa3a02761c5a90be53a7621d815f0532023a740c057068939162fe86549b8b10ec0af8f269b87054c399407784ba01d603a801500ed370630982bb04f136fe38c84e89b7703fc2a781a6842b09541a2420d842a00641064db780ba0b4404f4da386a603526a3c1870689348e26886b499f7150c7a04cf79b46112c2268dba99ab1cbc4d44cd184be0d12667c29d1dc933360d388259c8a2092374c6e90f35326e26d818d19351eb643587ac995f0fb421b4c9b826231ae00e809c98cb05dc76e47098e121d3a631c7190c493056016823b01023844173426f84de10da609ce1105c9304616583449813014c79c4847875e211c0c94c0786b63d7c0884a3d859e375a42fc41b08321c6442f4a398aaa13a2459c2cf109b184c13c4847865e0f7224dc6e309351fce35a8f4907de10da32dc3c505c9068679a81a10886113c65f4659878e0e6a220c29d0637073413e41a1834205dc22081a10636027400a801d1e290c6e0d0817706351076309827a86373cd40d0831b0896110c20e86590cb636b40a68c988cb704e432d8c9702963b44638465b8272051c0a68ec28cb3196409c865b1932051c76e8cf68cb7211c22084cf1dce1fcc32d4847827232740a38edd19f51fce426844108361c54312884f0fe61fd640587f4900b070c0df835b07bd1fce09c884d05ca0ab4051801d0261196e09c8ca1028e196a32cc4411daa0f1c32c8c2918be319c0a68ee718b919661c683c7109a11043f98659100a3b6c0a68db0900b304c65047f399323b6c6dc465988823b9c6508edb1b85107622081a11daa3cd4221831b109a112c20e841b0cb230a462f8c630fe63a7c62e47f388823b5420e841b1dce319c38a8e9c8cb3196479a844303420c6c426844b108e1fcc6d68c991b721c6476d47f39e6a068432c884708860c6c4268441083a20146078c111b62327404187b3106a1fcc40382e5055a028c00f805d00b63b6438b8dc31d2e28e2402cf3503421964423844306362134220841b100a110c22087150e32304c6da484788860c6c426844b088210744238c99180e30246dc8edb01061c4438a87b31b7a20d42b287f305ca0b9c156823b014636dc02e805b0cfa3a5c3cb87431e79211e221831b08823b9c6be8443109a110420d8f7b100b1894423884b10d6215c3f7880505ca0ab477b80a28cb311040d08ed51e6a110c18d884d083a106c32c88b31852317474f8c6291673cd40d0831b088621342208ed50cb2112c20e841b1166) (ReplayFast.packedGroup 6 0x8dc542512592f2250425e897e9e1b10c478651238b063232890c40f1989447e2078d56a23b19e4867511b8b22348a88cc31503d1445e0768028a22b0c3c0ea8d22a227073401e821098b731842018c5a960731644f9cd6f080635ea4f8c6e10dbe19d21dac3b9076a3b5a4f7c9f3160627bc25f89f0960713142608b0293e712a425684af13e50f3616d82170799444622480988d77103c673434b8d760d2a887c409081e2fea606c6e10dbe19aa5fecc0d0812103c5fe4c0d9802100c606510d8fde1eb484b510b8086035262cc409081e105462c510988062f1a883c583175944168828a8f0bb62c4a882c5dd0bae2a12881c5fd088e1ffa7ddc0491f761eaa75ac7411d69146e0b2848b0a3544061468624a1ff00e403750fd829243843f5ce0b09cd1f9e02c83fa8843132422284208a071fac3f344fd89fa109c28150e38f5a378c871807ea1f703bc072806ea1f300e48384e919d22021287bce8100e143d66f08fdca1e70a84878c60d04f943be23c8fb0a1db202441650eb821200ec1e783d5201e3a040548fdca1d310f471850e79cde1192872c7b30f7e0204871c00101294386019814900fd41c621e9070a1bf082c10785e71c8519263a8874b06561a6437846418c8210a4324470384561702112c0291d2608941a247018e021c0c21b50dd86c6046286dc3a707e9436600a801f0425435e02c883aa1ab10ec0af84faa13300d42c19098a1a7184c79b4e2180be116c04f47738ee60eec3318e20a1a319743a850cf8c0e1912866c6ff0e9d3c662648f18a197133c22e8436a19300d41498080a18f160c0f350c585460242855c1512155430e27a808ea18305640475073a0e638da85fc153217b135427d50bb886a13ea85cc55f0a5142de01f8161012142d626d90b382aa38da858c02d215f050c03f50ad89aa04d2855c17b037d14a622e85289c73053c71c50a98dba17c2853c45f03060272852c7250aca13fc21a863ea14703f405e50a187b60c0a84fc7c110411f963f2884ea13b1c9427c509b9cde01fa84cc6231bbe020284bc0330101425617180992127378c3f6509187d615dc2b9802907fe0ff422b8e74a11f157c27f508d8b720d12845c45707f942266f19080a10f0074039508589b6064a83fc6070ce14006369907e9f07184c80048159f0620527f3c43d1fcd41ae14c82b9011a027c214801f04f1136626c906aa1070734807508180a2113c04a507f840e0c82821c0ff208541f628b848b07f541ee1578098a0f3095c108487988b601641fe887907f5419e01c90669bf711546fd507788760564045434b86961b5a83ac4ff09f61b3438086b4876f1c2c1db874ca0e70ed409a44b188be12c2838c2a7011941be0b5853d208141b67e590350f8220b2835c617086d39f673e806ea0870124821506985320242833c2990119419621c8642a0c715fc0f35061830e062c67b8345021a302282fc5fd0c4537d60298df499a3092c668505d8d0e191282dc2b91fc541662678e04a0af11443ff4ef1813a3bc404f505586aa0c8a7f9c1cd1fe530461638c10894f129c0cf4ef187723bc26f6c03d00a637b2829c46f09353f2e29e8fcaa0a3055c827c0ab026941360fb8028a0970efc17d4d478316351a824c10d1d01411e0e883448f3f007c108423f8f3e1f9c11f4f5b88f23d6a768c3eb1da141160b28094a08705ac2a19041a06a40fe0cf903d8fae1ef2755c1571d5540ee01e806ea07304141a2503780c60d1281ac45302d60252819c0951bca01fa799c1cd1e6540c621c872708fe1402817c6071bf140b63098df8a05709e413e821f20530ecc16a50278a761392812c43d05420242811c43d054e023a810c7c90f61407e1428080a03b07542be4ff78d923fda7dfc03d1f7d406e15a8278a033035436a80d6a02f060c22f8ed4a02b11846db8e7b1da9404e0298e8988c23a22808c56509fd182e30586090d693ffe21c8ffea01f035406b86d5064140363698324a01707542d150098416083c2ce8322a00f1a1c802c7250c89030643d8023014a082c18980c0a007348c35a860b086d4006167827e9fff190c32387250d1d3ff62298f4c9ff70a6c3214f738c0e116433b8f728f433e9c3d080669ff3166421c8685054a094432485f9041a1c9c3928ff786ae1bc27fac023041d3b463038f1081bf3b4419140d981be005c06c4ff3853e083a7f8c60d053609e27f7c17701453fb626e86b49fd710e431f8caf8e4e1c7c6918caf0d693fa621e80391fcf0a840464fe588c23b527f1c29b04ba1a1417e4fe19bca37a27efc7ad01093f7667b806c9fb71c8435a4fd988721c9431f4fd7876e1c2c3a94e598b2e39627eac5730b81210e211842f0c850c9e42183269fa7027402d83449fa3119c24c4fa788aa3e9a7e7c6070cee190a7e6c2b91c393f2e26484e69bc3043c6f04fc9892a03d27d8c4c91f613f1e3da807e9f8b1a142cc86429c030ab470e41c5824e137426f8e0104f905fe1ed856305fe0c0c15b8cf7020e05fc0e24fc38d9a1cb2752c7411d493f0602082a301113efe12b806c8a531d042944fbd868a03ae07580ef00513eee6f180949f730a647da801901113ede00e806e9f6b0a646e04fb38b6a0fe26fcc45d1bf13ec629b84e69f5f01640144fab80823eaa7d6ce8100d93eae14e80888f9b1f344274fa98532))) (q (q (ReplayFast.packedGroup 6 0x38328f9c3e90992112c3ff4e3989b638e28f8c60d04f141f6229907ca17b10ec85e483782d6114c29e84c9106d47be2298094a0af132482b4eb980a63ae2820c16b208119ce0d791488cdb19cc217866ca3db02ac0974f9587d6018c7ca51eb81d20452869c2bb21a51bf636a80d120a90e961d286fca3d317b471151e786a247963678320a3c7093c10751e187761d427ddc4491f763de23efc7df03d11ce6232881d10361eb46f18e828dfb1bf42878738a3b71b248ed51df809a013c3fe51dd86ae0c8a8edc3570de547661ab86c90641475e78487b0a3ab0fac1f691469cdb2254014477b86ba1dec73651d382ee054478a808b003a108c04e51d1877201bc03890fb1cfa043410f83449c230b947088084a39f1b944dc51cd85ce384404151cb84560b528dfc745030a14ba41bc8370a2d468e1af8344a33714fc23251758132454684982e4a29b3b1c1724f4b878e1c5c3b64bef8286020a060c0c11afa453462984031ae2435c8cc4beb88f233ba43ac5350a5d03066be914d18a645446ac8bef17d6366c345868d088e1d548d880592336331c15780c11b0e46fc40e881f10363a1c42c8de31bf60264026804f2346363c22b83fd0b52178c32b86530752181439c88750ffa47248ba8f4b191d4726171834d05c9468e8a88d591bf6000422382af01321eb48a68c5302d634548d1808105c6323c1188f4aa3474534629828122ea323c01c8151011145d68a882891ab11f0e1448c8e818345446ac914d18a6466c66382af00b2111c8e48d151b8a323c8e5846522ea1eac3e1901f1a7e00f412b807301ee042467784b30066425c14080c0a2eb45446ac914d18a6466c66382af00b2111c6f18819013205948ba91a2a39745346298dc5191e45446ac919b198e207440d87ad1bc60a2474151c9a2a235648a68c532336331c1578059088e1564232881f103621646f1809902ca05ac6c7917588ae3ba48ba83fca38f0a0c32d51c582b202428d8d1b11af9470e14491c1829a020a8dfc54b08c9407e01a901ea37b16e458c51bb846a0a1417351b98aa245e28dbc05f005138c60aa8e30a2d70a0c8b551b59f4e0abc8d9d09305c546ae2a984649b770f146dd518f878e463a8d4c71d0d69469e1aa831ea34b03ec0cf4943807a250a8cdce2119360ee40b282ad00be116c8a88d5917da0ff443c822b005600e401d803d191e33bc69f919b00ea08c470b519ba2a235641428bed17e203dc6f08d15027602143d887d7033e15646be51519afa45442018f491ae145de02f881f22ee216420f8650a2a3453c6be8cc70892466c5f68bf12366323c8d5881d10361eb46f191a51b0e4384677803b235234548c981431a7e020c03f82810002025404b903502ca0ab46c791a709b602ac00f8e37026e082c065831922a146966be8cc7089246cc64791ab1036378c40e87ad23362fb45f891a5235233bc019814700fd46ae6be84651afa103c2ab91ab1b2946ce6be919b007201c402c91b1880635c28d7c36b04ed46b62458400a3571a246ce4f699ed213a28d4c03b021201b40238097012a0ab40b28ed305f206f414081390105469e73f8cef008602ac79b81cd086600a2162c2c51c413e2614c8f88a34b34546be8c8f1cfe33bc6638449234a00040a0807ea34b40d404a8d8f02ca133c0ab8e3682cf01340b38094a34714fc6c751a181563e8c26e87332032120406b4cb3802a32ca8cfc01f07ce0ff28cec03d1e653d4e2df84db1ea5466e8cd8d7c906f20dc3e08094a3374534629825d2333103c6ca5197862a264a8cac81d08c9464e01a828f010146467098082a31f1c5c1cd518d8f721eb4870518b887605647935189815e05d4098518786a60c7a8c2c1451e81460e12181cb04154606054810501b545fe7058082a2fb093c181517b8b3a165435a5179a1ce43828bbc45b103e206c42c88170a3214540b2848b0146100415685a90cad06b60d68c9aa2eb16a439a8656a2e714e48b8c44508c945be22384451b2145b638c85fd1d210da610c857106d141ae223846486370a7c18d4fcf90ea1ce2154c599087a0aa47e74f8985723e24046801500323cb404f4f898572108c2148f8920d545ae1e282e6a2d3051429e84c91b7d459e0a08084a2cb3d94311507d8992205c6f1853d206a05ac023907ca2c70a3404051538796454a8b0c46722bf03c424c515d8b3219027e3c4e91f8e20b28adc4db091e02c423944858d9a12120c1c18319354276267855f21391fae3f58082876b0ed40c9503780c240da85ec1592179456618a82831425455e011801901b545560e68212a2a7156c0d3515186d63eb28a7cc53229b10446be4f1187d63c428a5c05f08b60fea7d9c4591f6545261ad83e0a28f03a424d4865907221928a2c1db03ba0e7a8a1c95b12a612944aa479f802a1e7a8a0c2af05c544fe14e808ca27b0a3c042513b8876057c0475139877a1d42845c49b21161262555c1cb086200f402b8028953726444d2836f133528561858a1515362a941c08a12953728541bd8379144d2856186830b15562a6c1c98a148dd31c8c3744aa7954e2acc552836f15552a9e89c8aa706f62a7289cc375070e2a6a89bc411226b102c6b44c5b98b6102c6b7513381ce038c01451319d0200a2897c411179d44b62248096a2572f942098b2ca2530b241668344a24f) (ReplayFast.packedGroup 6 0x4cae01e8f80a65301641ff53278b6640728cec24f23394c9681b8495080134060a68d00a6471b7c33653218992139298fc2ad263b16a496c531b856a0adc98ccde100ed340e0a3814d1a054c5e20f84e4a62b0a5c17e53138e2a272a79ac0ab1e694c4614b827ca61f17f438a81471d214c3618c9036a49713548c4815d008613547d180ab24954c2e36e86df0f314c267ca8344a60f0e1c4b953058e6a1e5a981d253026d4c0624a8344a5ff108c295516d829a45b297ec59b0d9e08322b9c5f90bee15cc2d251f588b216d48fa52fb80be0fea51cc71314711b6e36c86db0ca14b0e029810f007a405c1f59265209a4b0a253c4a1094d4be612b803d10f6031c03951ff8a7a47fa97bc053021e40527b3c1571ecd4bd60a9927aa5e7057427e52f182a6135493152ef82921c4c74852ed9a8e3af2302c3ef039e00a2266c605099a1ffa975c4d5026d141e2fe807901021ecc3d587ad10b2440c40e86510a0e1192974c6cb0b49384e7099162a5b3111c96c52e78b52194a972ce6f203d185e30b8278a5c70d441a252e18bc61a2a8e9c30d061e3b5a6f3c03d1bcd005600a91d2a5bf02b424046e78ac2133c37352dd82b6035296dc6630cd217c296cc5fd0ca54b5e0b28c9aa40b122c0b29226802b005400b817702a2481296acde119a201b2969c6e30dbe14b2968c28b0e3218a2967c45b07fa326c2dc8181259b05f4965ccd11bc201d2964c2ab04f14b1e0bb8dc2a58b14fc4db52c387d6116c7108c9b030239ec112822b1cea1002087c03d021e3aea960c3ad07bd4afe1e38d26904b1c6441252bd82ca3b72666c53d22d2051466652bb8bfa11343ff528581f64a1295cc7d70fe14ade1d887509e63010c79852b58b7a100292bc461059e219c92b80a2a11f133c84752b38bfa1892751c041053a3a8a958c28b0e323e3e0a28f8ea09f055482752af8992486a956c7350ce94a7e086929ea55702bc01452a986160c3c108513f807244fa953cec705c544fe21d913ea54b00ec08280a901ad4a8e129824306894a860728344a53f0c64885465b8516196a94ec0290152304207ac105015203d294dc09f085610bc014827f0252026a94cc13d1e814a5e6a38edca11b21ac84683fca50700f412992829f2f05947cb52958046082a798c1571dba02ac06e818703163cc2932c45b24c9318e1458c6298d7117c0c68c6b026d4a4e42288190ca120960d3882509d94a46404884ea51f4a04314528d82c23c0a945c31301854a2600880c2a50f10ec0ac8f02a38b0394057873290eb10ec8e242d385a606446eb4215848a085232ac5fd103a214c83588750ca93bd60c6845f1de921d639a8874a50b04f40d34b198b6e2c62941c31904154a0694082e69d3745a438c8e9aa50339ac3f7527f8156055406b527d82b249ee26a8132a48b136c922527987f639d443d5277875e0f728e8c0530072474476a527587960b9a8b2d16522e149ce0a2853d22d220947a05235887648d2938c1410345414626a9050a4df15541e481a2a4db05040a38cdaa09b014c01e8e9284130824826526b841a394c1814ff5802e3fd2934c141029a3472933c427086a1912778c05d1de1499637086e300be1002931c1770265096612c8074857b388416082bd0306116c02f825907fa0fec03a86e11b961acc6f04c09821230227fdc60d1ff534b629c85511a591a9e370840084b338841608c9b08b63ae4029825d04b20ff41fd86a701e2376243cc3eb00a63a4c43c50038872400a930c1431f95274621189d0a4bf1a148ae525d8c1a0ae413d525b86220c3409a4dc98a8e15746e452598c1a18fa92bc1650e6a146292ac45f031a0272929c4df1fd945c62a39170a4a3109c21a8646a49f20748b9524d8a8e1114873524b82f23e5479a5249a1ce01fa923c45f014549160558136a4871b4c1904fd39cf63f4a920c6e301e20d12854c6e1215148fe71682faa47b206440d4edb88a23b6a91dc6cb0b4548e639b89cc9cbf039408a441b8836397a8d0c14f234145b614a916c879b0d341e650918d4642420e2c43503893a0e2248e82a14b10e485250998526426274fc0791d3d46fe2b191bea2cf00b48b34fc980c23f227e2c2a51f89485e14f92168ce70ebc3395181807646028c1c03d23050da62e78368a1bb03a486e473b82f61cea85bc43b216d0c6e306831aa03b185480e523781d239822c9c60f0b2539d63718e749caf1b1472b49d1885e19124d5c9d113561d944e940df81be083291ac4d51e2148ce22b83eb20b148c626a815309fd48be0d88dc2a45b0f2c172522b875a0b52914c25700e9489e26485169cbf132429c864d22e6397c28c522588ea3e2a911c6d30b3d3e2e01d81091f153926724866aa3c700f48f1522182f20f3c0e1521f8ae6177c6e6521d8ac213ea7c2c55108c93b760ab8edc9b5736ac0378f8500e136ae02b80551bc236aa90dc543091a112c28b521982123dea90bc03d04ae073490ac599041d484e1578e16a4230d8c378520fa35639bc5f7520d8ab24692905c55908c9482622b8436a40f00e47d451d1a3a23c12902c131085a0272901c0c70051419630690649e633e547985201809240d28ffc4c909d147f621b8f2987da3ca28fdc43b216e058401f80ab09aa334c06b85010d9e0d5414e8320a3f305547b351f78afe417a8fac6130cfe)) (q (ReplayFast.packedGroup 6 0x3a460ab84fd0e220a547484fd181e23f4428045798af21702514c54f0f621f5c514819ea37b067c91388170fa128a60b2934a942336d429e8dbc940b0edc2974503881e3142022c045088e004c2818c27266630da281c41100890ace09f8c88808b004c625804504b310546bd4045a36235a40098c4b190e004c1598045005a0fac02f8e9308b64994936829500fe1ecc3d787e31eb2339c69b825901f20c543448417014a004401487df03c60ff4113857f04620ae42fc8ebd0dd6351a159c01318960acc14a8c8685670944281864b05ae0ae40e6829704ee44dc18681d70b92024c932805f1d7a46f408f818d1a8e3f5c1a382b28a0749b409e8c70856728145088a29042e0e9c159850304790b066a383450582028a88dc59722354d1e1248e2d06054d160c680a2a63f154c8bc4a13862a0a6c509529188be416292ec367026d495662084071a6d46c6009905b88163dfe2018c4a9e5b136c0c681309d7306349224df5829637b638c84ec974311e44a24a218d9e0c924e3c40b1895004e6f68012937f0f0c7bf40139d72004c5fa8a2100262e844df8f8916a526fe00989bf1bea2f824dfc01317a649945e58baf0dbe1a8c34b86e11e5a2fa42d185ab137e271c4e185830e6e03043438bf89e5b00d48b8881d0f5a0204149905b17e1004e79680131d723d246b9513d82923e44830ce0b21dd3cb675c8013080635fa009c0131e5a3d245e34f2d88062f3a73ec177013a10b409b4d0b806a44f2009c01300a60ae404d803b2536074483040138026288615c934480273e2400948138aba1192009c0130502014c15c809b1cfa3cb2009cf491026004c64782b900a6026c0c5818719ee014c04d818b05364e5417e82f900321a1c9c340139442111c00980530572027c22f91b1080a339468592551ad946c6029809f08be46c2510cf49190e34346738013102635f46b482b900a6026c09d8d7b0b563ae414d925d272a047c1f38a20a00f10bc2119006a4ab493473f4813802649549488813052210147a48d34a52332341498d3ca4ab3d2400988131bea111c8d8925520be160c2028d34a4ab213c73b87b5103e49548b884051a1549566758c8b1cfe34428d8cc8d19da344c6c68e7f0a8e439a7d2c5832701204e6bd8c871a1a34dc673858302764e02009cf890025105e01b813d062a02ea15ec0e90939004e00982bd082e11ee0538c86882f46c414a8013236218649ce939700ee4e3420b916d19d1105e987916d1b150966673930f1b01004e8d8801318f60a448d8801318ee31ec6378619027a0c5412c868919264cec174d291268d09666fa8c8704b2029e2018c84802746c49ce82e91a6e339c68680fb052604ec04287af1eb21eac4088053179a2f4403c825d00ca4c3c18a8d810176031434480110016004c053847b0fbe15fc2c092551af211442668611102617242518fa5082d0ba68d8939d05d2337466c855905264e82174cdf3271646c498f86891bea111c2b6933305d143463d6881d24150ba6029939f1a32344422d8e2107fa1cdc2a282c105d24344564531f8c324c7c9cf8df504b14c7e2fe813b1cfe21c43d9857f10b24c7a12cc25d00ea116c64d92fb04b2039424c83630d3a15ca9d0c0811cdf39bc835537f8ab241aa98fc25d00ea4dfc98f85f2a667156499951b1a7420af482d91b0a743416c6778d7d1a2a323c09d8e7f0f621f5c07d8559033e05942018c9b1ae14e7e2018d0aa73b4e6c637803718f54e6e01a803319b9096664d8e5f04b11f7e0a383150fbe02129cccf6520bd4e5e15c93409beb117c6fa539585723fc291dc3ef084a10cc322923b0c854e4e01e93569cfb006473e5391a34e01d2535cacb14d6174c566538f82fa4b0a9c6c0531bea0ae404d9341036206a450d8ef70d561a64243538b85023cb29c4c3db0aca071a9c3d14900d94e162d186d30da2455a796cdf505723cb29c1c51f09314e0614985fd10e14cce8738e7e9c7b1b7437086970d464cca6e4c5531b9136b62aa8dac8d431a8471e4a1da1ce020250dc42d08463bdc77084fe93f328744fc850d14354dfe029809b060203949bec35b022902b623e80ad01ad3dbe1e48f6ea4970574925537ba10a04d29bcc5a91c1909061268241068946be15b91aea6ef0cfc1968114a4d70a949355375844a08a41a24aa3862a2a8a935c68504a21664935925ea6e7147420053718d861cb29b7c0ab029e04d29b6c29b0c894876267815d24394dae38b8f18a6d30bcc1768278a6cf0bdc0e34ec38afe3b0a9b2c3db05f54d8e38b84eca6bf09449af53618156053c06a535f8b323cca898c71b0d691a9635284808aeb0a5c127803d26ae46740e6820b25061b4c2cf86a307de15d413c80ab056e44c29aec03b00e2412403a535b852e0adc17e5355876219c238ec71d0f2d0afe15f935487af0f5c17d53598dc21b742fb535786160c3c1054e0d8c2638329aac2c306894d4e33f82bb05f94c5615c9314a6a337dc37886c70a014b8e18592e2a69f0aec76b534d8e823bee15d8efa9baf370400f8dd6a6970ae475e534980ba2c629a3c71507920e7a9a2c053268705dc04d534187b61a247ce533f861a0c3c13f533d84a21a241814f35829e3cd299dc71525654ce622987fea66f1c4c95953359cee4aca999c5a50be94cc63699054a65f3824275532d84a2) (q (ReplayFast.packedGroup 6 0xd4c9518e81255541e621c87252239419e02090c49e1f01248f74e7d83362f3a719cbed16f6103c5f28e7d165a00b471987b90f5a0a540404e33881e2f9473e8b2d089238cc7a64e7da65a4422719c2ad061e0c3414b82769bfb017c22d83fc984b00fc712815b18252fb65f693af061a0c6c8718b45175a2d3c9c6901f0f56378c1568ea717ca0b5c19a8333184a2dec16a8de921ae2f1a612c19b1347014c4d14c138d3e1acc1858311090203725f7c4491e992eae01d8dfc974f11747954b9d854a09442cc820c97230c2c188803f25b92e3e187830b008608425c5c43d1c652e16187831107d646da5b9c153233d2dae303843921952d9e187830b0b3241e25b2d09701062e4409c8dfc968f0c3418d4b458c1a4cfa5a0c2ad23a52cee18a8a649647104c5b249a3861a0c4473e419b968a2fb44d18b2303360c3c185828d16762d1c5d6904d007a0fac5e38b670f6639dc6098257042215fc82f8b4096cf066c5a38b3b16462eb4826843113460a34041813924b52d1e59189a3051a066c9d183eb00be388422d83fd1d260ab42d4802b01021ecc42c92d9168325945f94b3b833625944d18b23173a407c3d6881d26fe2fca4b2c30f061a3e0a0cdc96516460c3c186819b055a2cec5a082af1dae2daa59dcb4716762d9c2018b7e96cf103c2088f0e968f2cec5b98b8f088e43445918b4516762e2c146931f16e52cee0cd82ad168a2c8c187830d055e2d1c1468ed717562d9c040800116752d9e22490d0968f0c3c1868ed71849066e5a2896516460b5c8798281168e2d9c5d3819b17152dc640e881b0f5a378c7414b47973a2c8c16b90f305022d1c0cd865b0fde1eb473f8bef16e24eb45c24f0f9712435c590419b8892066c74180990f661eb4743881d05ca2d860cc846483371ee43df8de30f5a3a1c40d808305ca066c2324b4792ca2d1c5a0844916c202646f1881b241501ae3a9879080d301ac0348028982710145f24b45973a25941868c13028204f40a28b4520a22d6a609cb23173a0f14187860d061a09fc156896913462c9e6098082964b3a1c17249a392ca2d3a4b4c28112cf0c3c18690f092cb438c4b293b316462e745f68bc70886259c5bd8f0f00a202543df8e870cb60c3c18682ad055e3b5c5f94967973a00e416b83330652014c74983dd078a223a4b2cb232362268c16b833306520f7419a826112ca08d45d64965861a0c2c4b2896706de25a24d1c2d706660ca41ee833504c21ac434f830b164a2c9c14183c512ee419c4ca89a30c7a169297dc38514dd46c659182d706660ca41ee8e2b173a2fb41e2828b23614bae14e90f2888302342148440a1e70cd4199830f061a09dc13e861305a92656186830b131b26344ca837b13512ee659e82351771424e849865aa1c70c3c18690f2a0cf25a40ee898c9f77107c2754f798d621a7c187830b0546010460d859f04252c8e5dd9397173a4ebc5918b7a98370a8c02093aa97632074871881a9647100c5914b3b8892421409c80830f561eb46f1881d18360252591cbb120ce1124186908502722cec3d587b10f5a378c3eb881d1ef23eec0b292eb166e41449068b22a5d711248d54fbba5d646ac59b4f79889201247dd8c1ba06a059497591ab18352cee09c8f7901060a5459d4bb1a0ce4bec3d59085027201fc041802b006a0a047d7939317614c7e0a08082a5f711246f192fb263e4edc04a531fa63e4ede0b292eaa63f4c7c83352eb861a0c44975531f80020c348429051027201fc3d887d7241a2e5297dd10920ce11245eb92d7263e2e52833cb4f25f64edc01c8faf20ce01445e350678892378c04a816520cd4ee61519392a0cf0c341888137084e419a9dbd2fb08924edc0248b2ca76f378c187830d0622025404b8165055a3c4e7898136a5f74bec5a786ad0d3e421409c81550e622f5c5ca8bed0aa6208c3e8830b1e1e067c38c82c1016e264a88cc03722314bee97d8b4ea76b10ec8334b5588062d529d9c0391f5d4ec640d906aa69f0c3c186934ea75f4e9c5dd4b6182ca0c341888b4102d604dc26d8b60a10b0ccc19b830d062204bc842925aa75b0c348285089a1121eaa787c30d062205940b58f0f17bd306e18683111e1e306a9d5c25126ad4ea638c89b0a74f0c3c186829b21e14e961568ed6a727093c9c95397a72e2eea9d1cb2d2743101c5e3539780264e362088b2ca71710e476853818d660cdc24c914a9f5f0c3c18883eb1f5d4bee0ac919ea5af0fac187831100763eba635c4db18d546c614e8976a33f135492d50dd81ae0d5406e50038b2e400a798cddf20bd3a4689b8c489bdb10442814a2988263632022c045145237b40098c269bdb104402240098012003c88143578d12125424785b30b720d5a514d37f0e3b20743d686eb82820a540414045a36235a40228013189501160228c86858305146f64045808a0b046bb80ff2162050c51446af8f361e5c375874506890b067b382c08ae74b5c0cf43579c5a157c37486b50e7e1c72160c05f08b60fac32580130156055c76e818705824bec1fe919f093200a434e86af08fa010c2e0832d02320c8406c42c18bfa050476e8187005a116c30c92fb05821264344847d0ada3a42160cedd030e4144186818b24ca09240ab805f08b6004c97d83fd093216e434e847d05823cc42b990dd06ae0362999c2952675) (ReplayFast.packedGroup 6 0x21364489041109a2ea2448cb8d109b0a5438c8a26900b138c5b18c1d18421ace14a87190d65143683384e30dbe1b8c2868be089c7138c5a4814516b9138e0a681411749127e1d581cd037606bc0da8aab063a258471c849f109a138c286880525c63eac5b14805835e06d44fd44e392c21bf40dd81af15563b7418e8109018e033c0da83550756073424f884d13a64b8c3508e371e2a10b421a8b5d16c614dc5018c9b100a224470e84e316d120161d5826d14ae0e54520880516960b541458c0d0cf22da2520c3db05762dbc3968b6d0e6e2c32501cb1f08162d5a4e9c9611556042406380cf036a3e547d59137184d258637e81bb035e2aac76e81b5039a25844e989fb9c6e10c450189fb2405280e2188435240608a44f149d387564b8c37186dd25a630740a6914292c306ec0d78aab1dba0c740da83ab039a141424f884d0a1a05344b08bdb25c52586286831d140608a444889fb14ae0e544dd89610a1e274a4fdc31d0616081c4fd4a03a40627f62188e3693f70d0411689fb0e1a38da4fdce37203a3fb2426c3ab06161b7c3fc870b0efe21349718f2904da09cc87b9202893f2aac0da81af07561b8c24f92e28a1b27ec2868a410a26292a286c50f0a1a29124fdc9fd13f6142c50148918e0a387439844a1818e033c37e92031cda22448ea84a11125138e38c895d1362138c4dd50f7803a08b4098842d09b619bc7eb4aab86aa0c8c34b830b07562aac10281f921ee045a95dc9af136612944e44aab87560d5419186970da607341858aab004a431408b47c385161f0a555c1af036a0d5419183ab0d2e4b8c0988aab022d127e06780c71f2a127c2368e36a3c70d5419181110da6478a426c3ab06a20c2c36f8fd725c60744894884ca407033c90152b184424f827dbc1092561368e03a8fb71b464aea9f8c449103a46aa9f7c05907f612540c7908ca7db056481253eb8c1a0a7c18d86430c8a16742ca87051e521ad426e8436a7d31bb470c86c30c7d4f9e85881431eb93ed600c8fb4a7cb00e404651a382d641ea6dbc46100a636dc037807121a2039c8d153e38ff219b220ec2bb08394f8610e8028a7bf1b3c1914441853a1102383c7070e9507ae34181eaa7bb087c16a4e0388c2380a898c5650e4a13f2798cf31010542ee21490ba8c17183413d41eb83d6182c39085970c8107ae32186450b2e164489841e58062019a002c1eb000a07929edc5831b094ec69d88d12961f4cbc4254a89961e2a142e58a88961f17642e98b0ea76334542c18d04a73339d401483f701e612728fec5db03ba34f2881c3390656098276ac2a1216d1c7e0aa8f028c571c7c315872723f92b6e0bb8ed49593440c9d84ac1a73241aa552c023026d11ae235846902692a765528a9d072a0e3c5714a9d954a2acc1c98a9c954b0e241c6838515492af61858353068929760fc91d894b30e441bf8ada94af295c55e8a590a262b2252bcac114ae142c52e4ac18a1a143c5604add86e20e2c1c18adca78310f49e053d9a06a427c8b853d780b201ca9a4c235047634f2808c4392021091612293489baf0b3c6eb4b19848a2c6293bc1ab24ed34b62a98d2c9c3f115470f53cd8ac24f320e7c595039d41ce05590729ef338ac7bc4b67807a2d9a988c1cd26211b9e0c286e681eb015407a525f854a497a829c0ed20a5303e5f68c0e9f3311747cc517788a245da83ac43520e94f563838436a7a71ee43d6901ea0df03e483753d18fda0b8a3f5c54f0fd53df62a58f7ca79f05dc64d53cd899e43529e5c151240d4f260b290b29f53056c01f8fa8a78f0ab47bb4de59bca42c29e2c45300f6378c3ff800f20694aee03a8fb7201e07e406a508d80b24232922c5fd08a2194a801c3e925753ad622e8eb4831f063c1b592449eb70b3c0c68ebe9bcf04fc7ad460980b2379a2ddc5912005073e0e785bb0c114f0e21d815f1e054f06150860d011a10dc00c812d04f944062fe9100a77f0abc7534e8b877e3a2a83dc45520f541168228edc837f06fc0e1835b022d3ede00b8fb6a77b05246c253bb829a342a9dbc03501014ebe67084791aa51d3633183bb0e994eb68918c7aa757005c00e8070a747007c00c8070a72f3f8480f5393852a030258dcc8908f231ba57cc9ab15f24e4c3af8b1aa7271d5c57d4b1b8eca2c6a9a6c2eb06b24b02566c0c105163202565cacb0ba22b3296ec44f236746cc04b52b1807646828d2c543234941be09f906ea0c343840a49060a273152439b895f227226f2333c4d502ae13ea2bcc667045615e2836d261028641b441680010f6a42ba723c13b1c8e39fa808c72520214a760a88f26a4b7117433a866f0e821a42904c4db07d64822923c4db02f6054409880172049487e40d91aaa41701641fe921f00e147be2fe8c62a3a705ec6e151b7831a14ba8d8c45d26993e1e2b18f86a33f154c8d5881d1dfe39ac958511d8ade43c61f189a0a13b00b40424f8d8872427275fc053248d15ee113857b0b851ace04187b30f6239dc7048f8d0c4d1a960e6929c8b8b0a241478d2e81a3120c055929f0d4a1acc2e2803d1d023afc0688105068a4a8c0e5821100521b447944ebf890602ac35286b30b8a40647948ebe8d4b1a5c35246b38d661a7c24040e781ca039c04e4e638eae26a2304c6090af914a626785291cc6203a868c09f07720272862c03d041e))))) (q (q (q (ReplayFast.packedGroup 6 0x8b4271852d0d2e126c90e86ab0e6219cc24f8c5a89c70af495d44b589c60d5408885c106720f7c25a878d0d4201741c0899a8d430d5408885c1067212d41ef878d139512d6350877b00ba26741aa81110b820ce41ee81bb00ba12d44cc477b89c60e041aa81110b820ce41ee81bb13762014350c6fd1362138c02e86fd0702265a271c4e3022217041aa833907ba06d40dd86fd129e255a271c3550222170419c83df07ba06d41a0805d0dfa1b248ec877b0f1a1e1419181cb019e04248ed84e30d4217cc8008599011244dc62287c31295138e0e58341045a138a04dc0530135253e4a984b512b5174e0f781f904ed17062e983af00ba0d542e08435026606d406581149123008c13f45c18b8201744a780cb1121258668785471aed253e2e0805d0ba60ebc8f688919d66469a302c53f1d1d138e18e80c7019e0c2c9018605086210cc8ea84e2888301042204805896a273a34bc423084e14ba2e9c11100ba0d541ee92e3035e06d434b91ed064517061aa8111075a0f74971869712d90df6031845925690bde0a68bda849312e425689ac82230d54124805d02220bd41778f230641092608886970492032c063805d06aa0c2c2e092e323da04d40d785d305ed092617782f500ba3c8c8d342299296253c1bf895c844f12e44ad412f825e267c1be8980825f0e541c08974822304bc3698111234e032c3648697044e0c2c11483cf21d609242fccded1af5092612485f8845304448d380cb025e1a5c02e8355061620141e88229023120162e09148845333dc9ae4111825e1a5c369831d06160d5408883cf048208a49d5811684530c2c1aa8227025e1a5c36486d3063a201408883cf25c6090411482b51e760bf4102896084530d5402e812f0d2e1b4c18e8111079e4b8c1148890825f0d54097896d864601743db81af23d925867ca8c5a900b09442fc85f7040e2012448c2971e45201640282fc909b1b7436f87908ce716642fc46178e2e1c546c3412f825e0d5430b914926b60c8230bd149075a01741aa832105e23c8a097c3d106aa0c8c06387b700ba0464009812e844f17248ed82268ba710b4778449f8ba6185a17bc3af025d089e113805d05ee127a271c4730e1e1ad217bc4e305ee0bbc40285d392de174c4e144e385ee138c17788050ce62132402c3ad0dc208ac971467389c60bbc17b85c906aa0c2c30b86e1057e386a30bcb150baa2a3a2e0c3af23d9138e02e8227093f3c8c17b8227040e0bd488242f7844e080417b89c1044e017424f82eb05e207bc13b449f8bb6175c4b84247828e33a2113c35506421a6c34b91a70196479c8ec92430b92017411392e30762091c14084e3093e10742e0449f893e185c578837d1499143628685cd0bb6175c545450d8a1a185e2e885d5150d143654185dd1621138e1aa83210d36476492185c905ee138c4e085cd0bae2c52123c3b106aa0c8434d91d92486172412382f705e2138c56585cd0bae2b3a271cdcd0b86116477d4247a34e032c1d8835506421a6c8f391d92486172412385c30b82116477d82f50839091e42682f509c629aa113c355234e031c06791d92486017412392b1044e213417a82ef1e9e469c1aa924323b2017412381d12405138e27185cb0bb21432271cad3144a0e04554449f893e0dfc1ca8a090bb228d224fc49f06fa283c2ec8a50893f2bcc2e78a7a825f4dec0974227844e185a123c0270866091c175827e848f009c0108247045e0bbc4264247845610cc013827e80bb0d541d5849f234e0c848ec80cf01961a5c97181d10d42091c2e48805056a138c2158021084a10c42198e3704f219cc0d782f100ba08bc0c98eb51ea5138e0e880c7019e480c958822d09c521365448dcf162520168d3835506421a5c35083dd02123162123c3ab093e469c1aa83210d2e4b8c0e886a10196031c06791e72486091c1ee83df035e042478a8e370862109c21a9203045209e4155863f0d06316a350c35506160fac81b9202848f0eac1aa849f06421a5c97191a723b2490c18586a11c720464123935c8d434b8c0e882b50196031c067830b0d4206bc8758e37086210d490192b104f208b417a85f118b51a8606583550616046474080132406064c4fe4617845a480a02ec1d100ba4a6a286ca0d14da0e5454644e389c617542ee89c489c725c42e8896c893f0d541d5849f07ba073414b84e30d420ad430b44e386aa0eac24f83dd039a0a5c8f1831d100a14348a4884d04022584448878f09c64c540c944e38756127c8a4896111220d5437e83dd100a157c7e084e30dba1b8c8a1496186aa0eac24f83dd039a0a5c8f1831d100a14341858f2924063a0471748918756127c1aa83dd100a143436f86dd039a0a5c8f1831d109a45244488687272a18342cc8791032618ec9048bfc91231bf41d5849f06aa0f74402850d025a224436f86dd039a0a5c8f1831d22921cc43c8811905de004c79b8193085e3b02448cef721763b0479b82b9032521361ee829701be4674298480586aa1edc06586d302234674088450d8a1a0d541d5849f07ba073414b89fb23c514361aa83ab093e0f748a481cd01ee4b8c34b83230f6e3b7471b8297019e10c4213843509b6278c901906705de0ae417580471e6615fc271850d0a6a1e2c9338805109a2d245ae8b4316d205ac38c8a00909b21345d29041170d) (ReplayFast.packedGroup 6 0xc2c03e8e330db616944e089910ba6077412e896e836b132429c8fc6835306d45dd81a90502259c11681a904ee0a1c5d64277845a06a41418bb6845b06a41408967035208b414680c0845b09dc11681a905020c3c18586f70bd21bcc10946f783520a04187830b04161bce0208b4e845b06d40d48281066a0ca4133822c84ef06a4140803d26ae095c13b81a9036a0a0437e868a84ef25a40d4422d8d621a7c185859f041906d69d38c0f036a06a41488bac836b06d460d8bcf169e066c4368e32836b4e9c0d482810d621a7c187830d0616167c13b820c835306d40d48013045a06d47a481a889c73194764427785da09da0d4cbcf036a138c0d486f30d1244aa379c19b1ef230945f686190d5a1a7c185872b17ee2e545d68715232d06a6271912b03522fb42fe81b50d121b6c5a78bf7006a1c5475044e389c606d436d84e303522fb42fe81b5169e4edc84c87ad17ca2074344906b0aae2fda36dcb4f1c662eb234bc53d244d174e8838be4874b3a6427641a983522fca199c2af08aa46ca0dac1b5179d0c1631b875711fd06d60da823103522fb430c868b25c20c141998dfd04590cce1998bbb17e62dec22382af009246ca199c33506660b5459e8b2916420abc1d293d0860b08c412b8bf30336138c4d18bbb16f62eb49098b4e836b06a45dd81b5179e2fb430c868d0eaa17045f9819b060a405c9c09108860b2fb418285d316f6199622385fd108a206436d884f0fea378c1578e1f1bf6026417291c90746002428891df0df63f3a2e9cbed060a4acc2718b4f212e1ecc3d58e8710b22dec286c4470bfa1b6c6f182af1c3e37ec04c82e523921bdc1d180090a22477c7e744e3a76644221d2c2af17da0c3c1868de3103237ec73c92d9008e2ccc2d4827f085e0ff21a5c3690ae2210441c858c85c30f1c17241b5979e2eec0da81a903360b841a5815d17290d2e0cd8b9506964e32170c2e117290d2e185831117550b860cd834b074a056c5c882e102122ee21d2cbed0c32066c0a784e286972fb430c819b06160d2c1d28b5b09c604e4798857f171e2ed415581dd12e5138e356869f0e620b841558a14874b056c5c882e102122ed411a8b3686972fb42fe86ad0d3e18643988e9f06960b8450a82ab007e304a1a5c19b02b62d3a170c043182506d65dd84e303521ab434f830b179e066c5f686190d16172437982e103ae1434155815f02b61cc4332834b0d2e1c643c6878f036a2e6418a8a7514e6130c4ed434b8cca0e941a58a7c8a1b0c341858a6714ca0dbc1bd8a69074a0d2a170cbf302722fb40cd85fd0a1a1dec5a786190d5a1a7c0af87310cca0b843f78e6b18c6188c5da857f0ba51dee30c86ad0d3e0ca4187830d055a0abc99f8277085e2d3c0af829d0e622ed45bb80a10cca1c6493b8a7c8a1b2fb404187b31cee3a1c312850d05cd1bce2e4830d06161bcc505878d06961dec1bd8381140d1dee186830b14de0e4c50446f3861a0c2c379837325f51bce186830b140e0dbc50443a58f1a1e0453e434b8eaa0ccc194830d06161dfc3c4878f07ba2a5c53d8a77152a2a041bc834b141e218c0d5886f074a295234bc30d061629c41bd8a788ccb0c341858f1d0a1b0c341858375070e29ba271c1a90d1a18645f68c1717820ccc194830d0616259c1ef8637078e29c453c837b14f906a627181a922562f3a271c80509c64ecc0d486650a1a18645f68c0b17f62d043bd805125b91436358869f0b3e024c16b83350652143497582628a1b1ac419a93b30b861a7c19486f30a1a2f92332c96516f5138e0d48be509c60c3c1868ed70cbe1994754910e89c706a42718b5916462c72271c8050352138c5f6869718162d0470a44e3900a06a42718c0b1682385459a44e383522594402830f061a103c59c8b890216012427187aa900b4d3c5dd477b8c322fb4187830b046208dc5d9803d1c96082a37ec96521e51a862e889268d2f2fb459a45d380824aa20d4c1a90b834e345e744e39bc64e94896422d965a4e845e741a98cee303c33e867f035200f412b92a90afe0c3c1868bbb274a2fdc38a83c71e0218a20d4c67d0cee19fc116803909c6014c7f28e7d1d2a01bc0d48f2689c7435c60784e31aba2de45df8bc10892066c6e28bc30e261544232881d103639ac6f186251bd217ec156933e89c7435c60786ad0d3e0ca4187830d1dae0ab4960872b09c62fec60b8b810a5f37a41e3915089c70c34185819b1b8a138c60f89950e32148e4c9836f133d138e1e38994845b19fc33b867d09c6435c607830f061a3b5c4b282ad0cca198c2918b550ba61eb440e87ab1bc60c3c18885c1180a2dfc224912d0132119402381650a6a1514116852f17fd174e0cd830b062243245b245c18f56378c6f48b7a8a472f045ac8bfb17664e5c5c044e3a1ae303c187830d00563b5c4b282ad22122f045ac8bfb17023f848b144a18a461c22159c4a118ee0acc63744b580720222250c14d19d204ec68740c78066031a0ddc24f037508b621880288443100c6b741bb807a32cc038411185de3fc2067c4250866191a063c14921c24084062405d80ba04441aa85c106720f740dd80c7043e033c2e991a6843b109495840cf843a088425040c786aa04442e086fd061612d436791e51ca6033c063833907ba04240d781cb07be1e243c2877703760d0444f8029206e)) (q (ReplayFast.packedGroup 6 0xcb419c892b07be1d7c47c45dd8d421bd446185db0bba249a461c433004e0fac2e483ef05da227c35086f5118616fc32f863304f1230e2ee892e8deb1a8444f82ed0b922bc444c83ef07d616fc1f783eb1cb6197446488cb0eae2332350c5c907de0fac35085c3065a1bd2460c8cb0eb62332350c2ed1131175628e84968b9b04441ef42ed85da1724219842527d20bb449986e515e1168e36f86ff1e510bb617685a30b9a1a822d1d1e911820bb631982ed0b92168c2ea88c2816f02dc66e48c395e21b9446446638cc63872176c2ed1cae18bc31985a915e210cc21588cf0cea4d3451a85d1118523a62e28c81050631ea467c433004e198c13c4371914622843b2888e85db17243478111804e24b4599892d05da18bc3198b0715e2168c0888371164623a4467876511a923a61f783ed11d223bc47f83830ebe2394596893c91d30fbc1f6839107161d5c46e88e912022cb63698e3a9647230c4694a959646232a461c939071623f2088c0270221168e1f780270036437c36285a285db24b41f58b0707de2a542df8433004e2cd45968923166e09e417688c2966f0bcc461c5db11852cd659a801b20e2323414d8f331a7a0a3c4434b35804e2cce1768ff0965b10cc2128b2d0536191a596c92d0866009c31b827905da23062e685d5118124b616b8277084a2c1c54a829b247624b421593ea925b0fac1f785bf17962fa45fa85ab12592ca672b820a952b2c1c219842508560fac33d8c0d166a2cb45f28b33152a2ca49b64b35886619ec21293e8965b10ac33d937916592cce212867b1ff52cb6583867b07de0fac499892d1cb617744634b29886610941f7842b195e1bfc7284b2391761d944644b21926a24cc3b288fa963f246c49a876312652c7689b8f7f18912c5649b875f1265237e46f876111cd2c1e58a93a7160d2c5600d90710d0a10cc2128fc516a62ebc147829b11a12c1e342829b160d2c4e49b875b12692c1e2198425004e0fb4583487f82d640ca261c3ed07d6228426184ab10fe451c4494533886210ac8ea85329623100c6c04b0d9b4e3d02584c6cf04210dc6584837106ea2352584c8cf06fe23fa583c6430c8a3b3472c4af38022078a578cd8107d62ba62018d7495af103c6cc4ad587d62c0a569c6cb0b3d22ae25284bd11552b3e01d815501112b2e67b923e840b07cc1028028956b11745c14ab3828e342a558c4d527152aae1b6831a89ff15449b140d389f2034c27f40d981b24b7c06a4311862202c48bd4aa9865a0c8c8c14a978932482424d4a95845639043354a8f8b322a3c6bd8599007a37b2547c03d0b3237b420a8c4a951b051c6794a8b85123572239c48308e52246448813495130a3419982af0002384a166c2cd0c264b22543cd2702a23282535c35f14d51dc637f86c30ee21caa332c665256527763828730896f277425b84c315712a0e195832d06520cc419790f4950301549554a7d89b6117c8db446988d212024cbc2eb132d29ee0789382822f0d7c8998069022d29e601d8da285e30d6417883de94ef0d441ee4a75899e13fa539c445233529c681b84008de3008c76b43a186ba1bc21a6c35107bd08ae335822b0ce108fe1d08217069a08fa537c6070cee19aa520c55526c51fce23e847f0fe51a4e6c393db1a71163e1e281412399162e2c586930b1d28d65208a3494db16ec7014a6b843e1dfa534c54b143b112450e4a67960e2c243b28af4949b40443418a4c937326ec4dc876513412996873901e94af14fc5284a558cba1e52529c4450a8a29468739162949b446c8524a4b8cee433a3ffcde30bfa1ffc0078dfa87f31b8c37083f8949319ec8674a45865e0cac0c9462d8c5a18ec21b4a4194822acc3ab8ab094831d7c3ad8ad2946b2b5c55a876515a916ee268842d0b75289e1d583ad1dad28961a8835904212856219802707560eb413f4a0f883e1882506c4c90e26409a505c1d1058e47c2504c2a10c1a118416791f104f6007c01380a3025a2662503c7011dc116b619c832b04cd024621d80908a4b14948af421b8436193c2d640cb8196469a501c3af032528061e3828305c9195e39b8edb0cae107c2d4851509164ca20ddc24f03764e8c03a820b0da61eda4fec25d13f70a649a949db8bfa42624e9c28d20be21144278de30f6a37ec0009162938b14e48bc49c382ae135476e9073032526c628c82ad0e6a19c24d6c29b200e38124d1c287046a46d24cfc15521d126761b582b71e252666306843d086d265e1ac821f04c1265607980f492eb123c200497196ea49945d1496d92da294c3b08a4892db1d7c3b48a4a92d3114c15787370cad259603185bd07f9256e341900492af0abc422884f1cee199440c87f5103e387c172876120d5253e899811490df0a4c764486d8c0e15a42b7884188ba19e4795480580f64ce2352c0430d491e363b890cc8ddf0d74377478987723ef23bfc3b925411dee36392108dfb1b248ee40f381e6445a02ed13300b91bee3638b168def119c84546f38e0e395432246db8e324aca358c4471f091a7e12e8f808ba7183415090c30c8917062e0805700aa4b2a2e0c06f00e2092c6f0430f8892111c63642778b8208b65dd81a90d5a1a7c1858e7d179e2fb430c822d169e4ee401c8c251d962eb45ca8bd70e321cc418a8ae8845b2f3c5f686191776004c0d486b10d3e) (ReplayFast.packedGroup 6 0x129445691d512190d261a489210ebe24721a4c7690ec224ea19cc8bf0ed22322182c305118d08f649b87611235033e06786c311020d1c27a83a1016e2bc411e86ad0e5508f636186dd1e521dc438288df06de23ac3b088f0819f0c1c2bf83a115e216fc47283490d820ce446580cf03ba176c49a85e1126208642b8858d107a1fa41e3823c86730e841a3888115e2171c279890923d22c4c1ae83388b8f10c421284f90d8e39a449a45bf8742162c57880b70e2a03022c5c38711c112b648d835d09e624442518906860f0e841a38881016e2bc425683ef09ea0c1c9748521922e1da44934307860e245c3b08771125512b61d0834711022bc425689290ece1d6c48b892b09e60d7448284a3121d12b605b830711422bc405b83a107de169436884978eca12e44844485897223ca1d6cff704210e8606d888e868f2bc405b8617068d0d761f683eb0ba90d1e451833d816e1cba19cc4a312290c1e1f78306840f02dc57883ef07da0ce410386c511ca167c2f38b131c760dbc4774339804e006c7fb821123d224d2183c6c50b490bd6366848681b7036c44f42ed804e006c3658b0881c30eb49aa40db81b603841f142498036008403840db81b609241ae82f50b99036e219802701b60924013835d08664b0413c4249849210cc01380db04920bb405b82ef8222221a176c42500360232124c2f5016e1a34176872f04922bc4013801b0042009476582ab144e228473683df0eba289445286ff0fed09261f683eb09e2158424b824911410bb605b8af101821c5445142218a421fe2088d3931599038617a8433004e036e1778278819f232c49491fd11c902de11084ad022210cc01380b706a20bb205bc111095a170c18380b70cee06a42198027074218cc06780db086610c41f6833d07620eac3878e5881b70b5413c40cf8742165c05b8633019e08c40708111095a170c1f1830701b606a42f58af108660fbc01383ed06720eb4960832f066209f41a38e3b090a0a0c46a88d30eae235a242c3eb24aa34d21d0c0b70cee0fbc1f58111095a170c2e380db019e08c42fa43478036008496a430781b602dc33b84ad019e08c408883ef07d618bc2e185c70be9036e256835d0b7d02de2568433084a02dc31f8597074202dc06d41db867a0f7a06dc4ad02222bc458f8431004a0f8c73281b3026102de06782310222109400d80b70d421bd446840b7895a04442198027016e0d7417640b7822212b42e180cf046218f485481db0c3210cc21283ef004e006c21583eb0be202dc2e3907f075a4b041a68329068e289465788e1124a0fb40ee86c10b1634e441e879d060e02cc23c8485120d02de06782310c7a42a42568111086610941f7801b085600941d886ff069a0f7c070832906b632bc7e180db124a2384457890703ba02da350c02700364852256c4ad111d17be2018d508bd704442f544ad822212b42f5cd5107d616be2018d4e8a3b1a8449c8769123d12b61e38af082e70f1c6ab40e1804e006c2cc8210819f033c07084ad1bee3fdc1948361116e233c1b788b881c3033c2f5822107de0fac28e80e10ee6374c2f740e195e218640ed8221095a14743b180cf0c6e0fbc2f583eb0cee37442d7892f022205cc3a683f31226234c49383ed01c21f3c405858b0706126c0eb88e3065e47920b9c3eb0dc62f2c1f9891281c32bc411084ad0a3a1d8c067863707de17ac1f586771ba216bc49d8761123a23241d1821f125e06a40888431084a0fb4215862b0ade159c3a681950a0a0fcc489849b0a3e038419d88b505aa024c0b945af87da1d7c46b8383098a239c45884b90b5e242a3b1c433084a190c49189328a3b12b40678af10c5e2c54067863d0442165c21983ef004e0fb4257ce3b04f912b64428221117612bc46688fd07da0fac26288a9228e12b2257c885019e18dc47d430586c237da067c5eb110a088457884af019e23e45908677114e23f418288ff23c21d8c47b851d095b12b447a48a795e2088425788f9019e229c491893b0eb624e2453c1110bd612bc10f822115e2221447c8b210cee00841dd91e105aa429c46c474d87d60f1c6a744af8bd622141108af11176232c54a88c10ece231c45f86770e9a478434c851d242222f425788a68bd7221411085eb117610cc013827904fe24b431b88c6925b2bc446088c70cee0eda467c6dd086610941f7842b0e0a32bc9b845eb844210cc1f7802708564cfc13f88cf0dba17b42f588f91fd61c149b848cf8866009c13f8279110a088457888cf060a0edc33b88fa860b23f4480830511f5233e1108433004e09e457888cf124624ec499875b0c6e24e2491c7650ebe24f431b8936919f10cc013827f07de0fb471d83b70cee233c36689330972241a47cc433084a17b42f5863e91b30f1c1e48d06910b04442198027110a0d6417648cf8866109421586770cde177c31f40cf8866109432285e9019d233621984250bda17ac32148c397da2f3a37ac08d11d11a863b287671239177618d85d78e0a21722e6c433004e0bb696082ed07bd16fe50a85cc86730084215809e8443076c6bd83eb04410bb61d5827e83b704442e482ed113e1a842ee86370c5e076c2eb833883b70fbc013801b07d624bc49388d30b7e396c32f88c9041e23640ed82d91a5d170e1968e26867318bc57883ef07d6248c2df85c30cba))) (q (q (ReplayFast.packedGroup 6 0x13ee00d860708c210e45368fea89ef18a4002838705cd13d61418b3a89e71c6c7ed44f1905e1fc2266c40b1851130e306827e8973088c2ef8e40895f006c4d644ad9eb24a22255c161216e135424b449ba2f2106487e4497803602ac01f813120e6064c79f80ea818b1d6c3af89ce817f14140b591388007031400180be890b427c8d14393a1360bca1c7c393071e26021bcc99b12b20de44c8448186a608049214433893e386c882443180361c249ea874e885729543cd442584f2278c80544058026353a1f9c29d1a6d0fbe148828b1a5d0fb614f864687d735b42018d78874317f44ab8622866348f496c4249880635b211ec14310fd086e20783e083b71234028883683af087c33740b7865e3d7a013c33103b5009641a876c80432fb45d9401b816e075c00d8787113d006e44f801b15e2075c3c0821a8037006c012888f00422252012c1d70d86225400d888f03ae1d8444f823d114900863b488a08037075c013801b0042009405b878b0f0a12120ebc24903ae227a177c32f067e099a0ebc2ef03ae0fbc1f58e5d03520e821d6c3b306350e8639a84330036008421583eb11322b5403783a1075a29ac33a88890c9e365c6b984051afd0eb644c873507da0fac44185331b96224c1f985131ad90e861f586e30dba224c45083f30ba230021a7c21f24550bbe45280b70efa1de410d41d78bda075c05b878f0437009c00d8021004a12120ebc3ad084a006c05b868303ae023417741d7804210ac44781d7013e09b421888a283af223c0eb80b70cfa1a0c3aa85e90bda17241f783eb1cba0eb4013801b0042009445188991142225c1d0834f0dae218c41f84811112086c452877d090b130c7364481843e0b541d9843186ea22320ebc1d703f2223c45183871115075e0eb85e90bda17241f783eb1cba02dc3aa88a31132228444b888f110e1ae41a7861f0ae21b5c432858887c310246b443ad8492227c219802726d1092612483eb16390e861f786b70d7a1ae42d28926870b0394501433d8e32322219bc03706790c1e19b830686e30e2c52c42078066081a1b1c3631bdd0b4601f927e848b0b44122436f88da14921aec45912c90d3618590c486934c2c35743478a7a46f219ec28f0fbd0ce601992ee860f0cbc9924305885241d217ac55f0a510bce2238812808b065402242ed8aee4e12108cb732495081e14a930e83c3114426641b180b24be206dc14524dd033e1d5834c81730d441d583e0816f2bc405b80cf027202e406d81b104220bb417983a1162603040f0893d0e2633a4241820683c32bc417683a1019e06c43ad81e085db0cf405c86c30dba033c09c8431084a00949a883291e863ca2108c1b10172033c09c801b004a084206dc1b10172033c09c801b004a036c108c0dd0ef6035206dc0db05da084447f80b9019e04e405b8af105e6185a176c0b9019e04e405b8431084a1b0c37f85a30e520ca49a8421185da0842179c431084a0fb428086c7090d0bb61c680ce8423033c0d881e1870a23920d8cff701732bc405c80db06e102e60f080b9016e05cc06780db15e2223c18586cf0b461d7c1b988f08173033c09c80db15e2006c01283eb0172037406a86cd246e06c427882110ed20d2448d823d8dbe1bfc0d48f28842323d425588f68363033c09c801b004a037436683ed090102e606d823d11ba02e4241848481732bc406d80cf05da04e4212801b042224043ae88f709e223cc05c81b119b205040458c6e83630094218813107da0fac0d89189093622aa176c1a911f5084637f86df027210c421280251e521b3410884fa847b2bc41f6875f05ea0cf4067813915e210c421284fb047a0f241c2837319b2239c46d85610ff108f609c8431004a081c108cddb0261081e48580b911cd078606780db11fa07841c288e283c3033c06d88fd016e05cc1b988ec82e71b3c73940cf95e2109444083470742033c103817303c213d427b83490dbe1bfc108891d060e06a479482ed04a20d72108caf111020d1c1d0820703c213d427b87690972240a0f0c51d09e6125c450417383c2081c1d080b707de05cc2cf86cb042208f44714211816e2bc40b983ef0b3e1b2c19c417383c2081c06783a1068e220406d80b715e2009c00d821104260c140b98b2105e61a420b9c76907de0fac72d84f50a42246c48c82f30b9605ca182c1e1019e009c00d82130422081c1d0834711022bc4212830509ea13dc48e830705e60d7685f88d8860b078410388e3074208f61c3893883c30e840f08207819e02dc013801b060a081c1d683ef0d8a179c2cf420787420d1c44080b715e2081c27a87710479081e06783a106de0d742c5820686df2bc41d08b13019e0d1c440843307de0fb436486fd1c76057498888d8860b0e84578843307de009c1f6823123d20c14589836f14ba1b24257436f95e247a41d08231060a2c4c067834711020d74103876709590d76013801b1652084a067c0cf23b2033c1d081e1868e220405b8af111421d944518af109ea1b3c7278348819f036c05b8af1019e078459080c106ba1c5449c435d83c22bc419cc3a10eca228a0f0c0cf07420d1c4408af109ea078448d83078ed224ca0f0caf10742033c440834709ea13dc18380b706ba1da4471836f03ba078419c88d305e60aac0af88d886df10941e490bf1a090d76481891d097a) (ReplayFast.packedGroup 6 0x127427dc14712a9097e46a84fb0bde416c010840304be32fc02885a527a61ff227dc40320b600844698619118613ea266d05b0b4a008218bd1d7073d097e3038677099a15c446683e313490156079849c8043100c6a888d500aa0084154840317a61552010c61916ce008202ac25f055200ec80f87ab1bc6232c6f490811682059402a8109234103d66f1908102ca37a41568051089e204433b860708ba19bc83f85a90b6e1d2418b886b091603d202acde311aa232c84081651bd20ab4028844f10220aa433b860710da20049698f990e9e1d2402a88e799a24d72400c05108061ff668690351af11d3e6f1908102ca37a41568051089e204401d845d1f3219bc3a485b700de21ac81c46f98156053c807425f8552235412f84030cee181c2308c0d0076014c2f58555915a34da12fc8d5055200ec02985eb0cee181c2308c0d04be112c201901f0f561ec440b87d71a1a050c1678fe502ca4abc2aa8d7910823602225c4031aed0aa620182a91aed0c2611982db0ffa0e5c1cf88010df20c22154c4031aa2100c22582a911aa239c87087ab1bc637a40a482ad0f66201c03e86771c3a34dc14288dd0e9e100c26d873b0de23604470c367231d23760b189588897112c82d474fa0c235e2266c5991a6d112e15488e7080632fc20188d50e9e343402990e10f56205c33b8f5b1af2112c264853d24ad0aa62018d7711c2100c47584cd0552102c62342a991aa237421e82a900a219dc20186a124aa23640a882a10e52165c192814b22b123ae7f488e291cf100c6734555879615540d148e58a763282470c40311ca239c50488e091cf1334472c403202632fa471c403190d23862058c2e91bf396439444cd8806133246ec403081630e246dc151204523666738c4b1a1a41bc6bc48d784f2190c0e4906291ab100c469c4091af523461e58f2e8fd7050c3f548cf86260e7a372ce431e3d153605580288a431dd486644f1878e1c5c2a686e50a4213c43b748cb880632fa11cc23911963182466c779257e3422465c239188e08dc6214239a692359411c8d3291930ca419a826726ad231e2cc906491830a2417048bfa1a6315232cc7150cb122f60a68d849177474c23185da9173093c7cf48b7a77a3402310c62107164a1245ac03d116302ac0e6802890530db418841298026014c01e81cd1fca3b940148129105103d607a8344915f14e499048ad807a0b2614f82c884f70a6c3068ff104f6008c0e8836b02622b2c07a816288633924218866a915731a480b8c8a8d97155c8e7457b8872181c33d82bb05363fec8f88a4920f21b2c2bd81d50e1509d675c82751d7d1d3e0bb8fe48e9b337471c8d3a8e170aec20e874d27c519b633d82bb0536370420e82ff0af60f3c1ed8e0d0cda1174385874e91530aec7f148a781d6064a452d3950572007c9a148a3862a051c00148a18aca4b12210c421249d227e66390171b1d22662a981432491225e38c8fbb1d3d225616588938302026a447c411184d22360b28fa2911705349b548418c0e2102444c285006a221e2a88a1c910b3ed483445b18b624072441c1511f8122063a08c5690ff132429c8f6922e52196000800b1bcd161e35f858690c70d9c305483f8d1242821ccc1dd073120f614c8ace906f056c903482f831e0d1212fd01504be3022413d1891e69202e38c931718c51fde22f93448fd315bc1f1877913411f7e21f85ec8f9f15643bd47a3828a36ea3cec719141e1d823c7c6831fed1e2621e8d868f0f118430f44fb88c2181c33b8c0d09f51e1626a85da8f03135430f44d989b2314a3bec6130bcd1dee1e292848ef30f141e48d5c8ee71e8c3e280028de342046f48165055a1bc409b4771814a379a3b4c7190aa646ac40e8eff1cd63e3a3b3ccb5002634ba26cccc70026356226bc61308ba136426b47638022446236dc2910db51d8638c8ede8eb739e415790928eaf005c843474d88ba17a426b472b862a11e43954747862a000a395c0fb00051ca621e860d1bfd135e22e8c0d09ae10da387c283062a1c5c1cf4709807236da380c2d119a60d548f246f58aae287236bc45d09b113fe70484fe840b2574510894c8037006c10246d180362a02316c01b0c59045e00d81168d9f006c50340eb803603aa364c01b26e9017600d805c81e7006c07946c78036253a362c01b133101a600d80688d83006c95846b9803644ca35bc01b24051abe00d8e028d5b006c9cc46a580364f02350c01b205d1a6e00d9290869b006c1a6464f80361a92104c01b041118f600d904c8c67006c82c461f80363bba2f6c01b205917ae00d8e928bd3006c38045e78036432a112c01b0449136600d84d88bbf006c6fc45db803638122eac01b1ba910de00d843683f7006c0fd4029803600a22e8c7470e1d17363a085688b974cdc7b286b08b8f34b469545bfa42e34122ddc01b00a6073414f8e1d25061a922bed187272113ee00d86770c0e10e470184fb0b761a6c2d891150af9169600d8b6a8b471a048d8459f8a8a280476384648b1b207440d87c51bc6030c2c5c00b1bf50b2600d8e1d039a4a0c16491290f1226522c4c6b10e2e15447b444f78b0608dc27b4577899214e4274426f803610ec9f2845f099e09bc78245718d063f62299c8271eb2000a294c6e12645149626790b88a430f1c173451d8a8a3462289c14d1b7d)) (q (ReplayFast.packedGroup 6 0x96462548118e92031c625874904b12006400914a81b71c5c06d83c902ca49741cd4749818e00842088c4915621d22400c36f14791d2606384110e9231023f4c4131a791d2606387490e9f10446264749881e10443f487490d4211640638801185a204429c84c918a216d46228a6f0e6a1d3a408c45918a216d46278c4514de2224440480188221a8406391f518a11d3e222901f0f56205c3a747e99dce1a823ecc48b0a291d3e28a848b1f651d2620880c7184d1ca62248de3102e26c488846a1818e008433dc4111891149e142913c89ff004c88f434784623022063d013018d0bfe1df9304818f0d1c55880c68587149c33a40c7858613fc1a390d7018e43e46a88d7b1a6e32fc6bb823721f2354421e86a11af2051414183c502d614f40d187d91d0e0b9a063c4ff068e435c6bd84ff1a6e13fc6438d77197e0b0c01a90af0f663a1c17f8d79018e3544142823724ea360442082ad03d30f1416f40c78cf613fc303834708b235dc1618c87197e00d485782ff1af21ec470487b30fc6050c5e98bcf00b20a3c0f480c719ce1694703872903920c4c8ec81e30bb20a6c56840c7862a11e407d80c683d313fc303834708b2321c147867b1aee0b0c65f8035215e0bfc6bc87b11c121ecc3f1814317a62f3c02c859119ce16940e48e0703d20c4c394c72908ea29048d88d808e53455c8c0810d105d164601a847904c50bfe3d88e090fae1eac40b814302d6114c17f9260858713fc1618d0c89ff0d1c3578347156216441a390d7058613fc2078d850aa6435c87c8d57087a11643508d8d02d605147a0907d0fa11c2e1ae8df08b230d1c55885908de30a1450e45918b221abc1a345a5807615322c8c34721ae1be41a3859121ae169420781430aa6112469e8697806a4922337d0d70df119b62078d8c8b4b17bc1a3459185860d1c27fd0d709e3103c6894347868e135e0108d68868f00841a38cbc895b0c5409e8a2a868f0b0c1a3843d0c322fb42aa867700420a843948a4b0b2e164426b8d350e2200e49cf90f90042353c8128139054235b42ac816b05060f147a087d30fa2200c6f1839b0cda44421a3c021197a008416185551a6a12b41a38035273e0084147808102821eac3d88de30fae13fc2d28d6b0aa61fa442082ad225a011c6a784f1078a33940d380f71df113fe0a085591a9e35b40b58f4089e31f3c6a743478536107412e867705760bec1d58ff10032007c9cf802109e20d1c8d8938689e30a6c20e825d0cee0aec17d83ab1fe2006400f86070872256c9c343479ad605041a344ad804232121a3c449190a35b4836816b094612ec1a344a7878a49c217fc4a70d2d0b0e7f484ad156213fc25690d705fe0b0c69b8d7b1aa235dc47484f11b010b0e16b827708b2181c33d8c0d05760a6c706866f1fe20bf416185bd02f6008c67b8de11f910bfe27f82ff190e34dc6a88d77203e05343d88e090e7635e48308fb1244a339a27fc4ad156213fa357d0d7224119b6156886289ff19b425686f111d2435c37c86af0e7638e427f46f9881e3612357d1c121ae01643d88e091dfa103c35746f1a1ae01642d882ff09ff4e6c2078d85117a33b46cc807f08f213fc3d846af9b0a22f467690ef1b1913c611b84f08cdf19ec14d841d0ff23bea336c4ad0bdf435c2dbc40f19190bfe1ed82fe8b6300ec08484b995061be217fc67b05760a6c17f44ad804235a425c8021095a321469a8d4f203e1eb440e85a50af729cc6b64555804235a40108501881e35ba25cc0211ad2008425684b91909053e18a8147029d12e665e8d351ad6353c444901f1aea1ec4704814d0e7635b48308fb1095f489467244ad915219b21f8c53f14390f5e2078d3c85870b0c1e782fe85530f1c3874263862a2acc19b84ad0f5d097e3608262829f2bcc06140d1807a04247c5814f234205e4068425b887a0a840a8808e81eb052c1e387171e3243b4387402181ea008487c905a81eb008486988e3080603d446a802105ae09dc65f825b031a0a6c6eb425b8cf60aec14d8ff10a52107400f81d110ce28f43fc8d4704b60f5a07ac3f10806097c9348051089e235401082d704ee34dc01a828f1a1640cc15487ab02ca271c33d82bb1fe214a4011801f1d9e03d40b142a988060aa43d58de31001097e46a8403097212bc2808e390f56097c03f44b9829a35da257c4031a6e008414d841d06da0aec46a84030cf60a3c25784231df61fe49a089c6895f0a6c15d867b0c0e3fec52488d70b2e08c49b2872c87e3100c643802105ae09dc1f8857b095e10e426a86af119512be2aa8403095e050468644af880612bc1478d36895f100c01082d704ee0aa43d987ab100e378c6f482ad09aa10e433d83f10c0e0a6c83284af0de229242cb859106ce1c44385839b0972412a2aac02105ae09dc1f8857b00420b5c13b83f109aa054c8089189087219ec30382bb053641947f888911492165c2c881d106d61c2c37084b9068a0f5417d45019bc6008433d860708ba303416b8277080637a4156866f20fe16dc3a49319138d0aa604280351a6d097e01a803319bd008612f82a9133e008447144cd88720c9436a87270a01097e010905b11c600e49f64021a0b6008412f84cd11aa100c1f88d79091a18644618bd30aaa339c01d810902ba02b426a905120620db435a8e590b61155626a81532312) (q (ReplayFast.packedGroup 6 0x9c064412d825e08a2092c1270c3d038e00d805d0c5e19e406486dd0dbe031459f8c190826308a064c01b00ba18c40d480c70b3a073c436405d818e006c2ce84dd039e11643038c0d00ba232c07180c911ee058c726812d035606e492981c726060db48bd8905091e14aa064c0c700ba232c303845909ba038c02188c9025a049406481c6824b232c26e80c700862324071860708b20384606801b09be031c26e860708b2038c4658043119204b478f40e380ba031c0718124825726944cd837513950496063801b02560494104859d04021bf422c81cf0c0e303447b925311e60db48bd847307ee127c2fc412b8036049422c80c7039e181c60688f70b3a494c31688cb06e20db48bd89050906456a092c8cb00ba031c26e80431192049406480c7063211643038c0d003616740e7820911ca40da092c8cb09ba031c02188c908b2181c606801b0256232c47f865d1349017622c8607181a031c00d88f70256031c465805d003616740928e4d03af075c1c78993072a25ca0ebc94d12960e444ae41c7802e4a52092c0c711ee11643038c0d003604ac02e801b024a4cc406382010dfa232c479838b056622dc0e381bd03de075c70e41ef86ee088410e41d78f2619a424f4125818e23dc46584590c0e303400d812b02490176063801b1196137402188c900b904b62d6835903ad04ae31d93ea824b2a7447f89510706253202ec04308b2181c606859d039e494c44880ab20e63e5441381cd1c3a03ac8948319221614c478f401b825a0164063803d03f6087c26e826703fe006c02e85dd03de00a4071c1230635017647681ef00b2094c9ef92510dfa1164353834d0cc60cd406783af0265006e063805904a600f4303863903f207cc00d8ed100da0174071812b024a177c1778114866b031447a4267825a0164063821f03fe094c9ef888084a700f4129835500d907fe475812d818e07fc13386351da223e410f81fb09ba177471481ff04ce18dc22c86350bd2217419a85ad1da2031c86c84a10e5a1a7471186070bbe04b41a981bd1c6a372c1be4353856615ac4b68950825b04b418d433586ee25444a683831295099e2ee860708b21374063821f11ee16b40eb835303fe07ec7118e291206058c19a8489053e387486c8267043a13742ee85ad03fe181c22c80c7043e23dc0eb890302c607ec14f831b06da3f0c0ca835f1c4644945458a87082230aa32ec3831321099e22c85210cd24dca10ec9a513921d7c4e641ff91be13740fd85dd1c4638a410f80c70c0e23ec0b1819511e6049c33181231e22031431c865d06a607fc10e82668cbb23fc545865c91ff25dc983898091f7237c26e81fb0bba388c714821f018e23d433180c491eb0ddc47a895112ba07e41c3894c91eb0ddc1c5c95112ba0e2c4a548f38636031a3b2c9cb13921d944d2465d950e30ac2098caa8bbb031c22c85dd119632cc32e83fc8bbb237c0fd80c7053e177410641fb843e116406386070cf2303447a88ff007a016447d835f04863a3407491eb03f63ebc74b41fb91fe23d410f80c7007a23ec1af80591d1a47ac47986790c823e1c73a81fa91f7031c47688fe816f02dc9be48dd8566237247ac21f018e23ec47f803d00b223d403648ff843e23fc39d89059bda35e46438ce720c235da481c21f12b237b445e4901853e083247fc21f0566058c33c895891fb0a7c4a548fb8cf2237a1bdcaed15c20dec57d48f9824e0c6a47bc619118522de45b8c730296329247ac25311e74f7c10941258c0e18e400d81251e2123c69298f1091df197475448ed807a3fca475c0c7007a084a46fc0c711030a7c320465f9102366232ec65f1c3903164d580c51cc6269a250c4590cba128420042ef8ace070a10fc0c705de06a410f845900b222b4353c6e30d4d087e06388df063213744758267043e3872475c0c700863fca448c0ab1121238e6c685451b310bbe17780c708b2181c60688df06170c2c4564329970a4bda177c2ef08b2181c26e80c7039e0ca447188df063a0324472c3bd181a0dac98148e3818e137419484590c0e303446f8319206e010c4584335823e0c6a194c3350651148e4c6852306ea0e1c4c5473d8f361cf47ed4213839a0a7c10943298652099c5c742ef85de181c22c83bd018e237c18e8c0d039e02ac185889085df031c46f8319061611643038c0d05de02a41ae834485df237c18580c7063211643038c0d206e010c01481cd018d075e17781d704cd0ef61de83b90ce1237e06380431196455246bcc0d05e20f6474b81d79bb2075a465c29f018d22f645e8c97029631c245ec14d028e33d2431ce8510c522a664b88e51931224692981308b8f18ec2f48e5086ef340c63a814b194d0dc62e38aa706e22b8c1bb8aee9103104c62b486390c62204573838315ed22061c8838b15bd218e5508ac7070e2ab2350d15723023c5a2e3c3bf15ba2a9a26fd30d0411137686980c689af37242e340c78042137c6b484d7018e438c26e40c7818e137c62580c7082a17e226fc6a109ae18645f684dd018e37b226ec43d1da2137426f84590c0e19dc60688de902336140a58cec8e93104c66244d78e9234dc3a484d70e92204464348418eaa159a408c74910223dcc06388411aa2218c11a8c4a90db494c7684863a3261ecc743828f055a0b8a420d1f5102120be20a8c2884b3) (ReplayFast.packedGroup 6 0x1dc7d091a719e20c540a3898f036e2532012c54522de080c39b81d70049087637989cc804b32d4620802d004a1192101c41118a904b600d875505ae09dc010812d1a760a3c0fb412d825a15140fa81f3006a33240fec28f143907d60f98d40825b04b45148c4e825b15140968035051e28743a48c2c825b1fa46204025a492287440f839507120092079cc550826365a013c027025a03cc00d8c99193e07ce39b81f2825b03cc0968d7883e707d44e6412d81e61d5416b8277004235dc0968d3681e7009c00d80f303ea322c91c8c9081e7009c3aa82d704ee008400d81f503e6364422380f283ef0a6c4be40f381e6360c69d814d0d2d07ce91c81f283eb1d5495b874b1caa47847ce86990eca399c18041f39b123504096d1931c16222a013c027025907c63aa85450e6e06ce2b38b0a804f1d5416b82770042006c079916f0366119440e881f10363bfc41a8817004e075c6448c8b0e2e132439b88af0ed6129428a41d788ca20743d69192836736446c48c551922350438b814d006206d2096cd77190e045c6bc87170992038c12c40279a7634e44458c7a8043008400d802706360a7c70e870507664f7416a833f06820cb40969065151e0c44364412d86361c140d98e51025906ce18d8705053e39449ef820c825b010c12a4021804204b415288c6825b00841288027054a4bf418d87050e59038e0168c4a80430a940719065004e038c01082a500362a3c70e812d02a613548c482b71b320d3c5fc82408043009c07182a5003639540e68e1d20ca2a3c096821d07aa0bac804802103663b72096ce3f0dc9038e013812d06361c14728919d01c504b6152801b004e395418d8e1d0e0a04b4175885d1ca20832096c31b0e0a1cb4361821c81e715442a28d82804f07f401340c792de269416d8988804f009c21c860d053e1912013c027018e170c00d922b1c39031e00d8027256e0a94320859d0dde07d42b38020804f0a7c01382030036031c070ce1d01b30eb49ee40c7804e080c581801b0c82167406381f7063638741d982d500ae169455440c781b22c0a013c29f004e00f400d89d124161902013c29f13a20fe4320859513a203cc00d80271c520f3c0634027803603cc95b81f10b8648ac0708d5d004e04b406781d683e319042ca89d1003603cc1ea83cf206e0ff438182fc81e703cc36e86df15f22fe2079c29f01e5073e4d28387132103ce320859d01e607c424081ce83e31bb4742856714ce07cc6ae40f38c8216544e8801b01e607c424080c706e20ecc7f840f38036190417d91e122fa167407940278372009a10ac2150635080e8be8b0281e71bb457c80e2818f07c41268dcd0482080c0798a70804326dc4e4875d1399006e12980c70042006c90b8e9086bf49949764353851619621a7c5c908650c3631e85ba84030c3410041ef9c3207ba1a6c43912b50d0e31e92f6866b10ec3c441af835e0e12175c2eb069d0cbe2288656865311142834323888e1952185c84d1e790c1e03d87fe85df06a4315423f85b608fa16ec2890b1d06ee01e81ba85b3094c92d42c984a63ffa133c43b0ba506de0db807484b305347e342558636175c10941eda73e346a073c053013a434401e832f0686039c07581ed1f59094e00d855484532bec51d838115d9087e6b5814b19c908560678f1e84130f1c1bd42018e1a11c435a41ff8a0235a20e7c56710c5006e063801b03fe2d1c22c85b514de1bfc33b86071c9230342cc81cf04020c1c3a082150be23fdc361879f12ea1ad2100c67708b2181c2da8e4914de30342cc8f73039e4334290878d0eee4b6c39e8255042a124c53841ff803619dc06381fd853e457200dc0c700ba00f47d7801a83f714fc6aa401b88b2017402c86a7018e006c21c81cf0c0e32bc78884d309a245ec1f641bda35a14520d5c45900b249e2097c1bd025e06ac6d68d1e83f3116402c86a706ba378403941f595ae36020f9caf5158a0b7453f41ef9c86388c10641bd89ae284469341ab8a9214ec68e412f8aba34b42a28d28822f35dc29d8d7881c7197c6c040e192fa25bc16c8988804f009c4db405d9bda0962013c9cd0eb2272a00dc0c71c56009c00d812f018d006e22c801b018e009c02c86a709ba181c02e80e1019a038c083932b03fa259c95140e3818e016401e84590d4e01b40fe81f112ce032636892a280bb006c01380c903de0174063803d01c607c40d5811681c7031c2ce8059021e0c8c01e80e280bb031c02c810f007a1164353859d039e181c036824303fa07c44b381bd00ba1b4492985d50c760d1418881230ba106f601e81bd077a03ac95141ef819223720d5c45900b21a9c5558310825f116447740e3853e3c7a06cc03d1e3d032601380c908b2016435380c70036137406c845900b21a9c01e860701c203341948f3903fa43cc45640cd807a0f7478d8eba8193032401380c700b21164353830a8193116401380590d4e031c06c80c7004e01640648607039e006c2ce80e32306116402c86a7007a16940558faf03e2239403680cd0d41038e01e81f50a99032622c802700b21a9c06380c901b306a445640c9818e006c013845900b21a9c064829f0b8e031c01e90cf1d2a0b22064c0c7004e00f400d859d039e03642d0810901921e6c2e68792819318ec02ec45900b21a9c7d7886c804f017433c84dd01c6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x483c528802d1879001e2228007189a00b452b400780f2111429c84c914a2001c0168ac907123152071c0e305e613dc6bb8c871a6e407c3d580790a0e435c1ea8d7e8a0f34dc08d8d7b0b062702268c4d1060d0f762d4848b07b913de07182f309ee35da280ce0922d113de64381cd00b21694272d06119cd137e132811b1af610cc69b40e385e6321c6bb80e322c613243d88e090a6e144a26ecc4b197e480468644d7851613da268ce1f0a2241ea256c32d05a912960168a50894314fc5324493a296481475e4489a2021c44185448194ca0f5a239c14b10fd0bfe38882fe88e31dec0198fdf0fa511460a6917f0a2510ce2c19126880f05ac93943f9a0c233e21f6c3c519990fae26485370e3213921efc4c90fd50f7622888171032145c7cb924487ab17f444e905683db102c0f643bd827a46921d4ca451cbd098e0a382628713116c02f82cf1fdd0e166c685831a75039e22d92c301ce25f2179cd7905e619b21b4c28d046e431a179cd551b1e35e41c283690712371417943899af20e24179824921ae322c66183ab1b210e266bc840306d235b41d482f2870b363c1c283691af20bcc124805921ae182477e8d911a76120c1c4838f896626ba1c2cd79070a0e3a1d7d2d10fca00121c7cd7905e6363c6bc836907d60ea41c78cc287572a2411883aa871f435c1c782571b22322c1d5c2af051a274c2bf85f30b524b64429885b0f5a1f0474143a99c42326c9328bdf05960b1c966438f88920e3c63f8d4b1a9a0a341cac54b055e1ce21c7c38f055e0e54651901f13a62a243d9857f0462216498e85f2872b0a1c224825308ca2d7c1c0c81f0702206a1c7cca91b8e0e1e2a5825286d335541b48d8e86f7471c95c877a86d334446bc83eb06d20e1c1bd838f1c4a044c4a480ff01f630ea1c8c763082d0e3e14590d7071e330c6c882af1a76095c32d87ef0fda39ac40c905f1d864b621c7cd910ab20e221c5c2af25b10e26143906b103a207c40d8e6b1d0e21646618bdd0a1a4aca1c3c37b1af20e162018d6d05e60e0e01c887886f735546c78d7904920dec17943818cca3a1c42c850c86f7182469d8287055625f21bac7b310b23a1c3d58bdd198614346c84369864e35e21adc0350ab21bc2193c5690c0a26da10cc28d0bfa0abc22a89d3151237ec70f8e7920f64724329821906d201341d48326862f0734356426788b21e0212cc315062d04ae0958d7904b2099c3aa8025025b15740964347991635545328d3a84cf099c21c82f1054e4302179c411189d0bc60958d790256096400d8267079215746458d9102820bcc1c9882100661f6c67592bd24e1099e0128755025f15ac09789b684b300940958d1084130a8410442559a9212b467e420982b210e4047412b8eaa00942b6812b04121d542a4801b1afe1cdc1e48258841304ac0128d0c825b15b409641f1a4ca300a0d9c81f04aa206a0c0c01b1a2d04ae01287550ada04aa096c3e30ef22bd2095c545136d045e22d805f0e6e11142a2881b036645dc40b82ad0b523af428d8400816b05045d84025816a35e40128117016a135420185db08b635b208bc0b51af2009405a801b002a322c6c1812b1aaa045c8e1412b80264f3c62784071ad9045e3d6881d22de3e146c140b5822e10e409581f105ae060439b80250eaa006c0a9801502ee21a497883b7149e0f1c57e80cf07560f7c575835b025a27dc05a8c70825b0eac00d83b70512051c096826d05e20a7c04d8a9319be08d461c411783e206041e3811702561cdc012875500360054454856704b1045e09581f103021cdc6bb81171e96222c77f887683e3060401288a51aa106ce22d805f0a8a114439b881f103645dc42c88170b523b6c200841f0fb106060d987550036060421c81f10ea23f5c38392b71caa1bcc195863f200208220f8d239025506060d985450256114439b80250eaa006c0f8875123c2060475e84031ad63e1440f88351e9507c60f8812a836706cc09580250eaa006c1ba8c4506ee48e20d9c375004a1d5400d837b0eaa009409587370a8a0dd40d9845116160d1c1338c808367006c0d9837b8ea247840c08ebd0b5d0dde3a891e111250d1e01684652492207440f87ad106a02041ca83890ed904ae00d8d7f0256009400d8545088a0d1c532825b19210d1e22285451a820f1c7158c910512119440e881f0f5a3a1c764909705ce31541a38cf086eb2294012412b804a006c4528d5a804b096c1ba802502561d5430c88c3190e32fc01082af06e30dc469b4025825600946a8437582560cbe00d8d7e8257096c0958c8b004a1d5430c8bed004204ac00d832f1aaa111c1ba8cb70aae29921bac2af1a760dc680f87b3069f3a1c500432f9ace35346548cd705d7155c129425996164adc57a41f5855e11142cf412b803600943aa861917da00840fa87370255095642c8817065d07d622285451a8207d42a28d5b1922094e01a86f0843b1544532412b939a3f5c95b8e55025507d665d8a6518d9009e6ad8c91199236244448d40804b096c012801b004e322c648873708721d5414d821c83e7408445141d782a613542668a32804b1d5416b82770042009c21c8025003634dc1478d791afe1cdc14d812d8de6260a012c75505ae09dc0108025198634ec14780350de9009600d812d0eaa0b5c13b80210a8a00940fa81f304ba) (ReplayFast.packedGroup 6 0x95c7df8c09057a339c246814702a6290a087c0e31ad20fa45e983431afe014c087803d179e35ec03885ab048609a473d8b050136298c15685091029048e6e28c87051a15941558316819b34dc6e28c8702a621a40bb8261258d02c600382f3016209541fa8d69250e34340b5845301262f3c5e68bd1190e0da414690e50f563a1c42c8de310f6086404c8d7f055a184c34a89e3024603321facd0d02d6024c84087b90f7a1eb43eb843106d334340498c871cfe339c0e6813382663b7212acd0d02d6114c69b828708660da412a90d71afe0abc1e2917484ab00e469b82871a1a05ac22980931af6046c2c1823702b20fd4530909509aa12ac157825486d30a1c5e68bd1190e407c87287ab1d0e21646f187fd043200346bf836921ae35ea219cd371a1a05ac0498d6921021ee43de87ad0fae432464384319a1a150c3bd84ab19cd02c61798d81000e10c40588d69091a00f40e68055136502c643d8dc5190e15945e98153042202c46738147148d02c66e28c8717a6054c26a8211231202c46738499028e12a4521443185e6001c6e28c871b0215945e68bd11a6e407c3d987ab1d0e21646f182191afe141c86b8d69210205946e181531dba09861308ce683b7151c0ed442188b216d4309843087eb00e443a43b980924f621dac2ad229907060a98dc303823a2c3ab437985561082130c2850556051c73a89f8818f4a1c063413389aa010c0ab9073114d031e21d907702b2005c04790ad0e662914063833f04c2211c09940c78326280c88180c6863f095c9eb4255948a211c18f83c51e7e095436883b4818f0ee4063413384da031a066c03d039a1b4426a83b50e6604cc00e836b04da033429492a3018d0c7619f849906f902b60a9803d021202b49b79361063a218218bcac5098212a425989e1157e203455b400785e6001c8a78d871afa14e42228c0f080635c41fa8cc708b60de468a83830fce323c6fe81432492299401583171a7d0de66be84031ae2303c1bc43f5880635c46c38539088a13241fa8d1502d6076c6cd845908ca206c10193c487eb100c6b8837980b2361c29c8bf1081e365486b8d9b20d620743d691c3191e00e430490ff02a2170477e91a706d60de20edc48520d503ce0008dfa800f0bcc00381db01e60c9c1fa829d08430a2c4be43f5880635ac5ed84451a720a1c1fa8c4d046a1084660845b00be388464d897d12de4344163826d132e05f455e8a9a8843100c6b591b50092104c6c491b3278e36121fac287080635ac01c8a73103a207c73587dd1d0e135c6c283831f02435c6608231228236221eec40303fd03ce07982f303b6001c44e83dc81e7076c0798326840717ec39441bd880632f2079c2f303b6001c8b9881d103e39ac74380f3037a080c1fa8015185a32d4143823505c60ab47bb86db19910fd620180151979080e132811b08664d244b741bd8806132429c889d11362b240de820307470e0c86b8cc8840735cc8098cbc837b14e4264889d11362b241d1842081e7076c1798403000e0fd474882f322e6206c2648445060e205c6f180f30406132429c84450c263dd42da8459055a19ac8968735008e06f2079d1731036132422283071bc614e413280f30236184c581845908664d240248a8514fe231404b8805055a186c33884770eea2a4223bc4131b3110ce620843318a10fd62649173103622744028445060e20747358eff0a720e8c1fa805921ae3bf4678847910150fd68b9881d1cd63bfc20185390e32202c43f89cb08ea1c0410f43a38bfe180429c89b722e6207477f811b1382186c4e588af0e5e1dd43c587830d7e27344d289c90db20e8c25e847908ee0fd44a4887302122e4c30844739bc6468a1eec89b08420a747d5897d0272187443f433d8e5e272a0edc33d03b6312c00382f3002a35dc686840b1ad2017c1ee433d83b6312c6bb800705e632fc024833d08e623640aa8faa88e70bcc00381db0a1a0cf626f8cbf189635dc0248d37050e08d48da8d7f0c26114c264833d0b6a11647ba866b055a1cd404b87bd10623ecc24585370a29076e00382f31aee076c2868d0d08e632fc02983dd828a0a2c29e885f0a7a132414591691d36208c2fe881707b911ce6bb84071a19076e6bb8d37050e145c686847303b635a486b8d7f0bfa3a6a0edcd771a1a076c65f84c922d220ac4118e77102e47bc6bf8fe502ca486a0edc1db1a1911ce6bb8d0d0a7a34dc2648d7b0b0611ca28bcd371aee056c673848308f20c540a581510afa28b20adc10902b629e425a450d82a23eaa1d8c79b07621e42239c7611d324b42003c473000e0bcc05384f7851a100c6b584a58a721324228447385e635dc643828d08df132429b845087bb495c6bf43d588da11bc09a433da26a312a071d38f1935001e00380e305e611141ea8c89099245cc40d833d18f60f7463483071922435c08d912313810f7664491731036205c264853900b2111422d925719221f9c1ee8dfc867b322402c81cd0b4a31bc19e847287ab001c07182f3088a12941ea84a11a71129622283d510f614fc5288033015633a2003c0e305e6001c44d889d094a32246348c270a7213248b9842100922b2440d85fb1922378c89682ad1eea37b2252c74f07ab45cc1c4c81d0f5a470a003c0e3111e0bcc0718445000e0e244b084a518990e2614684450a72)) (q (ReplayFast.packedGroup 6 0x321c0bcc01d0c3206b45f6826102f2099c2d7801d003618640d68bed04c205e41338851080635b429f8a6504d3485c69a426780a64994967417982f206b456b88a10cd9098e22d8ada84c300740bc843904c209546ae426182f206b400e861917da006c133916f04c22f846c98a4d02ba183490b8ceb1fb24e6c69d83470afe12cc1314261835a0074130817884cf06b400e81790cda098600d916f0c322fb429f8a65048e00846a142558aca090a0bcc1ad02f209546aa8d53177a100c8308d4f19c200ec084817484ab05e488f81ac82f306b400e801b02f219b46c1916f0a96485c1a34179835a007400d844504aa098429f817919e241846c44261888a14fc1308179a0d6299440e87ad242e05e2130c1090076100c5fa8d7302eb4f5c125817484ab29cc40e87ad23861be20bcd1c31a7105d67db936102f205d455e41f98afe098a0d6c01d035a07e430c88c31b022f4c10bc153149907e66bc82171aee3e6c27241ad9af2007410b801b035a10e46c087251af610240fc8d68835b085c6bd8d771f3614dc6738483029211e451f840915fe06b46b44217803a36046a88217048e0cbc65f92171af235dc69b9061203e339c3d58de320f605947db4217842e091e2b2843904871c949184217997e35e400d8d7f1aee085c114c0d109c9085e15782171b5e3a9c6a24217855e085c1fc8ea71a6d085e69b81090076407c3d58de320f605948d041c19bc641ec0b281c083f7053412340e181c23fca0fcce211bfa386c92c406b876201aa0eecd511cf232fa0b6d0890105007600e80071ab100760b680071aa600746a8918b021d05b60b6800709c20c9c6a841ab8b5e35420c3c4530a7a13248b48187104617f49e2418782d613248b48145104620b46f18817278a1f6c81a81670132146430081a3009e436c1d389be82db001c6a8810f05e6001c00e8d510b5e37140ad93af223e182486b8d530e3222bc4158e771a5e1b6c6ad41339aae435c6ad401d800e35741798d51003a3204683924d0dd5043e2088c4481631b841ff401d9aa200742b281fb136d007664080b1003a354a058cc83052a11bc6b0401d852a1292003c2f3000e00746ce80b12316453a058cd7d191e1f0c0588d150282493404140b1816235f2063cd9b21ae3652058c1530aca323c2018d71088a2fc429f8a65148e34fc108814719dd0076099810f003a02c400382f3018e104426a8403087630f4624854722e2116c40f8821086e3a1c3ed865b055a3af40b28f41027a30dc85b827320a104ce17980070162007408781591a1a0f141458c4b08763c0c69b823505ce135468683c518961fc43eb854301fe4a140d293c919cd043e00e8015021e02c42018007003a057c21d813318ae332c6ba828b1e06350c23b8235084246d46cf4133800e007421d856524621c8c85f815f021e02c4179813304ce389458b848708d63f5c4d989cd0a1626da099c4031d21043e003801d016200546258cbf0516057c21d8f031a6e08d48da8d7f04ce44da00ec2f30162007408780070f860de4099816d080631dc6429171078a0ed4710416d913a05b404187ad103a45c49cf8c3d00be37f40168e890b520ca468b416d92fa05b471082ad04da41444cd81dd0f663a1c1b982e482db05049cf4133839a04cc0b68c77184e0ee4634416d83ba061c3d987ab0a8e3a1c42c8de3173e2e6c9cf8c3d196208645f784131a2e0ab47bb8d12821f007400382f306f2100c0a9895911422fe46ba8c9304222a32011ce8710b2378c10c401d81620bcc0038d81003a34346258c87051a3b243d887d7078a0504790401d8aca008c0a9886909aa05dc93192c719ce0074643814706da0dac51e8753149e27fc2878a468047312c643828d1d921eac6f187b310b23a1c5e78bd3179a2f4465f84dd08a608647b88ffd0aca35fc0b282ad0c2613546e181532312007401181c304f23a5c155816d16322c0a058c007016244fc087418ba4ca2f2a0c3c28d031505a61469096823b4a8c0fc40b1821e02c4179800702d206ac029819b0f86100c01e844509aa14fc232881d103e20843d68e870fb60474932821702ae3b740559073030e4a7c98442178806047422d81dd18ee31bc32d813d1619077684b86eb19b106ae0b487c3021e02c41798445000e0734099853f08ca20843ed818b18d231dc637816b2531062e22284651036378c40e87ad14a2425c0008cd9206a32b208ec11d273d05a63e180b10806043c00382f302d218f407388a11ae905b63098459181a0f4c1ec8e9711ae44a47a241698f8625f426a81530f86111479f853f02d2324c2b289b682d3119440d8de3103a1eb4201803d14a2425c000812900b2153465681ab1bf633c2094ccbd208a3392091c383273d04763758c84821f0de48c580068163001c091913f02460bcc0038d81016232fc0878c87051a00f46868053078a050404187b31cee3a1c40381291afe440482f865b05ba1c442bf82ad04620734889802906260e5c1b38eb3085e028c08e818b14ee08a2091c00723160bcc0038d81016232fc69b810f0556321c6868141078a407c3d988071d0e39dc1438bcd17a2471c16e8aaf14460ab410b81231ec6296c6bf816d02d2417c0ee8308824749dc0ab83511546339a087c05317a637142b28c8700f2048c07183431ad206846bf85fd021e) (ReplayFast.packedGroup 6 0x100c65e84031b8a098464282af080638e41e3828905ca44346724373812e039c0129017197e025c07381dd078e37141978d69055e39e43df8e8705ca0a246434369878e2804172828918f9077604b81dd01ce009480b8403197a039c04b802503ba100c12d8c85080638e46b58449080615448bc8ce484c3100c6b941dd81ce09847158097004a0da46439017065e35dc6b481dd231a339a1b4c0e7012e38e4012426181ce025c012801b202e0da41308c8686d3096c0734217852a085a19ec0350526432476290e682eb182488f40e7812e039c6e287550c2e0cf2073c0e71ab2039c0ba8369223e095c01e84031f02353a1b4c175012e039c5dd8c811a5e0a5401a86f519720d1e88f82670b5d039e0ba80e7068e0d4601e84031ae2466412b8f80868f039c0ba8097191e34fc01a855714ca1bc4222889e86870abc0d94339996a33242ab844714c90c9e20182eb1a69071e0d9846481cf05d404b87c301ce071c5a68b4f0806321486b8267192231a44ab933a838f039c1bc8609012e05d41bc803d0e2a100c3aa81a1067a155c5288033038e3392073c1750b6e05d43e1809706f20f74193840f198a2f9407343278e2a0f1c224855714a211940008033103a207c40d87ad1cd63a1c41a8de3238618a4173876f012a17640b28ced1dba3612184c54508c90b760a487131f220ce43d8841f265d05d66be8175012e37143aa872f262505d66be8175190d06b62b084d502a605ec93d81ad21ae115c50241ad82a605ec93d91d309aa158416e90530e0a286c2954175812e1c540d683090eaa05d46734309812e00ec0e3c1090eaa38e482893610ff23fdc0b980cf15f106b604b8755067905d60a389cb12b2054c397409782ea06b46e28097064e120c6c58cf308f226ba0bac1ad1b8a05d40ad856309060e3c4db41ad812e05d40e381ad03f3324c57484570c66405c6658d5d15ae362c90b854b04a6350a0d6c1f9012e071c30c8bed02ea16bc0d6911e83f305d40e380970c322fb40fc81ad0b6e07e40e3809702ea0c241a141ad80b2115c353856303590d0e02c84570d4e158c30c8bed1d520fec24a848f0686103c676822b0c66361213cc40f1b2d07e604b8403190a025c0e3817504f20f742018ce51eae08ac30692171ad634d47c68fd908ea07e213cc09702ea071c80b803b021209e4201801b1ae632f4201826984d20c2e157901f1c2e1eac1188de300e6011c6fd427987ba025a0e3c1c71ab2071c184809702ea32046ae82790b5e016422b86a70ac62eec670911f0fce3aa424a85b91d2e0d243888295212e1ecc99a8d5a84f316bc86b911e845711e42a5849a838f025c0ba81c70456303c2018d871ae2367402c8457099e46fc2b08bf1081e0fec1fe8d95092a123c185422b812e05d480b827902ea158c04b81c7202e100c1158c89190a2d3c5a98c69099e016422b91bf081e323486b83fd1922472c2dc82af15b2378426089e48457025c20181750ac6071c184901706a2133c115805908ae46fc1b48cad16f605a43d98e77081e33143f390d707fa12541a38cc886d3133c22b91bf00b21a9c2b183690fce435c1d583fd092a123c5f9830b8b7216cc185436986e60da40b487b30f56103c74388591bc6365c5f18be704310dce224828d101e05941b4803302d2051c50e90330f5e1304259800b0f8d0da62078cec84570a3480b8ce5178e32f45e58033143a07fc26084b3075635cc22e87410dce0bd4309822b1bc227b21a8c40319d235ac5ec8bd5198205a43d987ab081e3a1c42c8de31b0a086486b8d88868f16e4244430b9d2e0c2c37491a8838f0c2404b8175038e36742708beb0906158c1a341c78612025c0ba9017038e324c1468cf3199600cc53443478a962bfa193c4031e0e35d213ccc93080635d46658ad70756435c6cf41c782ea158c04b854b136d025e6a8809704b636040ba80971b8a35dc0ad85630072071c9d9805908ae1a9c13c8f810b823aa43a283d30bca1e6213cc3291b8a120c6be8d7b05164ea43548ad3156e2c042c183f2838f158c0a8929d09b605ec13c8ece812f025c6a841ad8fce0d1c7544097990e025c0ba81c702720c9c267901103590c9e0e382f302e9071e04b8175038e360421c87250ac248c2130c261203e34da0e3c175012e0c2480b8327038e32fa1a3c495091e0d0e2d98342838f006c6bf828901061eac3d78de31eb237ec000800b1aee05d400d90170652339c0618313062a34dc14f8e1d10f603640e343438b723a5c2798348865311e467343278512006c6738261212d0c2671c817484670f0411982de812f354404b8c8685e738e445e41ad828e38e467f40979b0235f40ba82f302ea06b404b42ff807604249eb4097851a0bfc0a383090bfa0abc22a8179012e00048b18ea10f660e3459243099c7233f217fc28d0ac6020c3d98e771d0e21646bf82af2202387c17f82e48387158c0bd91d302a60b7482981c30eee14b2179d017197d0b76267817b23a648c413cd05325fd09863d58de31afe07746b44217829a020c3d88e091d3e225c20f84b308a1047601e811c835b1cec0ba4179855e0a243dc87bf1cd63a1c880838d05c905d600e825b04c205e400e8619035a2fb40ba8c9316a6085a0bac179035a09840ba8483163626ba0bac10900762d4c2018175190909860bc85b7035b))) (q (q (ReplayFast.packedGroup 6 0x1eb440e846501e6070419c8cca838314d46e2939d01021ebc7ac87ab1bc61ecc7438dfb055e070400582e501ee0f1c6798d4303bb0c540a380ba836700940138dc500d2032c04b80e30d1a371408880c1055606cc65a8cc9006a407c2238a510f5e3d6403784b30982228c65641b38eaa01646e281a900de4e740408a1d0366133c22b91bf0d4e1f9c75484950bc2178c2dc83451d2e37841b283250daa12da0d9c7ab1bc61ecc42c8e77089203cc18392b31c3e41ec288837481e714fc6c840e3804a009c03480e7048e1a2a04bc403190a32f46b98d35178a2f2480f82af012e0a149df87b31ade3a1c34182e5078e35d2037c2ff00de178c07940cb804e00946e28d37179a2f446438cbf00d235fc04b828501961a0c6c080e324660abc1e3826100de339a071ccbf1afe0abc2978d68819710e412a80e6812f0304011901e811b01d49d5922e80df016401d810902ba21ac17f900f0bc639d49944069804e37140128069080601bc86b867d190a32f41938d7480df009c6e280690b6e01a489083d7004a039c00d80c1203e094c3d98e771d0e1f8c26b853f0e763632034c0271b8a006c0128111018234dc643803522c61ecc73b8e870fc601a46b490d709ae35ea034cc87006a006c06091630f56378c3d988071d0e39dc65f8de9055a234c33e8d8100363adc38a83c706ce18a41cc82e6804f009c01c8fe7004e025c02c8039004a06a407190d70c123e04037868d0496178c0838ea92652108c22b86e3211639d4793808d1d2e1a74355806901961cc4138852281c7009c04b80250d1600e428681dc812f009c01c8fe7012e009401381b302b608540ad80e3080634d46b580c1043e1c6418a81510409085612b8ea31dda4cc491441b3812e06cc100c4031ad506ce01380391fce009c2868097004e056c07180250182100c6b782011a69038e2018ce4804f025c01281a9004e06cc64484031ad6038c71082671a720ab47538d848367009c1318027202e025c7cd80a7080635b467284451389009e04b8025004e322466081b3042a103c6c28683242e0bac6c542159b122f545ec8097080635ac01280c100462a240b4823105fe33a20d9c097004e100c3378d6a804f025c2018025004e31a46428449042a32441578217043a1a0c64985511f0a207440f81b31dfe216464584571d5216a42f1865305fe107c637814b1ef9087604b80270b6d085e64882af0892100c6428c8f042e322c22b8ea90a9616a41988464842f11248b984c9060e206a10ac097004e07e620185ef1909009e04b8229004e33240fc825b088e100c65e8025007604248908683063e332c10e8cb483f3332401280c101a317f474f40278452025c15480d1042a485c012809704520aa406882150d06112410b80271a8607e47428252842f100c67291b91ae9085610a821704562e5c70e829f063621ec06c88291fe9085e10b8279277e08ac66e40d1855208a404b802500760424068868304d20c7c0138d9f0616350a013c4490aa23e14013834306d109a620182691ae50aa604b844904520094060868b051a0aa416e8033072a33c216ec28d14d10aa601d810905520bfc18f82310bc62a246a082530a723aa422b8d908553100c27b8e391ad908a604b840304521abc65e425b845632b2114c0250036030421f8097080608a486b84f70bda35b2114c09701a2103c10bc22b19d90856201822b19c9034604b80d1081e0e1c69e41c78a8a071a0f7d01908d2035a04bc09700723f9c04b80251aee08540ad8ce709060ca46bb8d7d05161c6410b8d3704ae07ba10bc14b0e320c5410b8c6323de107c6bf84eb0cfa20ac6c088070551085e424884b1eb2382400190ef09da03dc6bc8535215508566bd8d771afa025c0ad8ce70402143469b420185160c5411b8583075d07be7518441053a166c4ee8aba83bb01643854097804a025c3aa80e71aee321c0f790171f3635e467381dd242e149c69b41dd9f36339c6be828d03b907be6438025012e1d540738cbf03de006c6bf82af242e0dc20f7cc871aee085c6be41dd86520b72079c4571d51039e348801b0d1d025e0128d811aee025c341867d1afa35fc2fe8e9f190d008e3d980230f55025e6438d771af6025c07380e307c1039e80b8d791a6e0a1489e8f9b19cd025e6bd8c871aee2f4c0128cbf012e006c6bf8409277e35a469b81cd1c3a0c6c14f860d10f600f406c820f0b3a16543188201086e115c1148d78812f321c012843f0d1635f41468d771d3e107c22885370bda35e2012c1dd01ce025c01284570c66039c12d80f3190203cc04b80e7004a07bc6a9822b1c7233820f7cd5101e707740738097004a115c31980e704b6025c07981dd01ce009480b801b05e600f43aa8e1d0636073414f921701b20edc10581ef042a175c57c42f385e614141b988ab055e31ec64486b1069e207a1b9d017067214141b482eb85d634e21b4c4470aa222248bc874c85e7405c0138c91007a36241158cf102120c7c13c40f383ba039c04b802508ae18cc073825b01ce025c01280f3190e039c700809705e60f1c197c289164d03ce04b80e7004a405c65f8c87065e025c07380f300490cbe19780e683bb07742d781dd1aa109861448033028e3842079c2af05e60a241b487ef0fda1eb46f180f301090776073801b012e00940ee8373202e) (ReplayFast.packedGroup 6 0x310414b8251041a30f473f813b0f560e4c9248de318ae151c344933d189e0bf41e88046841b0a5412882970bfa30dc0199097143a3a843d985350e2239dc82f857f02a648c41068cb309fa108c36a8b1707f50bc66138c530bfa091c61b8033185a0a4c8648a1d1d421ebc3888f59058e14d40a984fd08ea0bae26088a2848f309c12382dd8d0a48cc14d860d05e20d3462b4247985a2cc46298247188209440218f330afe0a547988141042230f2123c5fd006a0a4c8648a1d1d421ecc3888e7720be15fc9938247058f156461e42478a6a2cc4979847f08fa1ad429f86f5189e091c62b42c58bfa15648358ac1103a208473587db0c410aa614a909684eb156450e42718f9a000a134c291027a2752133c2911581098e1488ddc842b1c94343821484b73ccc9118f1e84ab1a142b28a4d07b64c2a0f9cec901f207ca125c6890abe38b41a4424787b61a2439f8796848305ec97a40b18dc602c2114c7250429023e047810e843f0ab495641c1908226da0c3c1450382061a102cde3040908760c687711d9d085e38c82911db108160b5820503650856306936c840b106c88841f58e4219020e0c71310fd04d629c84450f56205c249412f888a14e49134125853210740928884815f04fc29982c0811f04bc13b81c1082202bc14c888302a23104811808f0112314c2138017007e1c6436d8291026a30dc425836702960c54784839c815f3e2461e8c2d0532154c5958b2f028a02bc62784c927e2162477f8c57030e13a46298711087a183482e40af8532100c62485531662111c26d84570d8a314c8358769103a0a4477f8e6b18821e7402081cd0afe46bc0578ea283af06d465840af8482062405786b91f9107060978f89082231540bc801b18a630b42248c3d21a631040dac2910ed106ce26493c4835b1834904417982a23ee2097c88f025e1044620828f02f2315422381ad241e30f2023c457055a0ad4896804707f612549a341ad806a05e462a916d18a6053468587ad103a1ac462b829b051e06b462785630a9625ea0d6c03522da314c0a68d0b0f5a20743588c570d0e0a6c22387b11c121eac40b8539099206d427387110c82499c2bf8591094630dc446922682f3053468587b11c1200d4147801b18a61c642bb8c4f02f230b444385a318ad06ae14d860a82f3100c1628c48825f04bc44784110086434c62a80d118a6103c9af8c50825f223c0bc8411186e438401987ad103a1ac462b85030d1245b40978c5282f3104445f412f84a219cc37e8b9c8253039c097411d87c63352088d1ef055e213c3fa865a81a71d5433e801c819b014c0c682750b49032622b93ee815b073418d803d06da1b4418892a31fe5025e11b8583251d01be74f841f08a101567fb89ee804f008c0b44025804e354402a802503520d1a034c03d254601b202ac0691fd2009c012805500d21a0c6ae8d5119721124640855708ca20743d69193242e34ba034c0271aa2356402a806921ae356c0378dc50c12056c6a98d2f19c24ebc38c854b0db6052c1d2406f804e356402a806921ae356c2fe8d511972009464082951d3e354c0378ce10066051c84b8a1d0f5e13042598f59017a228c052887b1a5d01be01d8109063e01ba034c02703550156013911f1aa1009e0138069012e100c0c58054812f009c5e9806900ab014c01e81cd112a00940d480c900e1009e0138dc500aa100c0348097015a182464240ad804a01a404b8055080602b406686091979033690b80c10c120a342018bc5179235cc15780230197020c0bc8e82815b01540138403012e435c65e8449004a19f46ba8069242e030414685570dea119400080331036378c0944055812e009c6e28069004a32fc02a8d7f17a22f34643921701820a340119163010600040bc8dfa80ab009c6e28c87012e435c6b48025003601a40e6859317a600f40d484d502a603340568d7900aa339c24684fa812f009c0128069007a025c012802700d2034c1ee8027004a01a401e80970196009401380d300d103b602c8ea926521bdc77b40d390f601640d48e8d01da034c3738e7481a7016422c86a70239025e0e681a901ce1a2c2b28096819b009433e81ac812f10e4306829f1c3a1c94164902b075a0b542ce85951e3e0d041968d2301a64022034c027004a06a40348053202e3a2444a809724ca3884133845b058e039c34585db1fa637842b2872509a60f640d94097812e009c6e2847a812f01a444a80531d12405c01380250352025c066840303160444710826708b6326c16380e70bb605f46f08e7b0aca1c942698e9703671d4c3ca836100e9044603480cd0806014c744901722de34d42508d6c819b025c0348027019a038e22d8784819b01a40298e891afe405c04b802501961a0c1bb90171af200943418d810e6e3e6c6738d37004e0c540a381d68197234c6b4409780d2014c7449017004e371401281a90d161a3406082671f3621449ce809714a2100c29f8d6c812f009c2b29017019a35e2034c0271b8a009403480cb012e038c0d98c7b18d2324408892330d06322c0fa8c92822301a40138dc50366324463482af01962d34012809701c61a3406081110eaa0e046e2830f08ca04441558a73097e322c2678457237e3aa42f091cb153106ce03480cb004e00946e28097036648cc8b780e30d0623a4037939d0102)) (q (ReplayFast.packedGroup 6 0x309c146806f1662094c0be8a1c841f15642088017019630b42248117184e04be38e8464822f024418c806e81973b9c048c411002e011c62a84470122313c06583091859032e22d805f082202446278c5500de045c62b83fb019630f42b2812f184e14fc2088c55088e005c0378b31008e2944532817d806631041088c36825f116c779817d06de126423390d48197024400b80470822313c62a84470bfa151c8b8881d103e39ac74388590196309c710828d14ca4404156820f22c9032e03784110122313c02f845b002e011c62a83fb22e2135440e8e6b103e3a1c21d81590516196c95982ad0e223f4475e409188223154223806f008e005c22b812f0a6a087c61682af054e08cc0488c27051a032a048c411008e005c21d815f14ea1c441638281050e02440208c40858f1044616804716560bc400b423388220b1c097421f825e10440c182c6825f115c2088c5500de2cac5978017008e04bc6168349055e207c40d8e8710b2378c10c8e1f20f6309c39a81651dd23bac9438c570ac2310461e8287245904be2088c55088e005c023906b103a207c7358e8710b204bc6138e21051a299488082ad20be083e35e832c825f011c00b806f03060a2c2088c55002e41ac41087db103a39ac02392b30e2230f421d8c5526761dec62b8c37024b0584847406f882231342a58411189a005c023812f185a04941078c27051a01ba107c017008e0a2c00b80470892119440e8411103e3a1c1198c5508b220d43ee8e6b05ae18641078c4109ae31442da80d3043d04962088c4d025e30b400b8047051611241198124841f005c0238041053a3c940e682ad05c608c4107857f25a1049622b841118aa184c00b804708ca207c41a8e87103a39ac2078c510b6a049410fc21f18ad08ce2088b2b002e0bcc023412f882231341198ee7002e104462a85fd189e111464d8e2102ca0ab48a5848b025e20cc42c92e71bf908ce2088c4d0306104400b8047187a08cc616834d8892467a119c047082230f400b8233189e11148cf423388220d3462a805f1d1a104422d840f18a216d4119434d808e104461e80170697111c8cf42a7808e0abc00b87ab0f5a378c183907b098e0a9a196c0470806005c14682e325b2173c1a5430994e60c1640f881b10b20b266f184d085874cec1c041c183820072132c28b04c909f653d830484cb467c0a2885e8467184c16782c31479083630c82d71ada034c5298d74834736248b98d90822f111c08b830882e3008c0854017880619ec208801718a5037e2bc8436802f068c208817101be38ac61680471882005c628823705ae099430682a11daa0b2461b8c41008e403427a4017808e006c62a82af08921834150834d18ae21d40ac8283078e005c399816522e9037e0b881a3082248cc00d804705ae30b4627860d041a310414f81cd0636387481583b305aa0cb406f85991bd9037e0e6829f0c1a10e4323872701bd0836023801b18aa309c0ed8c3d006a0a14106417184fa38ac0d1801b082209f41a38047185a2cbc5958c55189a3104627807b055e076c29c9173187a207440f881b0fba3a1c6f18151222237ec874817102de0034000800f009e0a0c1198c3720ae0ce43fd83150296446430182371072161c2c64347887a06b213ec1a308220d1c13e8047003630b46138c55189a313c157917305122dc213ec4570036011c16b827c868f068c208834686931194835844918610d1e0238c2d184e31341c38c408347104462981a30822314c22d8c27068e1e146264347808e006c62a854b071241aa1a1c53f189d0ce6953906a866312b480443298506341213ec29f0636387413e83b323960ff2193c0a525150c961e391ba83eb1a0c0fa43198c2648d2092c45d02490c462ac8a50843f1c541e3862505ca1db42fd821e861710ec30f42fd89aa055c055804320e63e5486e8eab238a0d12179c28b0e320bc64ab92b284fb183400f806304fa40a48f842139c3a043c2cc8e1b1bf9064e39b8f4a81d70a7c18d8e1d1fe6084c50583b31579039601f80ab02aa41a421390b320e629140c980e5210603aa153c165064509a6102921e84c71a1492f8725004108a601f81551c62022421384968347116c3528c9a824b1d0433e866a821f010c70e82130632193a047c43b02be39c49e68561099e117476086cf011e0bd204cc4390429011e023810e811f10ec2f3860f08b2057c9e685611ce20c14367848f0a49011e0238f890822023c62680470132100c62484590876049204cc4110132011c0478c4d04d2313c6288c550346314c153843b2181068e74e8c3d0a8e10ec2fe906b103a39ac0ac826320ce310204cc4110132100c8fa8c4881331724208808f189a011c21d8c5504d202646298685025608a462b4099985a3a7461e8c4f02d6151c224843b16562cbc83593d9103a206c410800d000201343ee8de30fb602640ac84ab20ce30dc620813d05220c540d1823f03c509a6208808f189a011c2018c4904d248cc629426984d2310416ec041054621d2134ce9d187a0a6485b8c37022603ec0ac8268808f1044023824788063122023c0471bd9090e9ec80011439011e2088277011e31348fa8046841b10e450e85350a8a090c62b40479bda011c16e8c52808f31540238045279e30f2023c2dd184e091c61b8033185a111c5988c5305e2) (q (ReplayFast.packedGroup 6 0x3d1a05ec4490126005c0128039273e151c0b58465080602f44108d4f04021f6c94c8f4119ca04e40b0c4d5092e21d2098c071020204b40048449002e00946aa8d1107de032c1e284031b0635b402c90d71b220abc0ef91750b5205941ff84d502b239d40984101825a0024080801700721a7c083c013037904060048217001204b4038801700721a7c0808107273e4f64028918b030d041e00b80390d3e37142018d6b0a7e09bc11984af07d5040600b80390d3e0922027c5b9056a08ba026cfa1048d00260968071002e2d3c6458445020e31dc2a38009190245c4201881f1036208464288590fb6016486b8c910bfa0b246348dfd0b5216e432982ad1d7a0d7c0b2886b253231ba004c10718ee151c00b801318d2029c03d816b21ae324483593d91036003c026804f001207842658101265a31ea080c0170026029c86b8c9118d241ac40d8de322220ac441087db169a2d441488ac10b0a160430887fb078604040d24107820e005c2018c8521ae324400b81610049041e2018c85002e00945a78b5301db01dc083825d02a6023407692210b724c62132cf9f002d07060a982412711061e00b8013273e32f45e28bc9030e35aa096c071025a16dc00b82d7004a066c201815b0c0a09940c581c10e121a2a132c15b044619b42078be317ce33140c38d848447005c0fcc2d704cd056e8c58016825b01c41ee85b7223e04b400b815b037615a400b86050026088c08d89b50d264ec41c28465103a3bfc8b4415b825a07e42078d851a7a005c0ad857d090633b44088479062a05445164223888a1124661417d8a9614fc6c1412d802e37140be8d07025a0c64345417da76a005a065c55304c902f62a9814510be1da2038c07102fa02f400b802503360a8c065845f0446048c201818b23a2100c00b8c8521ae0d2c6484123802e048c63b42238546032c00b8c8103630e0c2d740cb802e00942a58223019609c40d8834d06960e8a138c017273e32c402c845721ae11241fe8d1708ca16a413840cb802e2d3463480a70892435c145846501963242111c0170a96320401c84031a9e016486b8d5b20d6207477f8e6b0db6088c69742a3802e00946448d531d5a100c6b5805908ae435c1c183fd1b1233042d4906b04e348f41c541b18362467a038c01700e200f4201827110f207fa138c0bd02fa09c488f86f9081e0d346624271802e099e01284f0844708cc4588ce080e305f42db80170072100c0ff805908ae01c41fe82231be106d607d839082fb05f40da8217802e06ee7e082a3037506d60be821704ce005c01c869f080634d4138939f002e004c0d881b484e34f2c00b426f802e00e434f825d105639dc2018d3513f61b6c6b94267802e05f401c82170d3e02f4100421782fa02f437c8217002e004c2078cc51a2634f422481b4842f1be400b8013081e3314224854b232a005c7358267106e085a133ceff0a9608ce23c8df4842f33b410b8cdc8363110c771417d82fa100c05e8c850b6e06c400b8403190a435c6488c890a9641ac40e8e6b0db631ea0d8c1b121a632420fcc01700b24cb42ba812482fb02f400b817d03f232420bec0a702c3005c644840f191a097499682ff00ee31ec6378b1b01ee1b6c0a5831504e104961208f7a817b133c05e845d061602f40fc8016817b08cc1538267017a10ec00b84cf1a2e356c2018d7308ae09bc21b8cc90ab217ec2248465103a208473587db05161dec3128cf10e221c540b0908f1b3d02f6943843b002e05f422b83831d5216a4161828b017a077c1e2855920d620744108e6b0fb64acc99d92850e22332c0928cac83bf111c157838b10b621643fa87c1103e0b945b0907a817b0a2c223843b1a0a2e6c65882af0742255c1c5933b2566214c42d8d1907021c443e287f50f82423c23282e31bf604e40b084b30982077c00580bd19b10b0e21d8d2f1a0e0a442ac906b103a39ac99d92b31aba1c440ac908e82fb100c0be8403178a353c9cf801704de156465e906b12ae0b0a133c2a70466005c13380a71d6231dc6488c8120d620843ed877b10f602ac6374267814e099c648844708ae005c75485a90fce125402c86a703363ac463b8c8108ca207c41088590fb60e2c3bd8c6900de31ba133c26719210a9e00b93b5054e3242125c71104950a9e11982a7058e06c600b824f007a31dc8ce82971e3e15fc1628c6f036215d2163cc91054e08cc00b805908ae1a9c0cd8eb118f6099c83582910fce207475484951cd616e4959933b0e22092c64942679d6231ec9d68266854f005c9da80a684670b1c00b823321ae0a9a163c017004a08cc02c84570d4e0b5c11685611b8a405c267830f058e09746f98ea90b5216e498c83cf030a46fc7758735076e0eec17c828104fe17ec6488c9325264cea163c017054f37142db424780ee0906127803d233a0a5c9988f1e8467005c6e280a6843f050c1e28f5d2385065e3118449109e39dc3da881f21ca020c0cb8464815f11e418a80fb015d083e392856509f1070e0e191d302f609041db90530a59064626a88ba825b005c012812c82fb0a441458d30825b00743aa812c822f21946fd40cb8b960e02048c3e720363f52037d08d008f06441658ebc802f10441238411002e0d0c208809100de184c2f380170aae315c7528dec802f10441078c3d002e011c0658c2d022e) (ReplayFast.packedGroup 6 0x62c02982d7004a066c6b98245025e339437587ad103a45c46b682d300e6250c81c412f88c2100c14680331cfe08343d987b11d0e1f5c0974161801200ac007810100de058400b80530806062c09683dd02ea0b5c012819b030a1eb440e9171081e09e46768d8d22960d744a182d326010616004802b001e040403786eb025905d609683dd08b6061a0b0c0090056003c080806f026704b40b08559025b005c01e84030316014c16b802503364e7c22d822321ae0c7c3f38d171bfa03a40e686ad008e423466c82a90fee063426d87ad055a0c8a037c0090056100c00781010316005c16b8025033604b4099845b030a435c3f38175017a407c2ac87b114ca1f5c8b784950f9e01bc6784175830a04cc004800f005604046fe85b9025a05d42ac8196833312540374197801200ac1468447241e100c0c5801700a60b5c012819b14ca337469c886b252d061609980090056003c080812d030a065c004802b0806062c00b805305ae00940cd828d0ab2103c69e8ced1b2e407c532833d00761ecc22287111d0e3634169914b1bfa0d7424a8345021a01cc118836106b2385c17382ad07963af46cc851f0855065e0c28009001e00ac080813308b604b40c3c28d1cfe1eb440e91711cfe1ec43eb87b31d0e04ec00b80530ab208ac906840f11a2059456b82791b0a203c6c64185801200ac0078101025a111c01580090ab212020bac44700660c42099c0090056003c080812d080634d42ac81a114c904be2ac801700a6100c09d80fb0456391c468820102ca203c6ba412d802e014c16b80251a0a4e7c278901f08b6435c3d987ad07fa345c42c881d0b52111c2fe865120d629cc39a853514fa3442080c403002e32f408086092241040600b82d7004a32c42018cbd196a4b94096402b802e0404004802b002600946838559025e435c0b08d5a825f13fc00b402b802e0404015800f1972103c9968cc48203003c20181008057003c00b8767001200ac20190c90f5a2074080812d00261564835840f026504b600b91210ab2435c8358cc88203005c2028cbc8057002400780170ece00d4116802b020e040400b80250026435c6648b7d22da03b46604107802e341c0098cb08203003c00b802500264482015c00f002e4e7c0838024801f0024007802b020215640048449025d040600b82d7004a040430484f08203005c16b802508924e7c2ac801705ae0094097939e81e70abc83d819905c900ae00b800f05ae00940cd8009080600ac00080351a6a34149ec8d3b030e0f5a015c01705ae0094224916314a21ecc3d585591d0e21646f1939f09e22e7c5cd821921ae345a007c0f3002e00ac0ba800e81e7005c015800f265a005c015824f007a003c02c8297233a424412d402b802e00ac01280091a0e34bc14a81968057005c007822d001204b4080802b04ba38f4079818521921eb440e87b10fae005c86b825d0ab241ac6c8816b0ab2005c86b8141077a067c67880f700764f5a0c2cd3b0a8e090a079c18521921eb440e87b31cee00d437a801721ae03cc8358d911a2e12940768d8881e7005c86b825d0a6a14fc0be80f31b263444959868907b61ba417f807720aa073a0c2c01704ba34ec68282ff27360fc2015c101025a00240158185032f00d413a4185889234ec0a0816b0a8e2ec4232402b8012005c116800f025a0404278801700b200ac01a840f07e23632098c74319ed00ae00b8baf1a76129429f8d39143a054c26a802b2736462408490731fb904b60048101025a06140984187802e016422b86a701924e6a0c2c559080609d401a80bd02c339bc3754131825a0404004855907ae00d450e412d8202003c00b822d001204b400b805908ae0ff42dc87e7092a435c35381311a0a345c01a86f50bfa034468c8ea1143a092c7564131802e016422b83fd0b720974353931927564e8c0c2899c825b0404007801700b213c400b8efd00124e6c37a80810f5e1eb47ac881d081e34f46768d990b46365c83584b305d5040614a8008801f16bc00b800f045a04040048403002e093c8698297233a35cc2bf85fd026204b49cf41318afe100c41f8d750aae0a545604101801204049cf8017233a15fc86984031ae617f4096c295032d040600b919d052e00f41278f1f0da6096c30a8425056e1a8c6d5400f8806353c0078009080634d486487ad103a15ea007c01707ba08b4004800f273e100c2248d3521921eb440e88131aea168c9bf8d72801f100c00b8d35179600d414986f51aea4c6c9a04009825a003c004801704ae3a8c2cd8eed1f561edc91440cb86aa1b1a038c43b030d003e03881010012003c0b081b1002e00940988403037a100c0d28445002e00940eb8383019608020ebc1d7198104c609880168363003c0808009197206c400b41bd802e32d41c18d34834b005c66183831ad905860ad800882634e7c1c18cb0817b005c69a90d71a81003e0968071001204040988449002e0fbc05e90d7001e05842a38465034a356c2038d88834b206c2248305040a354a0b0c017004a341c5cd8d1705e6343a007c017017a435c2248093004a00e40d2854702d64f64232800f10421f6c0de8d5b1e824a6409c816119e106f6049801702d620843ed8547089201ec0128039060a2b24263815910ea125c1de8ce0834b112400b80251a0e0c2468b418789aa))))) (q (q (q (ReplayFast.packedGroup 6 0x47440e412da6fe040208ec7ad05124c7a080c01703f2029a079c01700023fa42db40a7814e447a05ac1cd0d6e3c7a053c0170026002489040578be61e3c2fa4009814e0024000829f016a005c004803d0126000430c8bed003638740e680d9075a082c16a833f0682015c35b8068816b029c05a40e9832a154c75640b5802e002401e80930002006c70e81cd01b20eb419840a7802e00240009217081e2fa42018d6f0012000430c8bed002e387415b80ad10f5011e34390a08013002405380f301d206543028047016a000400d8d891b22068c0b588210fb64612074c0e9014e100c000801b19220d1c6b940f381e603a6053804701d202d2079c0a70002006c1048c9081d3029c004800100360d6c6a040b58002006c6ad40a781e6029c0238009089202d401a80e91132354a05ac0f3016a0f5a079c0a7008e00240ca80f30202181408e82af0892119440f8e87238d04762248d5304d23552080c009002e00042ac8fe9008e029c0798101055e04b4646823711d20ce2080c403000232041a38d4e81e7011c0048403000231ec69a8d2f087a076c0d68d3a81d3094c80f82850f661eac7438de301e5029e00480e9014e156401a80470b8a2872074c0470012029c074811d02b632040ed8c8a81d3100c0008c851a9e1564157837b133e3392053c0470012100c0008d351a5e076c9198d3a808f0004004801b008e3504000801b002e43e40748c90808f029c02380b5001203a62ac8100816b00242018449000218645f68017175e34d42ac8465103a206c3d68e7f19ba02d469c8205019234ea023c0a7001211241eb803511321be4053800907ae00d4023840f1b3205041c940b58012112495e80b4814f000400b90f901d21a14053812d008e324c919812a825b00240ca8eb116a631ec0538449000218645f680171912119440e881b0f8a081464580c905661cac63740e9802e04b4000404f83a2013a007c3d1056e0bea004c00f273e00240008d0501d2341c1298eaf0a7e48cc68840e981d2343c01a854b03f903a60008035273e10e410a92331a3234442a281fc801f002400780e9002e00940008685089204bc01a8fa1090607ec4d784b3249104be00b802504ba100c69c8d3504560bfc66e40e98002005c012868504ba25bc0748fa10afa26440ec81f681d3000400b8025080618645f68baf01da34d2023c0990001003e000801b04f200240078047002e0094224817d01d2159c4db812f006a492409c81fb02124d9c132412f8002006c69d8d3d1a861cdc3658649137903a60be812f006a03a2097c017004a000434384490c322fb450e9249050242840fd82f71e163eda074c017004a100c69c8d3b1a6a418402c85b119b9011e1eb804701d2040601a81fc81d3103c4714047800210e400b82150049003e00480e9001e0f5c01a84490202152c0234101806a362c2ab81fc801f005c01280010d0e0f6c2b1930b001d03a6000923307b9003e0008017004a0a6c30c8bed02fd00260748101001e04bc0998569273e13c422480010036345c6888d07055e002468c868306520a8418b413382b604be0078c7681d3003c00b800121f231da007c0e9002e000401290f918f604bc34280771f42120c58d91a7001e31ba074c017025e000430c8bed01d2009402c80b101d9040600b810100b2115c35381610fce123c0ba8133000218645f6801b002e345c63b8d0f007210f415090250d8a07ac09c84c70b1234620bac457002e01641fe85b90d4e000430c8bed004a09743429319079e0adc1804161825e13c2099c11d020104be00b8001004a04b687c85b6823b48cc0004101a73e03a600b8025000243e405340c790ea09cc93e402b8e2e0472004c1c7002d0006004801700020d4469f4001801200ac00b8001191e100c6b882d7004a345480f87ad103a1564207906b018d00ae00b80091ab200ac2018d71081e4cb46ca402b801234fc0048001191e00d40158d150ab2005c03284d9089201ce0a0924880df115c1fe835707f500ae0048d59002e100c6b880591e7600240158d870a96005c03284d9001200046478d3f006a1124023c14d249100ae0048017080635c46ac8bf117da103c0768d948003002400b84031ae200041c18cc68003002400b802b05ae009468a855908921194004801700560b5c0128d150ab2100c6b880c1103a206c41087c51bc61f6c02380011b3611640378d8f02d6132410181b280df002400b802b05ae009468a8559230a1dec0b290b519dd0006004802b002e0b5c0128d1503b641ec6fd8d8f02ca000400590b51bce33ba023c009002e00ac16b80251a2a156402383350ef61c7c67740478012005c2018d710072011c43c8cc6808f002469f802b002e0b5c0128d15080635c422480472356207c743806f046e365486b8d9b055e471a037c0090056005c16b802522d63452023c4490012005c01582d7004a34542ac84031ae201645f88bed066a361c2078d9521ae366c15781db1b1e115c26783fd086e16a42fd865310aa03243eb877b19dd00ae00b8039001235642018d710d3e4662007c31515c9002600b802b05ae00940cd80090806003c080818b00de00f40968161026601cc22d90d7063e1f9c074812f19e2423437587ad103a45c40238d90825f156473f87b10fae1dea039c133002e095c096803d0806) (ReplayFast.packedGroup 6 0x7fc3d78f5900ee05720a7c07500e501de07b807681d3053c01280e9054e08e413c827481d303a4646414f80ea038c0ad815f03be1aec03984790292120c9cd81ff0b220a3c18a87b30f5e1f8c7ac814f0536176454f91d9157107fe0008d0a82bf09bc0ad415d80021d1a03ac10102be01d4134804902b6085c1428235066501d60ff807502be115416b82770546056c0ae81f710de1eac6f192bd1ee105760ae868504aa38e4095c12b03c10a8e7d080f284e3019402e426f84e2077a0ffc10103fe01d2134c02501e507fe02e81c39dfa0164076c8d503fd01d6076807502b6076407980fd0062085a0dbc0fd006103b603a826903b2057c080815b273603b421c868505363fec806828f062a25ca076c45501e607dc43787ab0f5e378c7ac8f7102ca03b40c8c0a51b8503b60a3831503ba12ec061407584d6076416b827704d201d4080868504ba192c9ac93ab01da064203ac15b05ae09dc134815f020206dc03a81f0836f097402c80b1009e4c641e782b7268209bc7ce407584ba051c18a81c30ac201d42be81b7057a28bc24681ea83870c540a3864b02a6070c26a9189093a15f451884a9145d09be060820703c109a6137826905460a9e69e8ced18a203f40188d56854709a4137815f0546105461993bf18690a8e0af826f04d208e413cc415025e0584157828505c61fbc3d68ab284eb10540e3427193b607da0eec03503b909be134826b804a0402134c15b02be09bc08084d502a61334147826b0d76054c147826884df057c0ef81d903ee051c7d2426b99da09a60a38a1284cf0f1414182de84cb094c07180bd04c900c60188049046a1e82132ce2502b20654089825b127e04f40ec425b81fe03ec0e340bd807202f4063d3ed03ed02f601c93b508aa10ec10b83ef055e0f143ad917503e205940b581eb018e02f212bc16b234640f48d24119a3b6169c78f40d98d720462054c36b20a101a602c803d10f60c6c70e829f01520ecc06c80b500d102b643d831b06d602b2129c15f00e50926225818682bf0404071815f054244ea0afcdc5229e076c004815f08763a7410b89a31e06056a000c001117908e60008238848f00044664245800249b2121c00124d108de0008c9e845f000464e422b80023492111c00118f1087e0008c18843300046dc42178002354210ac0011ac108360008db0841700046d74205800236d2101c001193108060008dbc83fb000462f41fb80022f320fcc00117a107de0008d7c83e300046b441eb800235e20f0c0011b01077e0008d7a83b7000465f41d98002339a0ebc001179d073e0008bd2838f000461c41bf800231c20dec00119fd06e60008cda8367000467141b1800235fa0d6c0011b6506960008d628347000468441a18002349a0cdc0011a3906660008d20832f00046d2418b800232520c3c0011b4106160008d5e830300046d4417f800231720bec00118cd05d60008c3e82c30004623415b800234da09ac0011a6504be0008c42825b00046a241238002337a08ec00118f9041e2b084cf02a646240bd81be8203000468640f38002312a074c001004a20ba071c001190d02f622b84cf086d029e02c921880e700046bb401789aa0bbc9184009800237146254001802e029c000801b00e6002407484031ae603cc6fe810719e200ec8a581010d5a004c01280e30ad23644029886b1b12356c0f885590c322fb490b80bd050a407c1ef813509763044135810513bd04060798001003601cc2018d73020e040467841078002006c039800901d2005c07980e31b12004c6ad855901f6087a080c1f1025d038e0798001003601cc20180e31ae503a6074801705ae00940398181000100262018073014e0024000801b002e32441d18d7281e701cc000801b00123322074c0730012000400d80171992004c6ad407380e6005c0538101002603cc2238001020e03a408e8a65242e34e42e2920e823b03cc0838101002e01cc0098d53014e111c0048001242e048c3b341078202005c0398013004a03cc22380a70012000468781070a9629942df4101823a04b42a380730806029c0008017242e0404071801700e6004c079844714ca353a080c40300e6040469a412d823a01cc000812d0d36005c039801301e6111c6aa855914c904b603980a70002005c34d92171a75047600b8073002600940798447014e0024000861917da041c201939f12e2116c306869b242e176c6888d05223629942b8851c80e703cc08e80730002005c0539217088e00246608cb50247050c2a98696823b01cc0008017014e485c07980091962330465a80250d0a097414d814d0a960c0c1478a2303722b12039c11d0246151c0798001002e029c90b8447001232d401a80728247047428280010872029c00480171962009434282150256332a08ec403001200046619233197903ce00b80011fd2047407980a7002e004c012812301d2111c0008b53190232248d58403103e206c4108c851d0e205c3ed921718f604b40978c8b092604ce15691c6825f029c00b845b0fce000430c8bed033104b63bd8c6e823b005c0008fe901e6100c642810188b60402079c4470012000400b8c6901e643e40128cb10ab2056c66091ab10421f6c3bd899f1959029e000801b014e09e2080c785000103ce0048001002e32e487c8c68814f029c0798101025a)) (q (ReplayFast.packedGroup 6 0x13c24f862f0189013e0c0821f015900868ce857f011a006430c85fd0aea076409d829510e1003e079800f05ae09dc0378019011a005c22a825d02b600d40578021007601cc0a1854f215e1ec43eb80bb00b202c402793d710d603dc082819f034e0d140b583bf056e02fc0648218817f0a6c34282fa817700d485787ab1bc61ec43eb87b3100e01f405581f100a208f414781eb031e136c06184db05ae09dc0e781f703e20784306829b0d0a37a484080e902060ab40b281ab1fe22b2c06d836d03aa124435a40af8032056c01a916d00de01ca007c00f03bd02a62a7823280df003c00c808d03be056c01a806f03ee10e4306829b01321a14321864503c215fc3888141051e0f2404287b30f5e1f8c4038f59073606d41b3905103b101be07981df04ba073c16b8277011a006400b8455012a07c402c804f00de076401d886b27ae0414054834480df006404680fb21921ebc7ac87ab1bc6073c16b8277040e07740f0800b00de40d40f54095a1921eac6f181670f621f5c3d78f590f661f8c149803503f207ec8408de902ca3b7412281d9062a03ec05d8003002212cc0f1823f2509015e259855f128d003e057801900ae086c046801701e601cc0108059003202340ad8035215e16940ea85c90c960f9c0e480ab0f6238243eb87b3100e050c0e7829b0c1a040c9d3828f012a1a1c05f857f05da079c082810d0462003c1a240bf839e210c32084010e221c8438d91ff0d6a123c0f54095811a078404a84db018500860ad8073028601f424181d901f611e401040af80ae086c9198099012b005c2b6808d03d602fc0f04057803207dc4ed815a8033038c00c801708aa023407f80af012a153c04980e5028a42d40b28056815f006404680ff00ca005c089809509c2120c5d081d8812b038c049807305ba0992046c017020101d620a8198809b044c02181cd009a093406c4057a07e3dc2026c043052e073478f854d235e4c32010c163062a275c8d38a2c80330064079883d01c5006600c80f30376038a00cc01901e6005c07181d90202056c87c854f015e07da00cc09304ca01ca00bc1950126008403e8019002e01d422a8e01009a00b47a687b90f5a0492010c075008e015c01080e300ea2e2c097821680af008413440479c56038a010c07511b6038a00bc017032a024c129807d003201cc0e780f3081607c40108217008e08440ec4047832a024c03e801900ea00b420a81df0b3202540f58e011ffa1eec3d287bf10b201240eb81cf01fa019c1188153149a07844b485a900ae2402010c195012601f404a80750032075c131805c802f0654049825300fa006403a80950c9601cc0eb802511720a9412780470042005c02c8f7b0482009200bc1cf0126118c046801680f710546c640758126065403d807d04a6025408381eb03ee085c2648075108a47ba083c10700f701ec16b8025014f07dc07181f903f605c4079407b842e01ec07981950126038c016804903ee07ec0fc809503d6006422a82951d92138c3d987ab0f5e0ab473b8de30f4a4ccc78782971e6e07840b2816f086a0f6c7d181d920c203f40a3807300ce054c1e68a1680f7065404981f70bfa038c04a81eb003201ec0a480730a6e132414a8513227a208c0ec91f3014e07c20a4c1950126006407188b903ee076410381c103c104be0ec81b702b5013602680f2812b0254923812e826b47bc38c8b0e825f04bc0498195012a01f4129804d01e607dc7d387b91cd647ba097c217012a041e44181f702b63ea41488093032a01f412984e103b2120c23c814b02a20a6450c409581c6013404a80f31f4e00b43dc87ad020e01cc092c14d00fd041e0bd8edd020d025613b819501260064026805d042e025471c926a812b065404980e3009a00640fb809500e603440fb40958ac203cc0248251039e115414a8ec909c61ecc3d582ad1cee378c58e933b012a38e479b81e102ca10a4330868900de42fc1fb86fb0bed01360ca8093009a4f2c01240db8132036a00bc439002d025e1438096817f1d5405f4123805e428a05ac0430169042600d80d280ef0f1c03b40638872083a027c063009d001e16b80068207074480d40e98b2e07d206dcb4504f5030e0a280da817f192c05f407782961c3a03ac455060d013600c8075009a009203ac019004a01dc03a80ec80ef22e4012407580b2049200cc10102b6038c00c8025042e407c3d58de31f4e03ca00cc15b01c601d416b8277029e01dc06180e903be042401a8455029a4eec3d58de301e601247a69033039e0ab40b28ff1035600640e8836b02064682074c1df021203cc0fb85fd03f207ec024803508aa053414793bb0f661eac3d787b11cee201c6f187a51c123d348198719266e03a43139145079a38e40b781ea821300ec34f40c380ee27cc7d08b1c80ef086c20a80f30076042402c84b880eb040403a80e300ee009406181230366071c9e98fa6818700949cd815f029211e487087ab0f5e378c7ac812f02ba0c5407e80c30b160582097c1351f4e04ba0afc12d042a06dc0bf407780ee0762074c04900ce12ec26084ec80ef038c9cd80e900ea056c0a7807702be1a1423c81490b220a3c18a857f0536120c54f8a210c81057e23c814903fe0a3c18a87b30f5e44f44038f5902ba030c07e80a518a607f426d871902f649741ce407788f2) (ReplayFast.packedGroup 6 0xaec3098293066e0aa40a3831503921ecc13f87e3100e0d9c002839d04621c547c981e0800f0404026801b000d006626a8157015641cc4a58f1b14ee442c1554007801e06c402a802305ae024c003802700320f1402b803f02aa08a4718808909b610a4827806f009e447202bc023078a01cc071805701e5015602e80078032024c003805502aa421426d845d00d901be33e826d174d01b60aa803b011610a425a9073209e3cfc1368a790b4a27c48244055800e009c3ef40078032001c0498228800f009c2b4802305ae001c027805521ae02541e590f080ab0b5c0944007804e10fc01182d700321d54084800703d603b40d485690126150c0b5895f148a01642d284590d4e02ac01d82d70c3e3c340e8812104be07bc4b581af0efe0202013c055163a00640ab8093210a4144036845d00460b5c02a8e25004e07841e5855b0c2617b41f187c312ee268413682ab09de27c417e4027899e11742af8ec1004e3a9402e406d8032024c02a8edd138603bc0788e8d16390156036806f0046024c00c803b02ae02ac76e90850312023429a855b00e2035c06a82f51cc20152038cedd02ae133c83980ab00e20252046d0511dba02ac0ab803b05ae023406b80d505ea3fdc06781730122025658881808123031411089b8811b3b740c48157099e41cc05582d7021a01c41f2808d039e239a046c2d701ce07841e589a480e30434267845d0076157c17a85251d8213f406e92411d021c8c35b81cb064101b6037802300320b5c22e80590d4e00ec038806d099e055c0558edd20e603543608189157902064c382db134101c6086810508ba016435390d7099e00ec0ab80ab1dba41cc2d292d7068a08942de837d03a60b64247827c80df0064049803b1dba43ec4e140518a8607aa00cc1d903ee006407d802300e6153c09f847900dd006600c843b0efa014400cc1f7003201c401140518632008c16b821b03be04242b6805080e303ec071813b02d21ec43eb915303c2203c0b283c5033900660f5801901c501be1e2882480a3056403890bd0d9a39cc23584868047085c011804c804f1174013402380a2008c21d8159110901a62a1855b0401014610b807303ee0144049802300d207ac0b582290ad2153c0ec848301f611e44f583a914bd01a62a7800f036227f486981df02b6046c2c182910532168c2b78ac28047008c0714051809a008402e404d801e06c2013c6d709aa1fcc333402383ee003c026802703b239fc3d78f590f661f8c0ad829300460144039806903be160c0da4069801e06c403285c921ae07c4227809480a339fc3d88e090151009e0fb800f009a009c011815b0236077c14990c90b061eac6f1805100e600ec0ab8edd09aa059484081f100b2153479f8141143d01460ef85830a9e050c359402783ee003c013804d836200c68698216804f008c007807d0362056c86b90c903e21eac0288de3210240d40b281eb1dba1f7a011c05d042e003c0d8802181e6102c8fa81f0802f11e44bc400f802e040401080f3004e00c401c800f018e01ca007c02303b2003c10b854f0ef61f4c3e887c51bc6045a018c02703ee008c0ec80fb001e085c157802101e6005c325809301c604ec0188073009a077c20481f104ae01ba026c13b0066085c02681f11cf21ee43d692170b8a0212026c60902b60a14919808503d611cc3d5403189c211e4241898500622512013c04d00e6003c10b802303b207ec0fc802701c60084079913f017900c69bb82d506760cac08a40238046267c01180310042003c325809301e6075c0e780e30102485c0ef840900d207c2040c03b02b60a1401a82af078a050404287b30f563a1c6f182df1cf208c47c081f08047024c011807d03ee0134039843b251a0992026c1110061008e01881f703f607e4071828d00464c7a018c00f042d008600b810101fe01940078021042e038c1578fa700621efc0ad8e871c56196c8a74021802e040407f802100ca003c049807d0c96085c89b805d014e00c40ad804d03b204ec821806fa46607aa026c59900860382010c00f002e115401081a3055e0a242714021801e085c0398de51f4d006609d8e7f02d61ec43eb91a4801f0084079841503be003c0378ff903ee005c00c8021001e023407f9137039e0b5c13b8297009a0a544a0406f8032023422a806e80af03fc2a793e6801f00640078091011a03fc010801700ae056c0fb8141051e0a6c4a0894b02ae044a02bc019001e024404680ff005a008400b8455052a02043d987ab0f5e39dc6f18f5924023dc40b28edd02260a540ad81eb03b24cec451805703c10246046800f0042006422a805d00df03fc016804900e6153c85893e70f561ebc1df8de30f4a3d3403382ad04620c041e4868903c1013e2ad854f04090086032800f0042013c90b81f6809f0064046804f0a9e050c8ce857f0d65008601081df05ae08b40fb81cf081202b40f8404f809e485c99681f704924cb40f885fd007a093c14b8f1f0626023400c814100de07848ce803d049e0a5c78f86d30afe07340e782d7045a00f414a808302da1ecc0b2816b1cee3b740f586d10c4e2aa4125406f852a0ba4999404f80e600f412782971e3e073400b804f13e6016481d80b50195013e8ce8297007a04641278f1f05ae08b400b864b004207dc3068099063602441db80b90812))) (q (q (ReplayFast.packedGroup 6 0xb9200cc00501e642743d787a5005a023c00c81d901f2011c71081f10096019c02882db007101460478e2103e21ec43eb87ab00f206740d381651ec602840d8845f200614240f54047855a00e600280f3213a1ecc743865a803301f430c800501e642743d98e77032a0b5c01c83c500ae00640394039811e00140798ee7226d00160028039011e038c0098025007705040804005811e00147f28165059e00e400d80e30026085c0fb828d004a040404187b10fae1ecc40383c5094e3adc29a8367001e0e6c0398711023e13f2002c005008e00e4071803b0272024c04b8289012a00cc04287b31d0e023c029805103ee196c15687f703d60a240374051807604e4049809705120254047869b00a211c204bc08f002609aa04ac03b02ae0762037c54308e100ee01c80e301260a2401d808f002600941228101036207641e28033010a1ecc73b8e87012e056c01e80a700de025418980a98512098417382ad046238747aa91f703ed029e0478013004a04041e280571c3a0ab41974097800a00ec0ec8315008e0256049808f0026009408083c5051200ec12281d9006602143d98807073e1c443d887d709fa14d43bd403b800a023c029803b0bd64a942d280ab21ba011c26a9073039e411a049c08f0026085a01cc03920ee01c4048d013011d00660ab801912a1023e00281da80df01bc0d6408d89c20202045c10103ee085c7c4808b01c610fc02290b103621ec43c38e09098e28e40f085a30a0207aa045cf89029a0514111404d8b320132044c01f1f050206002801b008d0186146806080ff00146614071800a011a037c0050c96011a036c23504cd01860418ddf2201016e345801c80ab2a94261404985823a648f7404783b6005e00b803f80263d2458e4017802e01ca011c28922cd005e00b8217007e008c023854f03ee015c0ec8e990465011e1158d15008e06e4422884b08f2052c40c8e09026a0fac11984191a2214d40c68a7d09621cd40ba8e45055a3af40f64023807e008c0808049036207dc14585fd1d3647e40f5404f809e05140fb81b105160152027c1f701e60a2c0ad81b1046a013a024c145045e08dc3e191ef0bfa212c74d8f090406003c1b38eb8807f085c0118101007e01247f483c5028a058c0df847901f6120c4eb80b7146d012601f8101028a096c0248113078a153c030825b078a05142a781a70faa1e94715805b01e5018615090e308b6499436284db0ad227644f489df038a049c1f1872113ce0dfc4fa403f804600fc7f380e280b7056c0f882350096079202cce2b02b5008e1218023042e0a2404187b31cee015e0fb91ef0361011e11591ef1a29008e03e802302c6011c0d181b3006639fc83087af034a3d6410e404784860a2404187b10fae008c080854f0ef60762011c217008e015c12181010a9e0a2404187ab102e1ecc74380790362073c0f8830d089a056c06681eb004613248f985150c9a471a023c243008e03ca02bc2430512020c3d887d7008e015c93282430512020c3d887d70f663a1c186810102b6153c253816502663af202bc1750a9e326c0b284a6808f00b403f87b10fae011c0d1854f081603fc2b98184808f00b403f87b10fae1e8c080403f807e038a021c40b055a38840f84017802e01cc02d81b1042e009402180d118a5010e1448ec90f6639dc8f781f6802f015c02380730086120c10b829f0512005c0ec404380b2010c5c2926500be084a02bc05700b70054071405780ae01660128b1c80af056c147821700e609a411a814d1c420ab48c84055a3de1c641e2804f109608c478488cf1dd9013e8f783c525010136021810f00b603aa024c163078a2544603893e8063006c0fb402b878a1c6404b402785160b82010cd591a2a0f14106802b1b39003e1e287190735002639783e3009e26a2003ce0b1419001600781b1003607dc00480071c72009c0108049001200140038031225e056c0ec808f046a03f418a807303ca052c23c8772806305e410b40278012001c71c8021006200240028007225e023c03984830516076423c829d12f10086003802105ae09a2010c007000a05e40104009804e001402681090012159c742872f1376013e38a87190409002600280090c2648d489b404d82f2001a013c271001300140038009163a05447dc8024804707ac24681f08013001c002800901e611640a88025253a4ecc01c8059084e10a43538a8323120afc011856724420d142de837d063a19d43fc83d480471a047c981310ce100260028009000d00860128160800b0014032804901c600b401081f7039e075c10b828d22c61ebc3d2802302b6105411a81df00ce2c74262835d107637ac03082cd068a0aac4b1836112fd008e00280e303ee008410b8613005a458c3d787a500ca0124003805d163a20ec7d980610046009c21f8f1108da2a5a013c1cf0421008e0e781d700ca017458e883b0b6a164c7d98613005a076407e80670462008c2cd8b17028e009c0a9843f11e1009e49f895306c6089a010c00500ca105401081de800b001c0028268804717cc2fa879f0cfa3fda002c0e3000e0b5c0798277000a073c15d802303be097433f8f9d1da63ce2011c007000a17240e14005800e00140ef867f03ee0764869815b05260aec9a08f9d03c20efc38a82a9028e0962002c00703ee0764869815b0b06) (ReplayFast.packedGroup 6 0x4f0c009802503ee017402c804301c600b4005810b08ea07c43d78f59004e45840338147024500a600a80590086004c0ad80e3005a08d400581f11c2e00bc01882ad008e4584013402580b2009421c8415081600a40cb402580b201ac00c806500c600e434180250ada251c0348d110a820682035c059226e004c0068027005a4584026406380c60064006802d00b21bec013913680c7006400d806d0e4a0094001856500d61aac34c84d3090e018a036c025025501960328112807700ec079400980ae0022033c1910005017e00d805e80030064000405980b2000a030c01919d9017600c81d8809f00640df404b803206f2010c09101e5006600c80030042013c02580708043001404b805c803300640f840098012008200cc00b0005001e02181eb01c607dc00c807303c2042c23a80068017002c82d405b8112023a01fc03f00b5017e01f80d2804300fc0104009807e002202cc03f04d1007601f801c80af00fc12340539d12023a00ac015011d0146710808e809f383c047404d9936023a025c869011d012604f808e808f028c047404588c2023a021c03f042d010601f868c807b0b3c047403b80a6023a01bc0a1011d00d604e808e806705dc047403188b6023a017c05f011d00ae459808e8053023c22d914b1bfa388464d836f01bd009e8a5808e804b1a6c0474023811e004c0b18856802f3bd40474013811e060c80b8b1c802305f4002800b0341003e270800f08c2005a007c00f0a6e01fa005c00b0049003e270845d00e1003610480808017004c0474005832a000e00680710006056c00280e3053a0014071800302b6010443a4005800a040403e800d0362000c0ad8289004500160808011027602cc00780f300fa001423a909d0f5e3d647b580a5004e002c0394027801e03cc0808011027642743d780f9000a11d47ac8f6b014a1ec43eb807d001a06c4001815b011e1354013802919362c72011c023011d00a60478165023e067447e83c503ee011410b4027811e0c6c09b81f702ca01140ce83c5042d00460ec800302b6040403e800d0362023c0088023842e01147e681f68023040400780f30006056c14480230f663a1c0088619009a012a008c0230f663a1c14483c5028207dc17282ad01fe0142007c00302b6023c029800f116a0762007c101011e004c10b800302b6003c30c8047078a0982007c101011e004c10b800302b600340d8800508ea07dc0b487b30f5e39dc7438f59006604ec0478013042e00f402983c5039a02a41938028801b024407980310006056c0478ccf21a60b3c071803b1dce07840f8800d081a077a006cab50211000e006800300e6023c10b801301e60234021400d811e000c10b801301e6001423a8101039e075c00680e3051e05048b387b10fae003c0ec847d08fe102c0f8934b1ea20ae40b28f6f1eda07840f58eb5013206c402281f6801f0a3c0f9400d811e009c001c00303b200340078e2500e5003e006800303b2023c8fc899f020207ac29e84e1078a0b5c002847503ee00ac004804903be04240d8400d80060764141800508ea040404780e3006a050404287b30f62201c704800d00e63f2c0f58eb906ce003c04081f6801b0a0c0718141006a02143d887d7011e3b747b3816519f607aa001c101000a11d407d80028017038c00284750202023c27083df02c63cb40f54003801603cc18a813d00061f2c7ac8e870faa023c1e2819d02ca04cc04d400b862a04f401b8283046a03e4005800303c61f2400687a700cd00160808005003203cc071805703b200bc07c806d042e0164027815b046a0c5400581e3001a00440338f61082d002e07c87e10fc61f243d4841700160792027c01901c6001410b8041011e0a746678e2b10ea013c0394059842e0a2c141805903ed015e02b810100da0064071815500c243a40fb40618032038c16880f723f601cc10b83ed03d5015e02b801901c601b4030808f08be136c10b828b0d8a07da036c08f00323e24071406183b2040400280f301f20184089894080c3023c00c80e310ae136c22f8087086e09cc63540578032038c8fc808e805b006407140279f12085a00cc08f007e085c02b81eb004e040400c813910ad009e01f8217000a03cc01680270f660182013c03f042e009c0368e871181009e01381e080c30a240378084804f015c0f58563004e01bc03880270362015c0f5803f042e023c34d815303ee13f43888060804f01b402b81eb007e085c00280f3011e009c0f0874110ce00c4146867d1c2a077a013c03f042e0014079803102161ecc743806d004d00ee10b810b0f66201c30c807d1d6e0d9c01d835280db001404782ad1c422c7202bc00501e6023c20581f108b6017c1fd800501e6015c047807d081607c403685051cea00fc10b808f00764b1c00c810080db017c038843f10021e1a01dc06f0075015e00d8071007e085c02b810105120014079802d00de02143d98e8702a601b2037c08f029a051c039886903b101360e781d7011e08d411d815b009a077a036c03f042e0a2402b8101000a03cc89888fd03c20c940ad4057807e085c0a08018807f00fc0474043811e022c039403981fe040200cc289000a03cc047909d0f663a1c00c80390096056c021806c809707a4023ce0103ed00e600c81f7000a03cc84e87b31d0e08d40ad83c51c02)) (q (ReplayFast.packedGroup 4 0x82c038801b041a00840128c8900160054002819a800f00140068007001600640408001002600fc00a803d008a0144024818b081600ea00bc0010026005a00cc00b0002004c038801780be0782003c00b000200340098007002e01c402f804b20c2364a00bc0010016004c0078204800f002c0068007008a005c1058033009a061c206803b0069005e0038021001a004c03d80170512010a00bd13d082a0182007c05f00e1003602c8057001a1414003805f00e900360058d11002e01c2004c01300050006005800100e200ac00f8052800f002c038400180860034000829d000601740ad801301ea07aa000c001000e256414080590002038c84e87b3100e002400680430eaa010447080268003002c00040098016000400680070e2e257431b8958800f002c0078059001232241408139213a1ecc74380070016010c14f83250259003e003801b00320024011813900860a7c1e3800f055a0cbc38b8043078e013c1018237023a14ec39b80770eda202443e400f8016002400c800702c600cc00d8023027201641408043006e10b4007805506ce463c40388030f6621dc84e8203032608da013c05b00a5001e00580190012008c3aa800700b1002600a8008801b002c0394009801600343aa80088047002c0114025851a3052005c0030052) (q (ReplayFast.packedGroup 1 0x5401280e2800b0004005800d001601c40038001003a001400b867d0342012c6ce8d9301f23332006c00f00210016000800b040a003c003800b0086) (ReplayFast.packedGroup 0 0x240058081000200740028059000e010c00181df0182)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31978 : (runProg 6 (evenMask 217) (s31978,get4 s31978 0) p31978).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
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
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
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
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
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
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2133 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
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
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [24] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 51] [58] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 53] [24] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 53] [58] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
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
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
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
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h8 h30 h34 h36 h38 h44 h56 h72 h77 h85 h94 h98 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u13 := (R u77 Z618 77)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u77 (R u65 Z238 65) 77) 101)
  have good : Claims4 f s31978 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3593,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z924,Z5071,Z924,Z924⟩,⟨Z1817,Z6588,Z1817,Z1817⟩,(R u37 Z2708 37)⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R (R Z3980 u8 8) u72 72),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1095,Z5401,Z1095,Z1095⟩,⟨(R (R Z2164 u98 98) u108 108),(R (R Z6972 u34 34) u98 98),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,Z2894⟩,⟨⟨(R u44 Z584 44),Z4552,(R u44 Z584 44),(R u44 Z584 44)⟩,⟨(R Z1252 u72 72),(R Z5803 u56 56),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2380,Z7279,Z2380,Z2380⟩,(R u121 Z3136 121)⟩,⟨⟨Z758,(R (R Z4811 u8 8) u72 72),Z758,Z758⟩,⟨(R u30 Z1510 30),(R Z6138 u104 104),(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨Z2548,(R (R (R Z7747 u34 34) u98 98) u104 104),Z2548,Z2548⟩,Z3301⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3696,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u91 Z970 91),Z5097,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R (R u37 Z1888 37) u38 38),Z6680,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,(R (R Z2774 u38 38) u56 56)⟩,⟨⟨(R (R Z350 u69 69) u72 72),(R (R Z4040 u8 8) u72 72),(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,⟨(R u85 Z1131 85),Z5436,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u44 Z2224 44),(R Z7015 u104 104),(R u44 Z2224 44),(R u44 Z2224 44)⟩,(R u121 Z2935 121)⟩,⟨⟨(R u77 Z648 77),Z4672,(R u77 Z648 77),(R u77 Z648 77)⟩,⟨(R Z1355 u94 94),Z5958,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2418,(R Z7464 u104 104),Z2418,Z2418⟩,Z3195⟩,⟨⟨Z800,(R (R Z4852 u8 8) u72 72),Z800,Z800⟩,⟨(R u27 Z1558 27),(R (R Z6312 u34 34) u98 98),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R Z2590 u98 98),(R Z7770 u104 104),(R Z2590 u98 98),(R Z2590 u98 98)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3786,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1016,Z5165,Z1016,Z1016⟩,⟨Z1958,(R (R Z6796 u34 34) u98 98),Z1958,Z1958⟩,Z2801⟩,⟨⟨Z483,Z4292,Z483,Z483⟩,⟨Z1182,Z5487,Z1182,Z1182⟩,⟨(R u44 (R u36 Z2241 36) 44),(R (R Z7131 u34 34) u98 98),(R u44 (R u36 Z2241 36) 44),(R u44 (R u36 Z2241 36) 44)⟩,(R u57 Z2955 57)⟩,⟨⟨(R u30 Z685 30),(R (R Z4736 u8 8) u72 72),(R u30 Z685 30),(R u30 Z685 30)⟩,⟨(R u91 Z1391 91),Z6030,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u44 Z2441 44),(R (R Z7529 u34 34) u98 98),(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3245⟩,⟨⟨Z826,(R (R (R Z4890 u8 8) u56 56) u72 72),Z826,Z826⟩,⟨(R u30 Z1617 30),(R Z6462 u104 104),(R u30 Z1617 30),(R u30 Z1617 30)⟩,⟨Z2642,(R Z7815 u104 104),Z2642,Z2642⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3854,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1036,(R Z5299 u56 56),Z1036,Z1036⟩,⟨(R u101 Z2000 101),(R Z6859 u104 104),(R u101 Z2000 101),(R u101 Z2000 101)⟩,Z2840⟩,⟨⟨Z512,(R Z4456 u56 56),Z512,Z512⟩,⟨(R Z1223 u56 56),(R Z5604 u56 56),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z2329,(R (R Z7228 u34 34) u98 98),Z2329,Z2329⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z715,(R (R Z4782 u8 8) u72 72),Z715,Z715⟩,⟨(R u91 Z1429 91),Z6082,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2465,(R Z7661 u104 104),Z2465,Z2465⟩,Z3274⟩,⟨⟨Z901,(R Z4962 u56 56),Z901,Z901⟩,⟨(R Z1655 u94 94),(R (R Z6552 u34 34) u98 98),(R Z1655 u94 94),(R Z1655 u94 94)⟩,Z2678,Z3493⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3604,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z929,Z5076,Z929,Z929⟩,⟨(R u44 (R u36 Z1826 36) 44),(R Z6612 u104 104),(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,(R u101 Z2732 101)⟩,⟨⟨(R (R Z294 u69 69) u72 72),(R (R Z3996 u8 8) u72 72),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u30 Z1109 30),(R Z5408 u56 56),(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨(R (R Z2169 u98 98) u108 108),(R (R Z6995 u34 34) u98 98),(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,Z2903⟩,⟨⟨Z602,Z4616,Z602,Z602⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5848 u56 56),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2386,(R Z7426 u104 104),Z2386,Z2386⟩,(R u121 Z3143 121)⟩,⟨⟨(R u77 Z763 77),(R (R (R Z4822 u8 8) u56 56) u72 72),(R u77 Z763 77),(R u77 Z763 77)⟩,⟨(R u30 Z1514 30),Z6154,(R u30 Z1514 30),(R u30 Z1514 30)⟩,⟨Z2563,(R (R Z7757 u34 34) u98 98),Z2563,Z2563⟩,Z3305⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3746,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u91 Z979 91),Z5101,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1892 101),(R Z6723 u104 104),(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R (R Z2779 u38 38) u56 56)⟩,⟨⟨(R u65 Z434 65),Z4080,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1140,Z5451,Z1140,Z1140⟩,⟨(R u44 (R u36 Z2228 36) 44),Z7029,(R u44 (R u36 Z2228 36) 44),(R u44 (R u36 Z2228 36) 44)⟩,(R u121 Z2939 121)⟩,⟨⟨(R u77 Z656 77),Z4688,(R u77 Z656 77),(R u77 Z656 77)⟩,⟨(R u91 Z1378 91),Z5982,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2429,Z7474,Z2429,Z2429⟩,Z3205⟩,⟨⟨Z804,(R (R Z4857 u8 8) u72 72),Z804,Z804⟩,⟨(R u27 Z1572 27),Z6340,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2594,(R Z7775 u104 104),Z2594,Z2594⟩,Z3357⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3813,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1022,Z5175,Z1022,Z1022⟩,⟨(R u37 Z1962 37),(R (R Z6839 u34 34) u98 98),(R u37 Z1962 37),(R u37 Z1962 37)⟩,Z2805⟩,⟨⟨Z491,Z4304,Z491,Z491⟩,⟨(R u85 Z1187 85),Z5493,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u37 Z2278 37),(R (R Z7135 u34 34) u98 98),(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u121 Z2976 121)⟩,⟨⟨Z689,(R (R (R Z4747 u8 8) u56 56) u72 72),Z689,Z689⟩,⟨(R u27 Z1395 27),Z6044,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2445,(R Z7544 u104 104),Z2445,Z2445⟩,Z3257⟩,⟨⟨Z830,(R (R (R Z4898 u8 8) u56 56) u72 72),Z830,Z830⟩,⟨(R u30 Z1622 30),(R (R Z6535 u34 34) u98 98),(R u30 Z1622 30),(R u30 Z1622 30)⟩,⟨Z2647,Z7836,Z2647,Z2647⟩,Z3417⟩⟩,⟨⟨⟨Z175,Z3866,Z175,Z175⟩,⟨Z1041,Z5316,Z1041,Z1041⟩,⟨(R u121 Z2096 121),(R (R Z6891 u34 34) u98 98),(R u121 Z2096 121),(R u121 Z2096 121)⟩,Z2850⟩,⟨⟨(R u91 Z548 91),Z4472,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1231,(R Z5648 u56 56),Z1231,Z1231⟩,⟨(R Z2353 u38 38),(R (R Z7251 u34 34) u98 98),(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3089⟩,⟨⟨Z731,(R (R Z4788 u8 8) u72 72),Z731,Z731⟩,⟨(R (R Z1473 u13 13) u21 21),Z6092,(R (R Z1473 u13 13) u21 21),(R (R Z1473 u13 13) u21 21)⟩,⟨(R (R Z2483 u104 104) u108 108),(R (R (R Z7733 u34 34) u98 98) u104 104),(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,Z3283⟩,⟨⟨Z908,Z5005,Z908,Z908⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z6556 u34 34) u98 98),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2686,Z3515⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3642,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z933,Z5088,Z933,Z933⟩,⟨(R u44 (R u36 Z1836 36) 44),(R Z6620 u104 104),(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,(R u101 Z2740 101)⟩,⟨⟨(R Z298 u69 69),(R (R Z4016 u8 8) u72 72),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u30 Z1113 30),(R Z5413 u56 56),(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨Z2209,(R (R Z6999 u34 34) u98 98),Z2209,Z2209⟩,(R Z2911 u104 104)⟩,⟨⟨Z612,(R Z4636 u56 56),Z612,Z612⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5854,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2398,(R (R Z7448 u34 34) u98 98),Z2398,Z2398⟩,Z3158⟩,⟨⟨Z770,(R (R (R Z4834 u8 8) u56 56) u72 72),Z770,Z770⟩,⟨(R u30 Z1518 30),Z6178,(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨Z2568,(R (R Z7761 u34 34) u98 98),Z2568,Z2568⟩,Z3311⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3754,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z989,Z5120,Z989,Z989⟩,⟨(R u101 Z1898 101),Z6746,(R u101 Z1898 101),(R u101 Z1898 101)⟩,Z2791⟩,⟨⟨(R u77 (R u65 Z450 65) 77),Z4120,(R u77 (R u65 Z450 65) 77),(R u77 (R u65 Z450 65) 77)⟩,⟨Z1168,Z5461,Z1168,Z1168⟩,⟨(R u44 Z2233 44),(R (R Z7072 u34 34) u98 98),(R u44 Z2233 44),(R u44 Z2233 44)⟩,(R u121 Z2943 121)⟩,⟨⟨(R u77 (R Z666 u69 69) 77),Z4704,(R u77 (R Z666 u69 69) 77),(R u77 (R Z666 u69 69) 77)⟩,⟨(R u91 Z1382 91),(R (R Z5992 u34 34) u98 98),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2433,Z7503,Z2433,Z2433⟩,(R Z3209 u94 94)⟩,⟨⟨Z810,(R (R Z4874 u8 8) u72 72),Z810,Z810⟩,⟨(R u91 Z1586 91),Z6366,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2621,(R Z7805 u104 104),Z2621,Z2621⟩,Z3376⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3818,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1028,Z5190,Z1028,Z1028⟩,⟨(R u37 Z1972 37),(R (R Z6844 u34 34) u98 98),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R Z2827 u56 56)⟩,⟨⟨Z501,(R Z4356 u56 56),Z501,Z501⟩,⟨Z1193,(R Z5503 u56 56),Z1193,Z1193⟩,⟨(R u101 Z2307 101),(R Z7149 u104 104),(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u121 Z2980 121)⟩,⟨⟨(R u77 Z699 77),(R (R Z4757 u8 8) u72 72),(R u77 Z699 77),(R u77 Z699 77)⟩,⟨(R u91 Z1421 91),(R (R Z6063 u34 34) u98 98),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2449,(R (R (R Z7644 u34 34) u98 98) u104 104),Z2449,Z2449⟩,Z3262⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R (R Z4902 u8 8) u72 72),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1641,(R (R (R Z6539 u34 34) u98 98) u104 104),Z1641,Z1641⟩,(R u36 Z2655 36),Z3469⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),Z3881,(R (R Z190 u72 72) u100 100),(R (R Z190 u72 72) u100 100)⟩,⟨(R u85 Z1073 85),Z5341,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u121 Z2109 121),(R Z6909 u104 104),(R u121 Z2109 121),(R u121 Z2109 121)⟩,Z2856⟩,⟨⟨(R u91 Z557 91),Z4512,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1238,Z5693,Z1238,Z1238⟩,⟨Z2367,(R (R Z7255 u34 34) u98 98),Z2367,Z2367⟩,(R Z3101 u108 108)⟩,⟨⟨Z744,(R (R Z4796 u8 8) u72 72),Z744,Z744⟩,⟨(R u30 Z1502 30),Z6102,(R u30 Z1502 30),(R u30 Z1502 30)⟩,⟨(R u57 Z2490 57),(R (R Z7738 u34 34) u98 98),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3291⟩,⟨⟨Z913,Z5033,Z913,Z913⟩,⟨Z1765,(R (R Z6560 u34 34) u98 98),Z1765,Z1765⟩,Z2695,Z3548⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3668,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u27 Z945 27),Z5093,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 Z1879 37),(R Z6628 u104 104),(R u37 Z1879 37),(R u37 Z1879 37)⟩,Z2753⟩,⟨⟨(R Z324 u8 8),(R (R Z4032 u8 8) u72 72),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u85 Z1124 85),Z5428,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R Z2219 u108 108),(R Z7011 u104 104),(R Z2219 u108 108),(R Z2219 u108 108)⟩,(R u121 Z2931 121)⟩,⟨⟨(R Z616 u108 108),Z4656,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1347,(R Z5870 u56 56),Z1347,Z1347⟩,⟨Z2406,(R (R Z7452 u34 34) u98 98),Z2406,Z2406⟩,(R u30 Z3178 30)⟩,⟨⟨Z787,(R (R Z4842 u8 8) u72 72),Z787,Z787⟩,⟨(R u30 Z1522 30),Z6210,(R u30 Z1522 30),(R u30 Z1522 30)⟩,⟨Z2580,(R (R Z7765 u34 34) u98 98),Z2580,Z2580⟩,Z3315⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3776,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1005,Z5140,Z1005,Z1005⟩,⟨(R u101 Z1939 101),(R Z6756 u104 104),(R u101 Z1939 101),(R u101 Z1939 101)⟩,Z2795⟩,⟨⟨Z478,Z4268,Z478,Z478⟩,⟨(R u85 Z1177 85),Z5478,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u44 (R u36 Z2237 36) 44),(R (R Z7108 u34 34) u98 98),(R u44 (R u36 Z2237 36) 44),(R u44 (R u36 Z2237 36) 44)⟩,(R u57 Z2947 57)⟩,⟨⟨Z671,Z4724,Z671,Z671⟩,⟨(R u91 Z1387 91),Z6014,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2437,(R (R Z7525 u34 34) u98 98),Z2437,Z2437⟩,Z3233⟩,⟨⟨Z819,(R (R Z4886 u8 8) u72 72),Z819,Z819⟩,⟨(R u91 Z1596 91),Z6394,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2630,(R Z7809 u104 104),Z2630,Z2630⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3824,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1032,Z5215,Z1032,Z1032⟩,⟨(R u101 Z1996 101),(R Z6848 u104 104),(R u101 Z1996 101),(R u101 Z1996 101)⟩,Z2834⟩,⟨⟨Z508,Z4412,Z508,Z508⟩,⟨Z1202,(R Z5568 u56 56),Z1202,Z1202⟩,⟨(R u101 Z2316 101),(R (R Z7192 u34 34) u98 98),(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u77 Z706 77),(R (R (R Z4764 u8 8) u56 56) u72 72),(R u77 Z706 77),(R u77 Z706 77)⟩,⟨(R u91 Z1425 91),(R Z6070 u104 104),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u44 Z2453 44),(R (R Z7649 u34 34) u98 98),(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3267⟩,⟨⟨Z894,Z4914,Z894,Z894⟩,⟨Z1651,(R (R Z6547 u34 34) u98 98),Z1651,Z1651⟩,Z2662,Z3473⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3890,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u85 (R Z1091 u69 69) 85),Z5352,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u44 Z2130 44),(R Z6938 u104 104),(R u44 Z2130 44),(R u44 Z2130 44)⟩,Z2887⟩,⟨⟨Z576,Z4532,Z576,Z576⟩,⟨(R Z1248 u72 72),(R Z5747 u56 56),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2376,(R Z7268 u104 104),Z2376,Z2376⟩,(R u57 Z3112 57)⟩,⟨⟨(R u77 Z753 77),(R (R Z4804 u8 8) u72 72),(R u77 Z753 77),(R u77 Z753 77)⟩,⟨(R u30 Z1506 30),Z6122,(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨(R u121 Z2525 121),(R (R (R Z7743 u34 34) u98 98) u104 104),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3295⟩,⟨⟨Z920,Z5058,Z920,Z920⟩,⟨(R Z1812 u100 100),(R (R Z6568 u34 34) u98 98),(R Z1812 u100 100),(R Z1812 u100 100)⟩,(R Z2699 u100 100),Z3572⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3599,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z925,Z5072,Z925,Z925⟩,⟨(R u44 (R u36 Z1823 36) 44),Z6596,(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,(R u37 Z2712 37)⟩,⟨⟨(R (R Z271 u8 8) u38 38),(R (R Z3984 u8 8) u72 72),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u30 Z1106 30),Z5403,(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨(R (R Z2165 u98 98) u108 108),(R Z6974 u104 104),(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,Z2896⟩,⟨⟨Z592,Z4596,Z592,Z592⟩,⟨(R Z1253 u72 72),Z5820,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2381,Z7282,Z2381,Z2381⟩,(R u121 Z3137 121)⟩,⟨⟨Z759,(R (R Z4812 u8 8) u72 72),Z759,Z759⟩,⟨(R u30 Z1511 30),(R Z6140 u104 104),(R u30 Z1511 30),(R u30 Z1511 30)⟩,⟨Z2554,(R (R Z7754 u34 34) u98 98),Z2554,Z2554⟩,Z3302⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3742,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z971 91),(R Z5098 u56 56),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1889 101),Z6700,(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R (R Z2776 u38 38) u56 56)⟩,⟨⟨(R Z352 u69 69),(R (R Z4044 u8 8) u72 72),(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1133,(R Z5439 u56 56),Z1133,Z1133⟩,⟨(R u44 (R u36 Z2225 36) 44),Z7022,(R u44 (R u36 Z2225 36) 44),(R u44 (R u36 Z2225 36) 44)⟩,(R u121 Z2936 121)⟩,⟨⟨(R u77 Z650 77),Z4676,(R u77 Z650 77),(R u77 Z650 77)⟩,⟨(R Z1356 u94 94),Z5962,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2420,(R Z7465 u104 104),Z2420,Z2420⟩,Z3196⟩,⟨⟨(R Z801 u8 8),(R (R Z4853 u8 8) u72 72),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u27 Z1560 27),Z6316,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2591 u98 98),(R Z7771 u104 104),(R Z2591 u98 98),(R Z2591 u98 98)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3789,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1018,(R Z5168 u56 56),Z1018,Z1018⟩,⟨(R u37 Z1959 37),(R Z6798 u104 104),(R u37 Z1959 37),(R u37 Z1959 37)⟩,Z2802⟩,⟨⟨Z484,Z4296,Z484,Z484⟩,⟨Z1183,Z5488,Z1183,Z1183⟩,⟨(R u44 Z2242 44),(R (R Z7132 u34 34) u98 98),(R u44 Z2242 44),(R u44 Z2242 44)⟩,(R u121 Z2973 121)⟩,⟨⟨Z686,(R (R Z4740 u8 8) u72 72),Z686,Z686⟩,⟨(R u91 Z1392 91),Z6032,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u44 Z2442 44),(R (R Z7530 u34 34) u98 98),(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3246⟩,⟨⟨(R Z827 u72 72),(R (R (R Z4894 u8 8) u56 56) u72 72),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u30 Z1618 30),Z6470,(R u30 Z1618 30),(R u30 Z1618 30)⟩,⟨Z2644,(R Z7816 u104 104),Z2644,Z2644⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3858,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1037,(R Z5303 u56 56),Z1037,Z1037⟩,⟨(R Z2009 u104 104),(R Z6860 u104 104),(R Z2009 u104 104),(R Z2009 u104 104)⟩,Z2841⟩,⟨⟨(R u91 Z541 91),Z4460,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R (R Z1224 u8 8) u56 56),Z5606,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨Z2342,(R Z7230 u104 104),Z2342,Z2342⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R Z723 u94 94),(R (R Z4784 u8 8) u72 72),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u91 Z1430 91),Z6084,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2471,(R Z7662 u104 104),Z2471,Z2471⟩,Z3276⟩,⟨⟨Z904,Z4963,Z904,Z904⟩,⟨(R Z1656 u94 94),(R (R Z6553 u34 34) u98 98),(R Z1656 u94 94),(R Z1656 u94 94)⟩,Z2680,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3613,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z930,Z5077,Z930,Z930⟩,⟨(R u44 (R u36 Z1827 36) 44),(R Z6614 u104 104),(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,(R u101 Z2734 101)⟩,⟨⟨(R (R Z295 u69 69) u72 72),(R (R Z4000 u8 8) u72 72),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R u30 Z1110 30),Z5409,(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨Z2170,(R (R Z6996 u34 34) u98 98),Z2170,Z2170⟩,(R Z2908 u104 104)⟩,⟨⟨Z603,Z4620,Z603,Z603⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5849 u56 56),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2388,(R (R Z7444 u34 34) u98 98),Z2388,Z2388⟩,(R u121 Z3144 121)⟩,⟨⟨(R u77 Z764 77),(R (R Z4826 u8 8) u72 72),(R u77 Z764 77),(R u77 Z764 77)⟩,⟨(R u30 Z1515 30),Z6158,(R u30 Z1515 30),(R u30 Z1515 30)⟩,⟨(R Z2564 u34 34),(R (R Z7758 u34 34) u98 98),(R Z2564 u34 34),(R Z2564 u34 34)⟩,Z3306⟩⟩,⟨⟨⟨Z35,Z3747,Z35,Z35⟩,⟨(R u91 Z980 91),Z5116,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1894 101),Z6730,(R u101 Z1894 101),(R u101 Z1894 101)⟩,Z2781⟩,⟨⟨(R u77 (R u65 Z437 65) 77),Z4092,(R u77 (R u65 Z437 65) 77),(R u77 (R u65 Z437 65) 77)⟩,⟨(R Z1147 u94 94),Z5452,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u44 Z2229 44),Z7033,(R u44 Z2229 44),(R u44 Z2229 44)⟩,(R u121 Z2940 121)⟩,⟨⟨(R u77 Z657 77),Z4692,(R u77 Z657 77),(R u77 Z657 77)⟩,⟨(R u91 Z1379 91),(R (R Z5989 u34 34) u98 98),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2430,Z7478,Z2430,Z2430⟩,(R Z3206 u94 94)⟩,⟨⟨Z806,(R (R Z4858 u8 8) u72 72),Z806,Z806⟩,⟨(R u91 Z1580 91),Z6342,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2600,Z7789,Z2600,Z2600⟩,Z3372⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3814,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1025,Z5177,Z1025,Z1025⟩,⟨(R u37 Z1969 37),(R (R (R Z6840 u34 34) u98 98) u104 104),(R u37 Z1969 37),(R u37 Z1969 37)⟩,Z2806⟩,⟨⟨Z497,Z4308,Z497,Z497⟩,⟨(R u85 Z1188 85),Z5494,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u37 Z2287 37),(R (R Z7136 u34 34) u98 98),(R u37 Z2287 37),(R u37 Z2287 37)⟩,(R u121 Z2977 121)⟩,⟨⟨(R u30 Z690 30),(R (R Z4753 u8 8) u72 72),(R u30 Z690 30),(R u30 Z690 30)⟩,⟨(R u27 Z1398 27),Z6056,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u44 Z2446 44),Z7552,(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3258⟩,⟨⟨(R u65 Z859 65),(R (R (R Z4899 u8 8) u56 56) u72 72),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1626,(R (R Z6536 u34 34) u98 98),Z1626,Z1626⟩,Z2649,Z3418⟩⟩,⟨⟨⟨Z181,Z3868,Z181,Z181⟩,⟨(R u85 Z1069 85),Z5321,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R u121 Z2100 121),(R Z6893 u104 104),(R u121 Z2100 121),(R u121 Z2100 121)⟩,Z2853⟩,⟨⟨(R u91 Z550 91),Z4488,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1232,(R Z5649 u56 56),Z1232,Z1232⟩,⟨(R Z2354 u38 38),(R (R Z7252 u34 34) u98 98),(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3096⟩,⟨⟨Z733,(R (R Z4792 u8 8) u72 72),Z733,Z733⟩,⟨(R u85 (R u77 Z1487 77) 85),Z6094,(R u85 (R u77 Z1487 77) 85),(R u85 (R u77 Z1487 77) 85)⟩,⟨(R Z2485 u104 104),(R (R Z7735 u34 34) u98 98),(R Z2485 u104 104),(R Z2485 u104 104)⟩,(R Z3285 u56 56)⟩,⟨⟨Z909,Z5022,Z909,Z909⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z6557 u34 34) u98 98),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,Z2688,Z3536⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3653,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z934,Z5089,Z934,Z934⟩,⟨(R u36 Z1837 36),(R Z6622 u104 104),(R u36 Z1837 36),(R u36 Z1837 36)⟩,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z300,(R (R Z4020 u8 8) u72 72),Z300,Z300⟩,⟨Z1114,(R Z5414 u56 56),Z1114,Z1114⟩,⟨Z2211,(R (R Z7000 u34 34) u98 98),Z2211,Z2211⟩,(R u57 Z2916 57)⟩,⟨⟨(R Z613 u108 108),Z4640,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1307,(R Z5857 u56 56),Z1307,Z1307⟩,⟨Z2401,(R (R Z7449 u34 34) u98 98),Z2401,Z2401⟩,Z3172⟩,⟨⟨Z775,(R (R Z4836 u8 8) u72 72),Z775,Z775⟩,⟨(R u30 Z1519 30),(R (R Z6193 u34 34) u98 98),(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨Z2571,(R (R Z7762 u34 34) u98 98),Z2571,Z2571⟩,Z3312⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3755,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1000,Z5126,Z1000,Z1000⟩,⟨(R u101 Z1899 101),Z6750,(R u101 Z1899 101),(R u101 Z1899 101)⟩,Z2792⟩,⟨⟨Z459,Z4148,Z459,Z459⟩,⟨(R Z1169 u21 21),Z5462,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u44 (R u36 Z2234 36) 44),(R Z7074 u104 104),(R u44 (R u36 Z2234 36) 44),(R u44 (R u36 Z2234 36) 44)⟩,(R u121 Z2944 121)⟩,⟨⟨(R u77 (R Z668 u69 69) 77),(R Z4712 u56 56),(R u77 (R Z668 u69 69) 77),(R u77 (R Z668 u69 69) 77)⟩,⟨(R u91 Z1383 91),Z5994,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2434,(R Z7504 u104 104),Z2434,Z2434⟩,(R Z3210 u94 94)⟩,⟨⟨Z813,(R (R (R Z4879 u8 8) u56 56) u72 72),Z813,Z813⟩,⟨(R u91 Z1590 91),(R Z6370 u104 104),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2623,(R Z7806 u104 104),Z2623,Z2623⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3820,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1029,Z5191,Z1029,Z1029⟩,⟨(R u37 Z1973 37),(R (R Z6845 u34 34) u98 98),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R Z2829 u56 56)⟩,⟨⟨Z504,Z4360,Z504,Z504⟩,⟨Z1194,Z5506,Z1194,Z1194⟩,⟨(R u101 Z2310 101),(R Z7150 u104 104),(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u77 Z701 77),(R (R Z4759 u8 8) u72 72),(R u77 Z701 77),(R u77 Z701 77)⟩,⟨(R u91 Z1422 91),(R (R Z6064 u34 34) u98 98),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2450,(R (R Z7646 u34 34) u98 98),Z2450,Z2450⟩,Z3263⟩,⟨⟨(R u65 Z872 65),(R (R Z4903 u8 8) u72 72),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1642,(R (R (R Z6540 u34 34) u98 98) u104 104),Z1642,Z1642⟩,Z2656,Z3470⟩⟩,⟨⟨⟨(R Z191 u100 100),Z3882,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R u85 Z1077 85),Z5345,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨Z2112,Z6913,Z2112,Z2112⟩,Z2857⟩,⟨⟨(R u91 Z558 91),Z4520,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1240,Z5700,Z1240,Z1240⟩,⟨Z2368,(R (R Z7256 u34 34) u98 98),Z2368,Z2368⟩,(R Z3102 u108 108)⟩,⟨⟨Z749,(R (R Z4800 u8 8) u72 72),Z749,Z749⟩,⟨(R u30 Z1503 30),Z6110,(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨(R u121 Z2516 121),(R (R Z7739 u34 34) u98 98),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3292⟩,⟨⟨Z914,Z5039,Z914,Z914⟩,⟨(R u36 Z1773 36),(R (R Z6562 u34 34) u98 98),(R u36 Z1773 36),(R u36 Z1773 36)⟩,(R Z2696 u100 100),Z3550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3689,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u27 Z954 27),Z5094,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 Z1880 37),Z6654,(R u37 Z1880 37),(R u37 Z1880 37)⟩,Z2758⟩,⟨⟨(R (R Z347 u69 69) u72 72),(R (R (R Z4033 u8 8) u56 56) u72 72),(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨(R u85 Z1125 85),Z5431,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R Z2220 u108 108),(R Z7012 u104 104),(R Z2220 u108 108),(R Z2220 u108 108)⟩,(R u121 Z2932 121)⟩,⟨⟨(R Z617 u108 108),(R Z4660 u56 56),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1348,(R Z5871 u56 56),Z1348,Z1348⟩,⟨Z2407,(R Z7453 u104 104),Z2407,Z2407⟩,Z3186⟩,⟨⟨Z793,(R (R (R Z4845 u8 8) u56 56) u72 72),Z793,Z793⟩,⟨(R u30 Z1524 30),(R (R Z6309 u34 34) u98 98),(R u30 Z1524 30),(R u30 Z1524 30)⟩,⟨Z2582,(R (R Z7766 u34 34) u98 98),Z2582,Z2582⟩,Z3316⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3778,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1008,(R Z5144 u56 56),Z1008,Z1008⟩,⟨(R u101 Z1940 101),Z6759,(R u101 Z1940 101),(R u101 Z1940 101)⟩,Z2796⟩,⟨⟨Z480,Z4272,Z480,Z480⟩,⟨(R u85 Z1178 85),Z5479,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u44 (R u36 Z2238 36) 44),Z7116,(R u44 (R u36 Z2238 36) 44),(R u44 (R u36 Z2238 36) 44)⟩,(R u57 Z2950 57)⟩,⟨⟨Z682,Z4728,Z682,Z682⟩,⟨(R u91 Z1388 91),Z6018,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2438,(R (R Z7526 u34 34) u98 98),Z2438,Z2438⟩,Z3234⟩,⟨⟨Z822,(R (R Z4887 u8 8) u72 72),Z822,Z822⟩,⟨(R u91 Z1597 91),(R (R Z6454 u34 34) u98 98),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2632,(R Z7810 u104 104),Z2632,Z2632⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3825,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1033,(R Z5218 u56 56),Z1033,Z1033⟩,⟨(R u101 Z1997 101),Z6852,(R u101 Z1997 101),(R u101 Z1997 101)⟩,Z2836⟩,⟨⟨Z509,Z4424,Z509,Z509⟩,⟨Z1206,Z5587,Z1206,Z1206⟩,⟨(R u101 (R u77 Z2317 77) 101),(R Z7194 u104 104),(R u101 (R u77 Z2317 77) 101),(R u101 (R u77 Z2317 77) 101)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z708,(R (R Z4765 u8 8) u72 72),Z708,Z708⟩,⟨(R u91 Z1426 91),Z6078,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u44 Z2454 44),(R (R Z7650 u34 34) u98 98),(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3268⟩,⟨⟨Z896,Z4939,Z896,Z896⟩,⟨Z1652,(R (R Z6548 u34 34) u98 98),Z1652,Z1652⟩,(R u36 Z2663 36),Z3475⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3891,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z5361,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u44 Z2133 44),(R (R Z6949 u34 34) u98 98),(R u44 Z2133 44),(R u44 Z2133 44)⟩,Z2889⟩,⟨⟨(R u44 Z578 44),(R Z4540 u56 56),(R u44 Z578 44),(R u44 Z578 44)⟩,⟨Z1249,(R Z5748 u56 56),Z1249,Z1249⟩,⟨Z2377,(R Z7269 u104 104),Z2377,Z2377⟩,(R u57 Z3117 57)⟩,⟨⟨(R u77 Z754 77),(R (R Z4806 u8 8) u72 72),(R u77 Z754 77),(R u77 Z754 77)⟩,⟨(R u30 Z1507 30),(R (R Z6130 u34 34) u98 98),(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨(R u121 Z2529 121),(R (R (R Z7744 u34 34) u98 98) u104 104),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3297⟩,⟨⟨Z921,Z5065,Z921,Z921⟩,⟨(R Z1813 u100 100),(R Z6570 u104 104),(R Z1813 u100 100),(R Z1813 u100 100)⟩,Z2700,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3602,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z926,Z5073,Z926,Z926⟩,⟨(R u36 Z1824 36),Z6598,(R u36 Z1824 36),(R u36 Z1824 36)⟩,(R u37 Z2714 37)⟩,⟨⟨(R Z272 u38 38),(R (R Z3988 u8 8) u72 72),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1107,(R Z5404 u56 56),Z1107,Z1107⟩,⟨(R Z2166 u108 108),(R (R Z6992 u34 34) u98 98),(R Z2166 u108 108),(R Z2166 u108 108)⟩,Z2898⟩,⟨⟨Z593,Z4600,Z593,Z593⟩,⟨Z1254,(R Z5843 u56 56),Z1254,Z1254⟩,⟨Z2382,(R (R Z7401 u34 34) u98 98),Z2382,Z2382⟩,(R u121 Z3138 121)⟩,⟨⟨Z760,(R (R Z4817 u8 8) u72 72),Z760,Z760⟩,⟨(R u30 Z1512 30),Z6146,(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨Z2559,(R (R Z7755 u34 34) u98 98),Z2559,Z2559⟩,Z3303⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3743,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u91 Z973 91),Z5099,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1890 101),Z6702,(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R (R Z2777 u38 38) u56 56)⟩,⟨⟨Z406,(R (R Z4048 u8 8) u72 72),Z406,Z406⟩,⟨Z1134,Z5441,Z1134,Z1134⟩,⟨(R u44 Z2226 44),Z7023,(R u44 Z2226 44),(R u44 Z2226 44)⟩,(R u121 Z2937 121)⟩,⟨⟨(R u77 Z651 77),(R Z4680 u56 56),(R u77 Z651 77),(R u77 Z651 77)⟩,⟨(R Z1358 u94 94),Z5970,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2421,(R Z7466 u104 104),Z2421,Z2421⟩,Z3198⟩,⟨⟨(R Z802 u8 8),(R (R (R Z4855 u8 8) u56 56) u72 72),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u27 Z1566 27),Z6328,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2592 u98 98),(R Z7772 u104 104),(R Z2592 u98 98),(R Z2592 u98 98)⟩,Z3353⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3810,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨Z1019,Z5171,Z1019,Z1019⟩,⟨(R u37 Z1960 37),(R (R Z6819 u34 34) u98 98),(R u37 Z1960 37),(R u37 Z1960 37)⟩,Z2803⟩,⟨⟨Z485,(R Z4299 u56 56),Z485,Z485⟩,⟨Z1184,(R Z5490 u56 56),Z1184,Z1184⟩,⟨(R u44 (R u36 Z2243 36) 44),(R (R Z7133 u34 34) u98 98),(R u44 (R u36 Z2243 36) 44),(R u44 (R u36 Z2243 36) 44)⟩,(R u121 Z2974 121)⟩,⟨⟨(R u30 Z687 30),(R (R Z4742 u8 8) u72 72),(R u30 Z687 30),(R u30 Z687 30)⟩,⟨(R u91 Z1393 91),Z6034,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2443,(R Z7540 u104 104),Z2443,Z2443⟩,Z3247⟩,⟨⟨(R Z828 u72 72),(R (R Z4895 u8 8) u72 72),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u30 Z1620 30),(R (R Z6533 u34 34) u98 98),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2645,(R Z7817 u104 104),Z2645,Z2645⟩,Z3413⟩⟩,⟨⟨⟨Z141,Z3859,Z141,Z141⟩,⟨Z1038,Z5314,Z1038,Z1038⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R Z6861 u104 104),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,Z2842⟩,⟨⟨(R u91 Z544 91),Z4464,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R (R Z1225 u8 8) u56 56),(R Z5621 u56 56),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R Z2350 u38 38),(R (R Z7248 u34 34) u98 98),(R Z2350 u38 38),(R Z2350 u38 38)⟩,(R u44 Z3069 44)⟩,⟨⟨Z724,(R (R Z4786 u8 8) u72 72),Z724,Z724⟩,⟨Z1446,Z6086,Z1446,Z1446⟩,⟨Z2477,(R Z7663 u104 104),Z2477,Z2477⟩,Z3277⟩,⟨⟨Z905,(R Z4975 u56 56),Z905,Z905⟩,⟨Z1657,(R (R Z6554 u34 34) u98 98),Z1657,Z1657⟩,Z2682,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3614,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z931,Z5083,Z931,Z931⟩,⟨(R u36 Z1828 36),(R Z6616 u104 104),(R u36 Z1828 36),(R u36 Z1828 36)⟩,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R (R Z296 u69 69) u72 72),(R (R Z4004 u8 8) u72 72),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨Z1111,Z5410,Z1111,Z1111⟩,⟨(R u44 Z2175 44),(R (R Z6997 u34 34) u98 98),(R u44 Z2175 44),(R u44 Z2175 44)⟩,(R Z2909 u104 104)⟩,⟨⟨Z605,Z4624,Z605,Z605⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5852,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2389,(R (R (R Z7445 u34 34) u98 98) u104 104),Z2389,Z2389⟩,(R u121 Z3150 121)⟩,⟨⟨(R u77 Z765 77),(R (R Z4827 u8 8) u72 72),(R u77 Z765 77),(R u77 Z765 77)⟩,⟨(R u30 Z1516 30),Z6160,(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨(R Z2565 u34 34),(R (R Z7759 u34 34) u98 98),(R Z2565 u34 34),(R Z2565 u34 34)⟩,Z3308⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3749,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u91 Z982 91),Z5118,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1895 101),(R (R Z6738 u34 34) u98 98),(R u101 Z1895 101),(R u101 Z1895 101)⟩,Z2784⟩,⟨⟨(R u65 Z441 65),Z4096,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1148,Z5457,Z1148,Z1148⟩,⟨(R u44 (R u36 Z2231 36) 44),(R (R Z7043 u34 34) u98 98),(R u44 (R u36 Z2231 36) 44),(R u44 (R u36 Z2231 36) 44)⟩,(R u121 Z2941 121)⟩,⟨⟨(R u77 Z660 77),(R Z4696 u56 56),(R u77 Z660 77),(R u77 Z660 77)⟩,⟨(R u91 Z1380 91),(R (R Z5990 u34 34) u98 98),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2431,Z7482,Z2431,Z2431⟩,(R Z3207 u94 94)⟩,⟨⟨Z807,(R (R Z4868 u8 8) u72 72),Z807,Z807⟩,⟨(R u91 Z1584 91),(R (R Z6362 u34 34) u98 98),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2616,(R Z7803 u104 104),Z2616,Z2616⟩,Z3373⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3816,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1026,Z5178,Z1026,Z1026⟩,⟨(R u37 Z1970 37),(R (R Z6842 u34 34) u98 98),(R u37 Z1970 37),(R u37 Z1970 37)⟩,Z2821⟩,⟨⟨Z498,Z4312,Z498,Z498⟩,⟨(R u85 Z1189 85),Z5496,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u37 Z2290 37),(R Z7146 u104 104),(R u37 Z2290 37),(R u37 Z2290 37)⟩,(R u121 Z2978 121)⟩,⟨⟨(R u30 Z691 30),(R (R Z4755 u8 8) u72 72),(R u30 Z691 30),(R u30 Z691 30)⟩,⟨(R u27 Z1399 27),(R (R Z6061 u34 34) u98 98),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u44 Z2447 44),Z7559,(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3259⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R (R (R Z4900 u8 8) u56 56) u72 72),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1631,(R (R (R Z6537 u34 34) u98 98) u104 104),Z1631,Z1631⟩,(R u36 Z2650 36),Z3420⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3875,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u85 Z1070 85),Z5322,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u121 Z2102 121),Z6899,(R u121 Z2102 121),(R u121 Z2102 121)⟩,Z2854⟩,⟨⟨(R u91 Z554 91),Z4504,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1234,(R Z5659 u56 56),Z1234,Z1234⟩,⟨(R Z2355 u38 38),(R (R Z7253 u34 34) u98 98),(R Z2355 u38 38),(R Z2355 u38 38)⟩,(R Z3099 u108 108)⟩,⟨⟨Z734,(R (R Z4794 u8 8) u72 72),Z734,Z734⟩,⟨(R u85 (R u77 Z1493 77) 85),Z6096,(R u85 (R u77 Z1493 77) 85),(R u85 (R u77 Z1493 77) 85)⟩,⟨(R (R Z2486 u104 104) u108 108),(R (R Z7736 u34 34) u98 98),(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,(R Z3288 u56 56)⟩,⟨⟨Z910,(R Z5025 u56 56),Z910,Z910⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z6558 u34 34) u98 98),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,Z2691,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3661,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z935,Z5090,Z935,Z935⟩,⟨(R u44 (R u36 Z1838 36) 44),(R Z6624 u104 104),(R u44 (R u36 Z1838 36) 44),(R u44 (R u36 Z1838 36) 44)⟩,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R Z322 u8 8),(R (R Z4024 u8 8) u72 72),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u30 Z1115 30),Z5415,(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨Z2214,(R Z7001 u104 104),Z2214,Z2214⟩,(R u57 Z2929 57)⟩,⟨⟨(R Z614 u108 108),Z4644,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u30 Z1324 30),(R Z5863 u56 56),(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨Z2403,(R (R Z7450 u34 34) u98 98),Z2403,Z2403⟩,(R u30 Z3173 30)⟩,⟨⟨Z777,(R (R Z4838 u8 8) u72 72),Z777,Z777⟩,⟨(R u30 Z1520 30),(R (R Z6194 u34 34) u98 98),(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨Z2574,(R (R Z7763 u34 34) u98 98),Z2574,Z2574⟩,Z3313⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3756,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1001,Z5135,Z1001,Z1001⟩,⟨(R u101 Z1901 101),Z6752,(R u101 Z1901 101),(R u101 Z1901 101)⟩,Z2793⟩,⟨⟨Z471,Z4244,Z471,Z471⟩,⟨(R u85 Z1175 85),Z5463,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u44 Z2235 44),(R (R Z7085 u34 34) u98 98),(R u44 Z2235 44),(R u44 Z2235 44)⟩,(R u121 Z2945 121)⟩,⟨⟨(R u77 (R Z669 u69 69) 77),(R Z4716 u56 56),(R u77 (R Z669 u69 69) 77),(R u77 (R Z669 u69 69) 77)⟩,⟨(R u91 Z1384 91),(R Z5998 u104 104),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2435,(R (R Z7522 u34 34) u98 98),Z2435,Z2435⟩,Z3211⟩,⟨⟨Z815,(R (R Z4883 u8 8) u72 72),Z815,Z815⟩,⟨(R u91 Z1591 91),Z6378,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2626,(R Z7807 u104 104),Z2626,Z2626⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3822,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1030,Z5206,Z1030,Z1030⟩,⟨(R u37 Z1974 37),(R (R Z6846 u34 34) u98 98),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R Z2830 u56 56)⟩,⟨⟨Z506,Z4364,Z506,Z506⟩,⟨Z1199,Z5507,Z1199,Z1199⟩,⟨(R u101 (R u77 Z2311 77) 101),(R Z7151 u104 104),(R u101 (R u77 Z2311 77) 101),(R u101 (R u77 Z2311 77) 101)⟩,(R u121 Z2982 121)⟩,⟨⟨(R u77 Z702 77),(R (R Z4760 u8 8) u72 72),(R u77 Z702 77),(R u77 Z702 77)⟩,⟨(R u91 Z1423 91),Z6066,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2451,(R (R Z7647 u34 34) u98 98),Z2451,Z2451⟩,Z3264⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4906,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1649,(R (R Z6545 u34 34) u98 98),Z1649,Z1649⟩,(R u36 Z2657 36),Z3471⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u100 100),Z3883,(R (R Z192 u72 72) u100 100),(R (R Z192 u72 72) u100 100)⟩,⟨(R u85 Z1079 85),Z5349,(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨Z2117,Z6916,Z2117,Z2117⟩,Z2858⟩,⟨⟨Z560,Z4524,Z560,Z560⟩,⟨Z1242,(R Z5734 u56 56),Z1242,Z1242⟩,⟨Z2371,(R Z7266 u104 104),Z2371,Z2371⟩,(R Z3103 u108 108)⟩,⟨⟨(R u77 Z751 77),(R (R Z4801 u8 8) u72 72),(R u77 Z751 77),(R u77 Z751 77)⟩,⟨(R u30 Z1504 30),Z6112,(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨(R u121 Z2519 121),(R (R Z7740 u34 34) u98 98),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3293⟩,⟨⟨Z916,Z5040,Z916,Z916⟩,⟨Z1791,(R (R Z6564 u34 34) u98 98),Z1791,Z1791⟩,(R Z2697 u100 100),Z3551⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3690,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z964 91),Z5095,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u37 Z1881 37),Z6656,(R u37 Z1881 37),(R u37 Z1881 37)⟩,Z2762⟩,⟨⟨(R (R Z348 u69 69) u72 72),(R (R (R Z4035 u8 8) u56 56) u72 72),(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,⟨(R u85 Z1127 85),Z5432,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R Z2221 u108 108),(R Z7013 u104 104),(R Z2221 u108 108),(R Z2221 u108 108)⟩,(R u121 Z2933 121)⟩,⟨⟨(R u77 Z645 77),Z4664,(R u77 Z645 77),(R u77 Z645 77)⟩,⟨Z1353,Z5954,Z1353,Z1353⟩,⟨Z2414,(R Z7462 u104 104),Z2414,Z2414⟩,Z3187⟩,⟨⟨(R Z798 u8 8),(R (R Z4846 u8 8) u72 72),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u30 Z1525 30),(R (R Z6310 u34 34) u98 98),(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨Z2585,(R (R Z7767 u34 34) u98 98),Z2585,Z2585⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3783,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1011,Z5146,Z1011,Z1011⟩,⟨(R u101 Z1941 101),(R (R Z6783 u34 34) u98 98),(R u101 Z1941 101),(R u101 Z1941 101)⟩,Z2797⟩,⟨⟨Z481,Z4284,Z481,Z481⟩,⟨Z1180,Z5481,Z1180,Z1180⟩,⟨(R u44 Z2239 44),(R (R Z7128 u34 34) u98 98),(R u44 Z2239 44),(R u44 Z2239 44)⟩,(R u57 Z2951 57)⟩,⟨⟨(R u30 Z683 30),Z4732,(R u30 Z683 30),(R u30 Z683 30)⟩,⟨(R u91 Z1389 91),Z6022,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2439,(R (R Z7527 u34 34) u98 98),Z2439,Z2439⟩,Z3239⟩,⟨⟨(R Z824 u72 72),(R (R Z4888 u8 8) u72 72),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u91 Z1598 91),(R (R Z6456 u34 34) u98 98),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2639,(R Z7811 u104 104),Z2639,Z2639⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3830,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1034,Z5221,Z1034,Z1034⟩,⟨(R u101 Z1998 101),(R Z6857 u104 104),(R u101 Z1998 101),(R u101 Z1998 101)⟩,Z2837⟩,⟨⟨Z510,Z4428,Z510,Z510⟩,⟨Z1212,Z5596,Z1212,Z1212⟩,⟨(R u101 (R u77 Z2320 77) 101),(R (R Z7205 u34 34) u98 98),(R u101 (R u77 Z2320 77) 101),(R u101 (R u77 Z2320 77) 101)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z710,(R (R Z4766 u8 8) u72 72),Z710,Z710⟩,⟨(R u91 Z1427 91),Z6080,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2455,(R (R Z7651 u34 34) u98 98),Z2455,Z2455⟩,Z3270⟩,⟨⟨Z898,Z4957,Z898,Z898⟩,⟨(R Z1653 u94 94),(R (R Z6549 u34 34) u98 98),(R Z1653 u94 94),(R Z1653 u94 94)⟩,(R u36 Z2667 36),Z3489⟩⟩,⟨⟨⟨Z247,Z3892,Z247,Z247⟩,⟨(R u85 (R Z1093 u69 69) 85),Z5371,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨Z2150,(R Z6951 u104 104),Z2150,Z2150⟩,Z2890⟩,⟨⟨(R u44 Z580 44),Z4544,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R Z1250 u72 72),(R Z5749 u56 56),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z2378,(R Z7270 u104 104),Z2378,Z2378⟩,(R u57 Z3118 57)⟩,⟨⟨Z755,(R (R (R Z4809 u8 8) u56 56) u72 72),Z755,Z755⟩,⟨(R u30 Z1508 30),(R (R Z6132 u34 34) u98 98),(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨Z2537,(R (R (R Z7745 u34 34) u98 98) u104 104),Z2537,Z2537⟩,Z3298⟩,⟨⟨Z922,Z5066,Z922,Z922⟩,⟨(R Z1814 u100 100),(R Z6572 u104 104),(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u37 Z2703 37),Z3575⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3603,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z927,Z5075,Z927,Z927⟩,⟨(R u36 Z1825 36),(R Z6610 u104 104),(R u36 Z1825 36),(R u36 Z1825 36)⟩,(R u101 Z2729 101)⟩,⟨⟨Z293,(R (R Z3992 u8 8) u72 72),Z293,Z293⟩,⟨Z1108,Z5405,Z1108,Z1108⟩,⟨(R (R Z2167 u98 98) u108 108),(R (R (R Z6993 u34 34) u98 98) u104 104),(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,Z2900⟩,⟨⟨Z596,(R Z4608 u56 56),Z596,Z596⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5847 u56 56),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2385,(R (R Z7424 u34 34) u98 98),Z2385,Z2385⟩,(R u121 Z3142 121)⟩,⟨⟨(R u77 Z761 77),(R (R Z4819 u8 8) u72 72),(R u77 Z761 77),(R u77 Z761 77)⟩,⟨(R u30 Z1513 30),Z6148,(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨(R Z2562 u34 34),(R (R Z7756 u34 34) u98 98),(R Z2562 u34 34),(R Z2562 u34 34)⟩,Z3304⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3745,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u91 Z977 91),Z5100,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1891 101),(R (R Z6721 u34 34) u98 98),(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R Z2778 u38 38)⟩,⟨⟨(R u1 Z415 1),Z4060,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1137,Z5443,Z1137,Z1137⟩,⟨(R u44 Z2227 44),Z7026,(R u44 Z2227 44),(R u44 Z2227 44)⟩,(R u121 Z2938 121)⟩,⟨⟨(R u77 Z654 77),Z4684,(R u77 Z654 77),(R u77 Z654 77)⟩,⟨(R u27 Z1377 27),Z5974,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2427,(R Z7467 u104 104),Z2427,Z2427⟩,Z3201⟩,⟨⟨(R Z803 u8 8),(R (R Z4856 u8 8) u72 72),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u27 Z1571 27),Z6338,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2593 u98 98),(R Z7774 u104 104),(R Z2593 u98 98),(R Z2593 u98 98)⟩,Z3355⟩⟩,⟨⟨⟨Z88,Z3811,Z88,Z88⟩,⟨Z1021,(R Z5174 u56 56),Z1021,Z1021⟩,⟨(R u37 Z1961 37),(R Z6821 u104 104),(R u37 Z1961 37),(R u37 Z1961 37)⟩,Z2804⟩,⟨⟨Z488,(R Z4300 u56 56),Z488,Z488⟩,⟨(R u85 Z1186 85),Z5492,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z2276,(R (R Z7134 u34 34) u98 98),Z2276,Z2276⟩,(R u121 Z2975 121)⟩,⟨⟨(R u30 Z688 30),(R (R Z4744 u8 8) u72 72),(R u30 Z688 30),(R u30 Z688 30)⟩,⟨Z1394,Z6042,Z1394,Z1394⟩,⟨Z2444,(R Z7543 u104 104),Z2444,Z2444⟩,Z3252⟩,⟨⟨(R Z829 u72 72),(R (R Z4897 u8 8) u72 72),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u30 Z1621 30),(R (R Z6534 u34 34) u98 98),(R u30 Z1621 30),(R u30 Z1621 30)⟩,⟨Z2646,Z7835,Z2646,Z2646⟩,Z3415⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3861,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1040,Z5315,Z1040,Z1040⟩,⟨(R u121 Z2093 121),(R Z6862 u104 104),(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z2845⟩,⟨⟨(R u91 Z546 91),Z4468,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R (R Z1227 u8 8) u56 56),Z5636,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R Z2351 u38 38),(R (R (R Z7249 u34 34) u98 98) u104 104),(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3074⟩,⟨⟨Z729,(R (R Z4787 u8 8) u72 72),Z729,Z729⟩,⟨Z1447,Z6090,Z1447,Z1447⟩,⟨(R (R Z2482 u104 104) u108 108),Z7680,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,Z3280⟩,⟨⟨Z906,Z4995,Z906,Z906⟩,⟨(R Z1658 u94 94),(R (R Z6555 u34 34) u98 98),(R Z1658 u94 94),(R Z1658 u94 94)⟩,Z2684,Z3508⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3620,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z932,Z5086,Z932,Z932⟩,⟨(R u44 (R u36 Z1835 36) 44),(R Z6618 u104 104),(R u44 (R u36 Z1835 36) 44),(R u44 (R u36 Z1835 36) 44)⟩,(R u101 Z2738 101)⟩,⟨⟨(R (R Z297 u69 69) u72 72),(R (R Z4008 u8 8) u72 72),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R u30 Z1112 30),(R Z5412 u56 56),(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨Z2207,(R (R Z6998 u34 34) u98 98),Z2207,Z2207⟩,(R Z2910 u104 104)⟩,⟨⟨Z608,Z4628,Z608,Z608⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5853 u56 56),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2392,(R (R Z7447 u34 34) u98 98),Z2392,Z2392⟩,Z3155⟩,⟨⟨(R u77 Z766 77),(R (R Z4831 u8 8) u72 72),(R u77 Z766 77),(R u77 Z766 77)⟩,⟨(R u30 Z1517 30),Z6162,(R u30 Z1517 30),(R u30 Z1517 30)⟩,⟨(R Z2567 u34 34),(R (R Z7760 u34 34) u98 98),(R Z2567 u34 34),(R Z2567 u34 34)⟩,Z3310⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3750,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z985,Z5119,Z985,Z985⟩,⟨(R u101 Z1896 101),(R Z6740 u104 104),(R u101 Z1896 101),(R u101 Z1896 101)⟩,Z2790⟩,⟨⟨(R u77 (R u65 Z443 65) 77),(R Z4108 u56 56),(R u77 (R u65 Z443 65) 77),(R u77 (R u65 Z443 65) 77)⟩,⟨Z1158,(R Z5460 u56 56),Z1158,Z1158⟩,⟨(R u44 (R u36 Z2232 36) 44),(R Z7045 u104 104),(R u44 (R u36 Z2232 36) 44),(R u44 (R u36 Z2232 36) 44)⟩,(R u121 Z2942 121)⟩,⟨⟨(R u77 (R Z665 u69 69) 77),Z4700,(R u77 (R Z665 u69 69) 77),(R u77 (R Z665 u69 69) 77)⟩,⟨(R u91 Z1381 91),(R (R Z5991 u34 34) u98 98),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2432,(R (R Z7502 u34 34) u98 98),Z2432,Z2432⟩,(R Z3208 u94 94)⟩,⟨⟨Z809,(R (R (R Z4872 u8 8) u56 56) u72 72),Z809,Z809⟩,⟨(R u91 Z1585 91),(R (R Z6364 u34 34) u98 98),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2618,(R Z7804 u104 104),Z2618,Z2618⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3817,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1027,(R Z5189 u56 56),Z1027,Z1027⟩,⟨(R u37 Z1971 37),(R (R Z6843 u34 34) u98 98),(R u37 Z1971 37),(R u37 Z1971 37)⟩,Z2824⟩,⟨⟨Z499,Z4328,Z499,Z499⟩,⟨(R u85 Z1190 85),Z5500,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u101 Z2304 101),(R Z7147 u104 104),(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u77 Z698 77),(R (R Z4756 u8 8) u72 72),(R u77 Z698 77),(R u77 Z698 77)⟩,⟨(R u27 Z1401 27),(R (R Z6062 u34 34) u98 98),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u44 Z2448 44),(R (R Z7643 u34 34) u98 98),(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3260⟩,⟨⟨(R u65 Z866 65),(R (R Z4901 u8 8) u72 72),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1640,(R (R (R Z6538 u34 34) u98 98) u104 104),Z1640,Z1640⟩,Z2651,Z3463⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u100 100),Z3880,(R (R Z189 u72 72) u100 100),(R (R Z189 u72 72) u100 100)⟩,⟨(R u85 Z1072 85),Z5340,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R u121 Z2106 121),(R (R Z6907 u34 34) u98 98),(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z2855⟩,⟨⟨(R u91 Z555 91),Z4508,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1236,Z5661,Z1236,Z1236⟩,⟨Z2366,(R (R Z7254 u34 34) u98 98),Z2366,Z2366⟩,Z3100⟩,⟨⟨Z742,(R (R (R Z4795 u8 8) u56 56) u72 72),Z742,Z742⟩,⟨(R u30 Z1501 30),Z6100,(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨(R (R Z2487 u104 104) u108 108),(R (R Z7737 u34 34) u98 98),(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,(R Z3290 u56 56)⟩,⟨⟨Z911,Z5029,Z911,Z911⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z6559 u34 34) u98 98),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R Z2694 u100 100),Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3663,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u27 Z941 27),Z5091,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u36 (R Z1841 u34 34) 36),(R Z6626 u104 104),(R u36 (R Z1841 u34 34) 36),(R u36 (R Z1841 u34 34) 36)⟩,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R Z323 u8 8),(R (R Z4028 u8 8) u72 72),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u85 Z1122 85),Z5417,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R Z2217 u108 108),(R Z7010 u104 104),(R Z2217 u108 108),(R Z2217 u108 108)⟩,(R u121 Z2930 121)⟩,⟨⟨(R Z615 u108 108),Z4652,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1331,(R Z5869 u56 56),Z1331,Z1331⟩,⟨Z2404,(R (R Z7451 u34 34) u98 98),Z2404,Z2404⟩,(R u30 Z3174 30)⟩,⟨⟨Z781,(R (R Z4840 u8 8) u72 72),Z781,Z781⟩,⟨(R u30 Z1521 30),(R (R Z6196 u34 34) u98 98),(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨Z2578,(R (R Z7764 u34 34) u98 98),Z2578,Z2578⟩,Z3314⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3757,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1002,Z5139,Z1002,Z1002⟩,⟨(R u101 (R Z1904 u69 69) 101),(R (R Z6754 u34 34) u98 98),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,Z2794⟩,⟨⟨Z475,Z4264,Z475,Z475⟩,⟨(R u85 Z1176 85),(R Z5477 u56 56),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u44 Z2236 44),Z7090,(R u44 Z2236 44),(R u44 Z2236 44)⟩,Z2946⟩,⟨⟨(R u77 (R Z670 u69 69) 77),(R Z4720 u56 56),(R u77 (R Z670 u69 69) 77),(R u77 (R Z670 u69 69) 77)⟩,⟨(R u91 Z1385 91),Z6006,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u44 Z2436 44),(R (R (R Z7523 u34 34) u98 98) u104 104),(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3219⟩,⟨⟨Z816,(R (R (R Z4885 u8 8) u56 56) u72 72),Z816,Z816⟩,⟨(R u91 Z1592 91),Z6390,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2627,(R Z7808 u104 104),Z2627,Z2627⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3823,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1031,Z5214,Z1031,Z1031⟩,⟨(R u101 Z1995 101),(R (R Z6847 u34 34) u98 98),(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R Z2831 u56 56)⟩,⟨⟨Z507,Z4368,Z507,Z507⟩,⟨Z1201,Z5508,Z1201,Z1201⟩,⟨(R u101 Z2313 101),Z7165,(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R u77 Z704 77),(R (R Z4761 u8 8) u72 72),(R u77 Z704 77),(R u77 Z704 77)⟩,⟨(R u91 Z1424 91),Z6068,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u44 Z2452 44),(R (R Z7648 u34 34) u98 98),(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3265⟩,⟨⟨Z883,Z4912,Z883,Z883⟩,⟨Z1650,(R (R Z6546 u34 34) u98 98),Z1650,Z1650⟩,(R u36 Z2661 36),Z3472⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u100 100),Z3888,(R (R Z193 u72 72) u100 100),(R (R Z193 u72 72) u100 100)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z5350,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u44 Z2118 44),(R (R Z6936 u34 34) u98 98),(R u44 Z2118 44),(R u44 Z2118 44)⟩,Z2886⟩,⟨⟨Z565,Z4528,Z565,Z565⟩,⟨Z1245,Z5736,Z1245,Z1245⟩,⟨Z2374,(R Z7267 u104 104),Z2374,Z2374⟩,(R u57 Z3106 57)⟩,⟨⟨(R u77 Z752 77),(R (R Z4802 u8 8) u72 72),(R u77 Z752 77),(R u77 Z752 77)⟩,⟨(R u30 Z1505 30),Z6114,(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨(R u121 Z2523 121),(R (R (R Z7742 u34 34) u98 98) u104 104),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3294⟩,⟨⟨Z918,(R Z5053 u56 56),Z918,Z918⟩,⟨Z1811,(R (R Z6566 u34 34) u98 98),Z1811,Z1811⟩,(R Z2698 u100 100),Z3570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3694,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z967 91),Z5096,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 Z1885 37),Z6670,(R u37 Z1885 37),(R u37 Z1885 37)⟩,Z2771⟩,⟨⟨(R (R Z349 u69 69) u72 72),(R (R (R Z4036 u8 8) u56 56) u72 72),(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,⟨(R u85 Z1128 85),Z5434,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨Z2222,(R Z7014 u104 104),Z2222,Z2222⟩,(R u121 Z2934 121)⟩,⟨⟨(R u77 Z647 77),Z4668,(R u77 Z647 77),(R u77 Z647 77)⟩,⟨(R Z1354 u94 94),Z5956,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2415,(R Z7463 u104 104),Z2415,Z2415⟩,Z3192⟩,⟨⟨(R Z799 u8 8),(R (R Z4847 u8 8) u72 72),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u30 Z1526 30),(R (R Z6311 u34 34) u98 98),(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨(R Z2588 u98 98),(R (R Z7768 u34 34) u98 98),(R Z2588 u98 98),(R Z2588 u98 98)⟩,Z3341⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3784,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1014,(R Z5161 u56 56),Z1014,Z1014⟩,⟨(R (R Z1957 u98 98) u104 104),(R Z6785 u104 104),(R (R Z1957 u98 98) u104 104),(R (R Z1957 u98 98) u104 104)⟩,Z2800⟩,⟨⟨Z482,Z4288,Z482,Z482⟩,⟨Z1181,(R Z5484 u56 56),Z1181,Z1181⟩,⟨(R u44 (R u36 Z2240 36) 44),(R (R (R Z7129 u34 34) u98 98) u104 104),(R u44 (R u36 Z2240 36) 44),(R u44 (R u36 Z2240 36) 44)⟩,(R u57 Z2954 57)⟩,⟨⟨Z684,(R (R Z4733 u8 8) u72 72),Z684,Z684⟩,⟨(R u91 Z1390 91),Z6028,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u44 Z2440 44),(R (R Z7528 u34 34) u98 98),(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3240⟩,⟨⟨(R Z825 u72 72),(R (R Z4889 u8 8) u72 72),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1606,Z6458,Z1606,Z1606⟩,⟨Z2641,(R Z7812 u104 104),Z2641,Z2641⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3835,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1035,Z5278,Z1035,Z1035⟩,⟨(R u101 Z1999 101),(R Z6858 u104 104),(R u101 Z1999 101),(R u101 Z1999 101)⟩,Z2839⟩,⟨⟨Z511,Z4444,Z511,Z511⟩,⟨(R Z1222 u8 8),Z5601,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u101 (R u77 Z2322 77) 101),(R Z7207 u104 104),(R u101 (R u77 Z2322 77) 101),(R u101 (R u77 Z2322 77) 101)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z712,(R (R Z4777 u8 8) u72 72),Z712,Z712⟩,⟨(R u91 Z1428 91),Z6081,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2464,(R Z7652 u104 104),Z2464,Z2464⟩,Z3271⟩,⟨⟨Z899,Z4959,Z899,Z899⟩,⟨(R Z1654 u94 94),(R (R Z6550 u34 34) u98 98),(R Z1654 u94 94),(R Z1654 u94 94)⟩,Z2677,Z3491⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),(R (R Z3976 u8 8) u72 72),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u85 (R Z1094 u69 69) 85),(R Z5399 u56 56),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨Z2162,Z6954,Z2162,Z2162⟩,Z2892⟩,⟨⟨(R u44 Z583 44),Z4548,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R Z1251 u72 72),(R Z5798 u56 56),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2379,(R Z7271 u104 104),Z2379,Z2379⟩,(R u121 Z3132 121)⟩,⟨⟨Z757,(R (R Z4810 u8 8) u72 72),Z757,Z757⟩,⟨(R u30 Z1509 30),Z6134,(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨Z2541,(R (R (R Z7746 u34 34) u98 98) u104 104),Z2541,Z2541⟩,Z3299⟩,⟨⟨Z923,(R Z5069 u56 56),Z923,Z923⟩,⟨(R Z1815 u100 100),Z6582,(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u37 Z2706 37),Z3577⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31978 ok31978)
