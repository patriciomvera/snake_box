import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1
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
private def s31940 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277089) (lf 57349) (lf 57349)) (node (lf 88255274414894044227608580) (lf 1135017067461705752) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 141300197728433) (lf 999920075568562268) (lf 141300197728433) (lf 141300197728433)) (node (lf 131407143297191) (lf 8781587024572645507120) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 900812294652502148) (lf 3162463) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 33538393350157) (lf 8265105209906579554348) (lf 33538393350157) (lf 33538393350157)) (node (lf 5436465223) (lf 8781650052977196253192) (lf 5436465223) (lf 5436465223)) (lf 1657395039200722992)) (node (node (lf 828750302635278472) (lf 1008911878976176192) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 93091568025198314593337380) (lf 9150666047623862812768) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8120885273) (lf 140746884644876) (lf 8120885273) (lf 8120885273)) (lf 17114833147)) (node (node (lf 52228882915343) (lf 13423345728) (lf 52228882915343) (lf 52228882915343)) (node (lf 35738221977629) (lf 891811142845382682) (lf 35738221977629) (lf 35738221977629)) (node (lf 6510338141) (lf 122056126218266) (lf 6510338141) (lf 6510338141)) (lf 116061638510497148122693696))) (node (node (node (lf 1335431) (lf 3359023) (lf 1335431) (lf 1335431)) (node (lf 11342766215) (lf 7084324429206577840156) (lf 11342766215) (lf 11342766215)) (node (lf 15369674885) (lf 7305541231908302716936) (lf 15369674885) (lf 15369674885)) (node (lf 1117024664420122824) (lf 114361826410556) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 43433863667727) (lf 3482023) (lf 43433863667727) (lf 43433863667727)) (node (lf 4228243471) (lf 7084387492795500675124) (lf 4228243471) (lf 4228243471)) (node (lf 13893165199) (lf 7674539165976971395084) (lf 13893165199) (lf 13893165199)) (lf 2023669)) (node (node (lf 8043618172539944263818) (lf 13423018008) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1564851) (lf 1112485874110955528) (lf 1564851) (lf 1564851)) (node (lf 14832853147) (lf 7305649321597894688782) (lf 14832853147) (lf 14832853147)) (lf 141304224768221)) (node (node (lf 122608365592719) (lf 123159664394326) (lf 122608365592719) (lf 122608365592719)) (node (lf 103916399599773) (lf 12013797408) (lf 103916399599773) (lf 103916399599773)) (node (lf 8657838161) (lf 7674737335355692335136) (lf 8657838161) (lf 8657838161)) (lf 9482770506747171700928))) (node (node (node (lf 1155205) (lf 3522875) (lf 1155205) (lf 1155205)) (node (lf 97318121824393) (lf 1117002669354844190) (lf 97318121824393) (lf 97318121824393)) (node (lf 1646791) (lf 6936696422425988169736) (lf 1646791) (lf 1646791)) (node (lf 69826572574823) (lf 9445723866517553774662) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1946361875) (lf 3309953) (lf 1946361875) (lf 1946361875)) (node (lf 1450033) (lf 1008916280579457088) (lf 1450033) (lf 1450033)) (node (lf 1008921229322191048) (lf 8191093036038052151308) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 8121131061)) (node (node (lf 6241394717) (lf 123155906297886) (lf 6241394717) (lf 6241394717)) (node (lf 3825541145) (lf 1112485874379390988) (lf 3825541145) (lf 3825541145)) (node (lf 123709890928797) (lf 120955809267726) (lf 123709890928797) (lf 123709890928797)) (lf 141304358985967)) (node (node (lf 53330676293661) (lf 7084252369413516525592) (lf 53330676293661) (lf 53330676293661)) (node (lf 4362592287) (lf 12013928496) (lf 4362592287) (lf 4362592287)) (node (lf 1153045214564941984) (lf 8117360116132747804708) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3260681))) (node (node (node (lf 13356032135) (lf 3260747) (lf 13356032135) (lf 13356032135)) (node (lf 3959791651) (lf 6862999537914772619308) (lf 3959791651) (lf 3959791651)) (node (lf 1794253) (lf 8117414143935113560072) (lf 1794253) (lf 1794253)) (node (lf 131407411994799) (lf 8781650099156684619868) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 10671546515) (lf 16644137080) (lf 10671546515) (lf 10671546515)) (node (lf 8855301943827497320616) (lf 1144031966519083094) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 1761367) (lf 8191246158425383026700) (lf 1761367) (lf 1761367)) (lf 974935)) (node (node (lf 121508719763613) (lf 102266258800686) (lf 121508719763613) (lf 121508719763613)) (node (lf 138001528627387) (lf 806229005224329230) (lf 138001528627387) (lf 138001528627387)) (node (lf 105785658228184424664186958) (lf 8781442897289941483546) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 70927023841377)) (node (node (lf 8265006124671624773784) (lf 9150359763266782461976) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 35738356162593) (lf 936857586157355078) (lf 35738356162593) (lf 35738356162593)) (node (lf 195720855199780) (lf 8781641061171104284708) (lf 195720855199780) (lf 195720855199780)) (lf 3195157)))) (node (node (node (node (lf 286727) (lf 3227941) (lf 286727) (lf 286727)) (node (lf 125905424130181) (lf 9150539907251877609496) (lf 125905424130181) (lf 125905424130181)) (node (lf 141300197695649) (lf 14899634270) (lf 141300197695649) (lf 141300197695649)) (node (lf 15504023753) (lf 8781641067768174051376) (lf 15504023753) (lf 15504023753))) (node (node (lf 1155085) (lf 3318163) (lf 1155085) (lf 1155085)) (node (lf 103915728511117) (lf 9371954890327439704108) (lf 103915728511117) (lf 103915728511117)) (node (lf 6375989319) (lf 9445804897225986129928) (lf 6375989319) (lf 6375989319)) (lf 16175194321)) (node (node (lf 32437673615379) (lf 1135030260728823904) (lf 32437673615379) (lf 32437673615379)) (node (lf 9002857885867424759972) (lf 9372063005305799114848) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8120967193) (lf 6936669404126758780942) (lf 8120967193) (lf 8120967193)) (lf 17114816747)) (node (node (lf 105014166282395) (lf 136352327729216) (lf 105014166282395) (lf 105014166282395)) (node (lf 68723839311901) (lf 1112511164086730778) (lf 68723839311901) (lf 68723839311901)) (node (lf 6510338129) (lf 140747824168986) (lf 6510338129) (lf 6510338129)) (lf 141304358969585))) (node (node (node (lf 729663413244969092) (lf 3309873) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 11745419399) (lf 900818891990007836) (lf 11745419399) (lf 11745419399)) (node (lf 125358554284164) (lf 5903597689503081414664) (lf 125358554284164) (lf 125358554284164)) (node (lf 1117024664419893416) (lf 9445723861019995635772) (lf 1117024664419893416) (lf 1117024664419893416))) (node (node (lf 9961593105864873598982) (lf 3408249) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 97318524477583) (lf 9298023803242437673012) (lf 97318524477583) (lf 97318524477583)) (node (lf 8781650092566125265038) (lf 6051252709085342334988) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 2007219)) (node (node (lf 2214830107) (lf 125354526933016) (lf 2214830107) (lf 2214830107)) (node (lf 1564823) (lf 1112510063367127048) (lf 1564823) (lf 1564823)) (node (lf 14698569883) (lf 9445471634152094990350) (lf 14698569883) (lf 14698569883)) (lf 139104664395965)) (node (node (lf 8191210140627843104910) (lf 136354475212896) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 106115557073053) (lf 846775147242684452) (lf 106115557073053) (lf 106115557073053)) (node (lf 123710025212113) (lf 8191291205416773091360) (lf 123710025212113) (lf 123710025212113)) (lf 9482761497348356702400))) (node (node (node (lf 4764803079) (lf 3408193) (lf 4764803079) (lf 4764803079)) (node (lf 97318121808009) (lf 8855211866882985787432) (lf 97318121808009) (lf 97318121808009)) (node (lf 13490512009) (lf 87970057289736) (lf 13490512009) (lf 13490512009)) (node (lf 69826438291503) (lf 130855172161606) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10182981046451145162756) (lf 10604339230) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 62125695688745) (lf 9150593972437638709312) (lf 62125695688745) (lf 62125695688745)) (node (lf 1080987069898653896) (lf 7305703363693911605260) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 16712114405)) (node (node (lf 4093878285) (lf 105564391079976) (lf 4093878285) (lf 4093878285)) (node (lf 16711622837) (lf 990890333708189708) (lf 16711622837) (lf 16711622837)) (node (lf 139103053652125) (lf 140747018862606) (lf 139103053652125) (lf 139103053652125)) (lf 141304358756543)) (node (node (lf 10625756967207516225564) (lf 6346391613663047041048) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 8523341855) (lf 1112519961656279088) (lf 8523341855) (lf 8523341855)) (node (lf 6913040483) (lf 103365099356196) (lf 6913040483) (lf 6913040483)) (lf 3195149))) (node (node (node (lf 9740061028098481635332) (lf 3211601) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1342130966965370924) (lf 8855247897879028072492) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 1925327) (lf 8117459179931387346952) (lf 1925327) (lf 1925327)) (node (lf 140203773255855) (lf 9445804943405474496604) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 14429642887) (lf 109961364463640) (lf 14429642887) (lf 14429642887)) (node (lf 1080969475564863656) (lf 1144037464077221984) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 122609976631495) (lf 8117504218126684389388) (lf 122609976631495) (lf 122609976631495)) (lf 2023639)) (node (node (lf 990895282853224602) (lf 131953073193006) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 9224227824150620029082) (lf 1112479277443743758) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 140202833862871) (lf 8781496940485470027802) (lf 140202833862871) (lf 140202833862871)) (lf 70927023808577)) (node (node (lf 1335331) (lf 8264925054926368129048) (lf 1335331) (lf 1335331)) (node (lf 70922862469153) (lf 13288128563) (lf 70922862469153) (lf 70922862469153)) (node (lf 2007269) (lf 9445804912619148918820) (lf 2007269) (lf 2007269)) (lf 3326229)))) (node (node (node (node (lf 548899) (lf 3424553) (lf 548899) (lf 548899)) (node (lf 8412526037914533249156) (lf 8855446045267516456984) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 9445602264933595480224) (lf 15973376110) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 16711999657) (lf 9445732861622180626480) (lf 16711999657) (lf 16711999657))) (node (node (lf 1206988891270258692) (lf 3408231) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 103365905588364) (lf 963880283097710638) (lf 103365905588364) (lf 103365905588364)) (node (lf 6375989263) (lf 7674485122781442850828) (lf 6375989263) (lf 6375989263)) (lf 132507191877809)) (node (node (lf 10404369013426501156891) (lf 85772107743256) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 516153) (lf 9372081028500401651824) (lf 516153) (lf 516153)) (node (lf 1794139) (lf 9445426598155821203470) (lf 1794139) (lf 1794139)) (lf 16846119099)) (node (node (lf 105014166282383) (lf 14362935382) (lf 105014166282383) (lf 105014166282383)) (node (lf 68723570745373) (lf 1112519960179884058) (lf 68723570745373) (lf 68723570745373)) (node (lf 53332689952801) (lf 9445471644047699640352) (lf 53332689952801) (lf 53332689952801)) (lf 141304358772929))) (node (node (node (lf 2483101701) (lf 3522869) (lf 2483101701) (lf 2483101701)) (node (lf 26940786647049) (lf 9372026939125384740892) (lf 26940786647049) (lf 26940786647049)) (node (lf 12027664488512300269574) (lf 78074452492296) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1007723) (lf 8117504250012521594950) (lf 1007723) (lf 1007723))) (node (node (lf 927837190347636870) (lf 3375485) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 131403519221903) (lf 8265105214304626065460) (lf 131403519221903) (lf 131403519221903)) (node (lf 184725470322766) (lf 8117288045344570212364) (lf 184725470322766) (lf 184725470322766)) (lf 2056371)) (node (node (lf 1946378253) (lf 86871887822876) (lf 1946378253) (lf 1946378253)) (node (lf 2023575) (lf 12013600776) (lf 2023575) (lf 2023575)) (node (lf 12839366271999406669852) (lf 9445525677347623534606) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 1139548161054572732)) (node (node (lf 18144022470681) (lf 138554572243056) (lf 18144022470681) (lf 18144022470681)) (node (lf 139100905906333) (lf 12013830180) (lf 139100905906333) (lf 139100905906333)) (node (lf 123710025113761) (lf 8191345248612301635616) (lf 123710025113761) (lf 123710025113761)) (lf 3260675))) (node (node (node (lf 9597689991) (lf 3162439) (lf 9597689991) (lf 9597689991)) (node (lf 11342749833) (lf 1144024267790204968) (lf 11342749833) (lf 11342749833)) (node (lf 14027399305) (lf 8191093033839028895752) (lf 14027399305) (lf 14027399305)) (node (lf 132507192090855) (lf 8781641085360360095824) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 10182981059645553180676) (lf 12483387450) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 62126769446953) (lf 9298239982621621616704) (lf 62126769446953) (lf 62126769446953)) (node (lf 14698602707) (lf 96766418878476) (lf 14698602707) (lf 14698602707)) (lf 16980549845)) (node (node (lf 88521223397517) (lf 95669054717996) (lf 88521223397517) (lf 88521223397517)) (node (lf 12416524441) (lf 12013633548) (lf 12416524441) (lf 12416524441)) (node (lf 9298167940976811278492) (lf 8117306067439661121562) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 9445881521099734106334)) (node (node (lf 123705863954589) (lf 8264852997332330070040) (lf 123705863954589) (lf 123705863954589)) (node (lf 17114341567) (lf 891816092325429308) (lf 17114341567) (lf 17114341567)) (node (lf 15369789603) (lf 108862657576996) (lf 15369789603) (lf 15369789603)) (lf 3326221))) (node (node (node (lf 1188972293469052932) (lf 3342673) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 3288703013) (lf 9150449846254446313516) (lf 3288703013) (lf 3288703013)) (node (lf 1925259) (lf 8191291192222633558024) (lf 1925259) (lf 1925259)) (lf 9372026984762365821102)) (node (node (lf 204809) (lf 1134992877333479452) (lf 204809) (lf 204809)) (node (lf 417811) (lf 9150548947436481200212) (lf 417811) (lf 417811)) (node (lf 1108003719927611542) (lf 9445669791436188024844) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 13872528070710259515448)) (node (node (lf 1302559) (lf 102266661453876) (lf 1302559) (lf 1302559)) (node (lf 35738222026805) (lf 999897533097164814) (lf 35738222026805) (lf 35738222026805)) (node (lf 140202699579551) (lf 8117504225823265783834) (lf 140202699579551) (lf 140202699579551)) (lf 70926889590897)) (node (node (lf 15235063971) (lf 900822190256504856) (lf 15235063971) (lf 15235063971)) (node (lf 96718788228421268019740704) (lf 1071965574978715718) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 61029808365639) (lf 7674737344151785357360) (lf 61029808365639) (lf 61029808365639)) (lf 3277083)))) (node (node (node (node (lf 1204357) (lf 3244331) (lf 1204357) (lf 1204357)) (node (lf 3154452519) (lf 9150666008041444212760) (lf 3154452519) (lf 3154452519)) (node (lf 14295867593) (lf 1153057310265835630) (lf 14295867593) (lf 14295867593)) (node (lf 16175112361) (lf 8117459208518689669180) (lf 16175112361) (lf 16175112361))) (node (node (lf 918828891447050372) (lf 3309935) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 3288719375) (lf 8855446057362144362542) (lf 3288719375) (lf 3288719375)) (node (lf 16040730831) (lf 5903651734897633214476) (lf 16040730831) (lf 16040730831)) (lf 141303419117745)) (node (node (lf 120407194837147) (lf 95667712540696) (lf 120407194837147) (lf 120407194837147)) (node (lf 1564857) (lf 806229004821676040) (lf 1564857) (lf 1564857)) (node (lf 6376087579) (lf 7305631307199385174030) (lf 6376087579) (lf 6376087579)) (lf 70926889361469)) (node (node (lf 105014032031887) (lf 16107765872) (lf 105014032031887) (lf 105014032031887)) (node (lf 106115557187741) (lf 990890335050367008) (lf 106115557187741) (lf 106115557187741)) (node (lf 6510321697) (lf 96767761055776) (lf 6510321697) (lf 6510321697)) (lf 141304224555201))) (node (node (node (lf 9463472261) (lf 3522871) (lf 9463472261) (lf 9463472261)) (node (lf 10920724719606218145800) (lf 7896017198347805163550) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1035941177416278150) (lf 84671522357256) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1957999) (lf 9445669823322025230406) (lf 1957999) (lf 1957999))) (node (node (lf 221203) (lf 3359103) (lf 221203) (lf 221203)) (node (lf 1071961176731410598) (lf 9298023806540972556346) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 123709085573321) (lf 6936714439023520940044) (lf 123709085573321) (lf 123709085573321)) (lf 9224480056518695862450)) (node (node (lf 51129237069837) (lf 95668115193886) (lf 51129237069837) (lf 51129237069837)) (node (lf 8120639541) (lf 1153019920025387016) (lf 8120639541) (lf 8120639541)) (node (lf 123709890978005) (lf 108861181181966) (lf 123709890978005) (lf 123709890978005)) (lf 115457138711704186634747998)) (node (node (lf 53328528793625) (lf 5829873772398985314328) (lf 53328528793625) (lf 53328528793625)) (node (lf 9298023808194401632412) (lf 1112497971423395888) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 141302345474209) (lf 9445732852826087604256) (lf 141302345474209) (lf 141302345474209)) (lf 3383707))) (node (node (node (lf 10134610055) (lf 3342663) (lf 10134610055) (lf 10134610055)) (node (lf 12416524425) (lf 9371954888128416448552) (lf 12416524425) (lf 12416524425)) (node (lf 876611) (lf 8117360100739585015816) (lf 876611) (lf 876611)) (node (lf 132507192058031) (lf 9445732879214366670928) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10268893331) (lf 14228217940) (lf 10268893331) (lf 10268893331)) (node (lf 132503030849705) (lf 1080980472224153684) (lf 132503030849705) (lf 132503030849705)) (node (lf 761941) (lf 103363488743436) (lf 761941) (lf 761941)) (lf 16443416757)) (node (node (lf 121506572230797) (lf 123156845821996) (lf 121506572230797) (lf 121506572230797)) (node (lf 4094124059) (lf 1071955127001006092) (lf 4094124059) (lf 4094124059)) (node (lf 69825498701911) (lf 7674638252865355120666) (lf 69825498701911) (lf 69825498701911)) (lf 9408965512754617893054)) (node (node (lf 123708011454621) (lf 6641602569237720039448) (lf 123708011454621) (lf 123708011454621)) (node (lf 12819226783) (lf 12617932860) (lf 12819226783) (lf 12819226783)) (node (lf 1876069) (lf 114360215797796) (lf 1876069) (lf 1876069)) (lf 3260687))) (node (node (node (lf 900803497552822404) (lf 3195229) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 3020201997) (lf 1008916279237279788) (lf 3020201997) (lf 3020201997)) (node (lf 14027432077) (lf 8191345235418162102280) (lf 14027432077) (lf 14027432077)) (lf 70926084202577)) (node (node (lf 828750302635278472) (lf 1134993976845107230) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1466515) (lf 9150593984532266614870) (lf 1466515) (lf 1466515)) (node (lf 8120885333) (lf 122055186694156) (lf 8120885333) (lf 8120885333)) (lf 2056315)) (node (node (lf 34636831121423) (lf 138550545711156) (lf 34636831121423) (lf 34636831121423)) (node (lf 68723570860085) (lf 1153019920428040206) (lf 68723570860085) (lf 68723570860085)) (node (lf 9371954918371161129118) (lf 9445669799132769419290) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 70926621089889)) (node (node (lf 88253503491431971867082756) (lf 963880281621315608) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 141300197744817) (lf 13960110160) (lf 141300197744817) (lf 141300197744817)) (node (lf 15504007367) (lf 8781541988576371720240) (lf 15504007367) (lf 15504007367)) (lf 3440927))))) (node (node (node (node (node (lf 155653) (lf 3326241) (lf 155653) (lf 155653)) (node (lf 95119098552483) (lf 7896161310237346398232) (lf 95119098552483) (lf 95119098552483)) (node (lf 141300197728417) (lf 14765416540) (lf 141300197728417) (lf 141300197728417)) (node (lf 9076870067985174806694) (lf 9445669811227397324848) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1155211) (lf 3211615) (lf 1155211) (lf 1155211)) (node (lf 33538124849165) (lf 8855401020266358947884) (lf 33538124849165) (lf 33538124849165)) (node (lf 6376005711) (lf 9445732839631948070920) (lf 6376005711) (lf 6376005711)) (lf 1657386792661942320)) (node (node (lf 101165808427144) (lf 1080969473014235200) (lf 101165808427144) (lf 101165808427144)) (node (lf 103916265447589) (lf 9298240000213807661152) (lf 103916265447589) (lf 103916265447589)) (node (lf 8120967253) (lf 9445804899425009385484) (lf 8120967253) (lf 8120967253)) (lf 16980599019)) (node (node (lf 86441664369572614550798358) (lf 116561118134336) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 68723839311925) (lf 1112497969947000858) (lf 68723839311925) (lf 68723839311925)) (node (lf 53332690051153) (lf 8781650062872800903194) (lf 53332690051153) (lf 53332690051153)) (lf 141304359002353))) (node (node (node (lf 1204363) (lf 3178801) (lf 1204363) (lf 1204363)) (node (lf 15503532199) (lf 900814493943431196) (lf 15503532199) (lf 15503532199)) (node (lf 125358554317000) (lf 7674476113383164837896) (lf 125358554317000) (lf 125358554317000)) (node (lf 1117024664420122792) (lf 8191345264005464424508) (lf 1117024664420122792) (lf 1117024664420122792))) (node (node (lf 1216014782356905990) (lf 3539313) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 7449468943) (lf 8264979113515059462196) (lf 7449468943) (lf 7449468943)) (node (lf 16040845519) (lf 8117261023746805940236) (lf 16040845519) (lf 16040845519)) (lf 2056437)) (node (node (lf 8043618171440365453450) (lf 116558433779736) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1466535) (lf 846775145363636232) (lf 1466535) (lf 1466535)) (node (lf 14967070931) (lf 8117306060842591354894) (lf 14967070931) (lf 14967070931)) (lf 139105067049149)) (node (node (lf 7010483411371519295630) (lf 131955757547606) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 139100906021037) (lf 10738393120) (lf 139100906021037) (lf 139100906021037)) (node (lf 6510223393) (lf 108862389141536) (lf 6510223393) (lf 6510223393)) (lf 9482770506747171569856))) (node (node (node (lf 1351813) (lf 3277117) (lf 1351813) (lf 1351813)) (node (lf 11879653543) (lf 8486466131094915432478) (lf 11879653543) (lf 11879653543)) (node (lf 13490512009) (lf 7305631303900850290696) (lf 13490512009) (lf 13490512009)) (node (lf 62129856897071) (lf 122059079008326) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 3556974611) (lf 1138755) (lf 3556974611) (lf 3556974611)) (node (lf 26941189365801) (lf 1117002671636545600) (lf 26941189365801) (lf 26941189365801)) (node (lf 1080978823360118984) (lf 90169349013516) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 8389566517)) (node (node (lf 33537319477261) (lf 139648580960286) (lf 33537319477261) (lf 33537319477261)) (node (lf 12953526453) (lf 891811141905858572) (lf 12953526453) (lf 12953526453)) (node (lf 123709890863261) (lf 122055320911886) (lf 123709890863261) (lf 123709890863261)) (lf 141304358985951)) (node (node (lf 53330676293657) (lf 900805697581842456) (lf 53330676293657) (lf 53330676293657)) (node (lf 8523358271) (lf 11812134960) (lf 8523358271) (lf 8523358271)) (node (lf 9445746397716005126304) (lf 8191147092427720228900) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3293449))) (node (node (node (lf 7305658333200028598407) (lf 3293515) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7181131823) (lf 7084360466799689891884) (lf 7181131823) (lf 7181131823)) (node (lf 1925325) (lf 103363220307976) (lf 1925325) (lf 1925325)) (node (lf 140203773485231) (lf 9445732885811436437596) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 14429642899) (lf 16912572540) (lf 14429642899) (lf 14429642899)) (node (lf 1080961229026328744) (lf 1080987069293920352) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 5839151175) (lf 108861046964236) (lf 5839151175) (lf 5839151175)) (lf 2040055)) (node (node (lf 121508719730829) (lf 105564793733166) (lf 121508719730829) (lf 121508719730829)) (node (lf 138001394393243) (lf 1112473779885522958) (lf 138001394393243) (lf 138001394393243)) (node (lf 105784551419033653416149022) (lf 9445525683944693301274) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 70927023841345)) (node (node (lf 1008911880453079196) (lf 9297933715856727310360) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 35738221944865) (lf 1112503470458011718) (lf 35738221944865) (lf 35738221944865)) (node (lf 1876195) (lf 122056797306916) (lf 1876195) (lf 1876195)) (lf 3227925)))) (node (node (node (node (lf 548871) (lf 3260709) (lf 548871) (lf 548871)) (node (lf 6641602578041397330052) (lf 8265105198911463276568) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 141300197630113) (lf 16577708126) (lf 141300197630113) (lf 141300197630113)) (node (lf 15504023721) (lf 9445723854422925869104) (lf 15504023721) (lf 15504023721))) (node (node (lf 147336437276676) (lf 3342687) (lf 147336437276676) (lf 147336437276676)) (node (lf 103915460010125) (lf 9298276000423524368428) (lf 103915460010125) (lf 103915460010125)) (node (lf 7449731143) (lf 6051171644292049518604) (lf 7449731143) (lf 7449731143)) (lf 16175194289)) (node (node (lf 50031738740763) (lf 1117024658312331376) (lf 50031738740763) (lf 50031738740763)) (node (lf 1098981675520925874) (lf 9372081019704308629600) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 1549291054145634328) (lf 7305604285601620901902) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 17114816731)) (node (node (lf 122606352326811) (lf 138551351017536) (lf 122606352326811) (lf 122606352326811)) (node (lf 33538661785629) (lf 12013748250) (lf 33538661785629) (lf 33538661785629)) (node (lf 8657838175) (lf 7305649331493499338784) (lf 8657838175) (lf 8657838175)) (lf 141304358969569))) (node (node (node (lf 1089541) (lf 3375413) (lf 1089541) (lf 1089541)) (node (lf 15503581351) (lf 8265006121918684200988) (lf 15503581351) (lf 15503581351)) (node (lf 125358554316932) (lf 6051171642093026263048) (lf 125358554316932) (lf 125358554316932)) (node (lf 1117024664285675688) (lf 122058407919676) (lf 1117024664285675688) (lf 1117024664285675688))) (node (node (lf 96217938911367) (lf 3449251) (lf 96217938911367) (lf 96217938911367)) (node (lf 131403519221927) (lf 963880283500363828) (lf 131403519221927) (lf 131403519221927)) (node (lf 1712209) (lf 6493974566855176880140) (lf 1712209) (lf 1712209)) (lf 2023651)) (node (node (lf 18143888236557) (lf 131951596797976) (lf 18143888236557) (lf 18143888236557)) (node (lf 2023615) (lf 999897532694511624) (lf 2023615) (lf 2023615)) (node (lf 16846119067) (lf 7674638246268285353998) (lf 16846119067) (lf 16846119067)) (lf 1153060609606975708)) (node (node (lf 8191210140627843072142) (lf 138553498501216) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 139101174472877) (lf 891811143516471332) (lf 139101174472877) (lf 139101174472877)) (node (lf 141302345490653) (lf 114359947362336) (lf 141302345490653) (lf 141302345490653)) (lf 3162371))) (node (node (node (lf 1543626759) (lf 3440961) (lf 1543626759) (lf 1543626759)) (node (lf 11879653541) (lf 963880282695057448) (lf 11879653541) (lf 11879653541)) (node (lf 1712329) (lf 8781370829800298774536) (lf 1712329) (lf 1712329)) (node (lf 110621361578709332567638062) (lf 140750776959046) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 10182981059645553180690) (lf 11543863340) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 62126769446959) (lf 9298167925027583557696) (lf 62126769446959) (lf 62126769446959)) (node (lf 14430150867) (lf 7674638245168773726220) (lf 14430150867) (lf 14430150867)) (lf 16712114389)) (node (node (lf 6241361933) (lf 13423149096) (lf 6241361933) (lf 6241361933)) (node (lf 12953526441) (lf 999897532962947084) (lf 12953526441) (lf 12953526441)) (node (lf 9298167940976811344076) (lf 8117288053041151606810) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 140204578824415)) (node (node (lf 10625756967207516225560) (lf 6641539518842936737816) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 12953575611) (lf 1153018270220443696) (lf 12953575611) (lf 12953575611)) (node (lf 7181492323) (lf 8781496945983028166692) (lf 7181492323) (lf 7181492323)) (lf 3244301))) (node (node (node (lf 1188963496369373188) (lf 3244369) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1342130966965354530) (lf 9297969755648862617644) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 1695883) (lf 108860778528776) (lf 1695883) (lf 1695883)) (node (lf 9372026984762366017742) (lf 130856782774366) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1253401) (lf 1134990678310223896) (lf 1253401) (lf 1253401)) (node (lf 434227) (lf 1117024662405972080) (lf 434227) (lf 434227)) (node (lf 122609976533143) (lf 8191291194421656813580) (lf 122609976533143) (lf 122609976533143)) (lf 2039929)) (node (node (lf 8117414157133615939724) (lf 136351119769646) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1126003273486450842) (lf 806241099852414990) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 123710025162911) (lf 7674737332057157451802) (lf 123710025162911) (lf 123710025162911)) (lf 70927023743073)) (node (node (lf 303139) (lf 900818891721572376) (lf 303139) (lf 303139)) (node (lf 96718788228421268288241712) (lf 13289021510) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1876133) (lf 7305757426680649449520) (lf 1876133) (lf 1876133)) (lf 3162395)))) (node (node (node (node (lf 9518817198302440767492) (lf 3457321) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8412526040113556504708) (lf 9150593950447406153752) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 9445602264933327044768) (lf 16577839214) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 15503794345) (lf 130853695766576) (lf 15503794345) (lf 15503794345))) (node (node (lf 112711552966797) (lf 3539303) (lf 112711552966797) (lf 112711552966797)) (node (lf 103365704188044) (lf 1008916279371497518) (lf 103365704188044) (lf 103365704188044)) (node (lf 7449731087) (lf 8190993956846249820172) (lf 7449731087) (lf 7449731087)) (lf 17248952529)) (node (node (lf 10404369013426366930962) (lf 86871619387416) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 466983) (lf 9372081032898448162936) (lf 466983) (lf 466983)) (node (lf 6376104027) (lf 6051252710184853962766) (lf 6376104027) (lf 6376104027)) (lf 9372081034554964132026)) (node (node (lf 122606352326799) (lf 15034024032) (lf 122606352326799) (lf 122606352326799)) (node (lf 95507501207548606221221916) (lf 1153057304628690970) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 70925010329633) (lf 7674638256163890004000) (lf 70925010329633) (lf 70925010329633)) (lf 141304224751857))) (node (node (node (lf 106501) (lf 3359031) (lf 106501) (lf 106501)) (node (lf 31338833158153) (lf 7895981169550786134046) (lf 31338833158153) (lf 31338833158153)) (node (lf 12027736546106338197510) (lf 6051225685288554807304) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040943843) (lf 8191291226307494019142) (lf 16040943843) (lf 16040943843))) (node (node (lf 927837191354310794) (lf 3391869) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 131403384938639) (lf 9298122882434240004148) (lf 131403384938639) (lf 131403384938639)) (node (lf 1513271053890756686) (lf 87970325725196) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 1859795)) (node (node (lf 4093878299) (lf 98966515908636) (lf 4093878299) (lf 4093878299)) (node (lf 9076653869361316282518) (lf 9127780360) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 12839492374438441861148) (lf 7305757407988951777294) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 1153060609204125884)) (node (node (lf 35736342749213) (lf 139654083887216) (lf 35736342749213) (lf 35736342749213)) (node (lf 7084401006900703232156) (lf 11006828580) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 141302345490593) (lf 120957017227296) (lf 141302345490593) (lf 141302345490593)) (lf 3293443))) (node (node (node (lf 10134560903) (lf 3211591) (lf 10134560903) (lf 10134560903)) (node (lf 101716705222793) (lf 8265105207707556298792) (lf 101716705222793) (lf 101716705222793)) (node (lf 745551) (lf 90169080578056) (lf 745551) (lf 745551)) (node (lf 140203907735787) (lf 9445723872015111913552) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 2080579607) (lf 12482797626) (lf 2080579607) (lf 2080579607)) (node (lf 11216124826914795126824) (lf 9372026958916594040896) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 14430134419) (lf 8781442889593360089100) (lf 14430134419) (lf 14430134419)) (lf 16980549813)) (node (node (lf 103914654638235) (lf 98967589650476) (lf 103914654638235) (lf 103914654638235)) (node (lf 16711622809) (lf 9396215820) (lf 16711622809) (lf 16711622809)) (node (lf 9298154428528259072156) (lf 90170288537626) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 9445881521099734106302)) (node (node (lf 123705863954585) (lf 6346436649659320827928) (lf 123705863954585) (lf 123705863954585)) (node (lf 12819325103) (lf 999902483382517820) (lf 12819325103) (lf 12819325103)) (node (lf 15504007331) (lf 9445624768634053771300) (lf 15504007331) (lf 15504007331)) (lf 3162383))) (node (node (node (lf 92919001325703) (lf 3227993) (lf 92919001325703) (lf 92919001325703)) (node (lf 4094042157) (lf 9298023798844391161900) (lf 4094042157) (lf 4094042157)) (node (lf 1053962173398220938) (lf 114358336749576) (lf 1053962173398220938) (lf 1053962173398220938)) (lf 9372026984762097385646)) (node (node (lf 2214797321) (lf 864777999202385950) (lf 2214797321) (lf 2214797321)) (node (lf 1482931) (lf 9371909876321398472788) (lf 1482931) (lf 1482931)) (node (lf 1108007568553853078) (lf 120955675049996) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 17249018101)) (node (node (lf 18144022454287) (lf 105565196386356) (lf 18144022454287) (lf 18144022454287)) (node (lf 35738222026797) (lf 12013649934) (lf 35738222026797) (lf 35738222026797)) (node (lf 9371954918371161194702) (lf 8191291202118238208026) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 70926889590849)) (node (node (lf 1017911383462019235) (lf 7896044216647034552344) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 96718788228420168508112928) (lf 1153057307581481030) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 13208400242012121219142) (lf 8117459201921619902512) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3293467)))) (node (node (node (node (lf 1335429) (lf 3260715) (lf 1335429) (lf 1335429)) (node (lf 6912598055) (lf 7084261378811794538524) (lf 6912598055) (lf 6912598055)) (node (lf 15369674953) (lf 5239505895649074839560) (lf 15369674953) (lf 15369674953)) (node (lf 16711983273) (lf 8191246184813662093372) (lf 16711983273) (lf 16711983273))) (node (node (lf 918828892453707914) (lf 3342703) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 7449485359) (lf 9150593962542034059310) (lf 7449485359) (lf 7449485359)) (node (lf 14027448463) (lf 6051225687487578062860) (lf 14027448463) (lf 14027448463)) (lf 1153054011731607728)) (node (node (lf 102814874558611) (lf 98966247473176) (lf 102814874558611) (lf 102814874558611)) (node (lf 1515687) (lf 806232303356608520) (lf 1515687) (lf 1515687)) (node (lf 14967087323) (lf 8191075022739054264334) (lf 14967087323) (lf 14967087323)) (lf 14020102025499227619388)) (node (node (lf 122606218076303) (lf 16644636792) (lf 122606218076303) (lf 122606218076303)) (node (lf 139101174472891) (lf 1112510064977739808) (lf 139101174472891) (lf 139101174472891)) (node (lf 70925010313297) (lf 9445525687243228184608) (lf 70925010313297) (lf 70925010313297)) (lf 141303956250849))) (node (node (node (lf 11074084997) (lf 3359035) (lf 11074084997) (lf 11074084997)) (node (lf 10920724719606218129416) (lf 8265006123018195828766) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 1035945575462789254) (lf 8781343808202534502408) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 62129856929895) (lf 8191345269503022563398) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 10403111059) (lf 3383707) (lf 10403111059) (lf 10403111059)) (node (lf 1071953480082833550) (lf 1135017069743407162) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 132506252353743) (lf 7305649320498383061004) (lf 132506252353743) (lf 132506252353743)) (lf 2007157)) (node (node (lf 51131384569883) (lf 102265185058846) (lf 51131384569883) (lf 51131384569883)) (node (lf 4362543145) (lf 806222408020246540) (lf 4362543145) (lf 4362543145)) (node (lf 121510733455517) (lf 8117504219226196017166) (lf 121510733455517) (lf 121510733455517)) (lf 115457138711704186634747966)) (node (node (lf 53330676293663) (lf 6346382606463792283672) (lf 53330676293663) (lf 53330676293663)) (node (lf 9298023808193998979228) (lf 1112503468981616688) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 141302345375905) (lf 130852622024736) (lf 141302345375905) (lf 141302345375905)) (lf 3178761))) (node (node (node (lf 11208351879) (lf 3162443) (lf 11208351879) (lf 11208351879)) (node (lf 6789194545579406164104) (lf 9372026945722454507560) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 876635) (lf 8191147077034557440008) (lf 876635) (lf 876635)) (node (lf 140203907735759) (lf 130855843250256) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10671562903) (lf 14362435670) (lf 10671562903) (lf 10671562903)) (node (lf 132504104607919) (lf 1008923977697722454) (lf 132504104607919) (lf 132504104607919)) (node (lf 14832804051) (lf 8781496932788888633356) (lf 14832804051) (lf 14832804051)) (lf 991351)) (node (node (lf 121508719730843) (lf 136350985551916) (lf 121508719730843) (lf 121508719730843)) (node (lf 8254873627) (lf 1071933685114978316) (lf 8254873627) (lf 8254873627)) (node (lf 53332690001951) (lf 8117360110635189665818) (lf 53332690001951) (lf 53332690001951)) (lf 2105473)) (node (node (lf 123708011454617) (lf 900814493674995736) (lf 123708011454617) (lf 123708011454617)) (node (lf 17114325167) (lf 12617441340) (lf 17114325167) (lf 17114325167)) (node (lf 195720855199842) (lf 8781587017975575740452) (lf 195720855199842) (lf 195720855199842)) (lf 3293455))) (node (node (node (lf 900812293645844612) (lf 3244381) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 4094009357) (lf 1117002670294368300) (lf 4094009357) (lf 4094009357)) (node (lf 1810637) (lf 120955406614536) (lf 1810637) (lf 1810637)) (lf 70926084202545)) (node (node (lf 87971199107208) (lf 1144001176099864606) (lf 87971199107208) (lf 87971199107208)) (node (lf 1482805) (lf 9298167937122211463254) (lf 1482805) (lf 1482805)) (node (lf 5839167513) (lf 8781650055176219508748) (lf 5839167513) (lf 5839167513)) (lf 8523849851)) (node (node (lf 52229017165839) (lf 105565599039546) (lf 52229017165839) (lf 52229017165839)) (node (lf 68723570860077) (lf 806232304564568090) (lf 68723570860077) (lf 68723570860077)) (node (lf 9371954918370892693662) (lf 120956614574106) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 70926621089857)) (node (node (lf 88255274414894044227608610) (lf 1008916277895102488) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 141300197744801) (lf 13959618640) (lf 141300197744801) (lf 141300197744801)) (node (lf 16040911047) (lf 8117504237917893689392) (lf 16040911047) (lf 16040911047)) (lf 3178785))))) (node (node (node (node (node (lf 286725) (lf 3178789) (lf 286725) (lf 286725)) (node (lf 125905424130211) (lf 8265096191712208519192) (lf 125905424130211) (lf 125905424130211)) (node (lf 106115288670369) (lf 16577691740) (lf 106115288670369) (lf 106115288670369)) (node (lf 16175128805) (lf 8191345257408394657840) (lf 16175128805) (lf 16175128805))) (node (node (lf 1171595) (lf 3277151) (lf 1171595) (lf 1171595)) (node (lf 103915728511141) (lf 9371909854331165917228) (lf 103915728511141) (lf 103915728511141)) (node (lf 7449747535) (lf 130851011411976) (lf 7449747535) (lf 7449747535)) (lf 13577380161132323012656)) (node (node (lf 1269787) (lf 1116998270033264704) (lf 1269787) (lf 1269787)) (node (lf 134702591025317) (lf 9372026976508780085344) (lf 134702591025317) (lf 134702591025317)) (node (lf 6510256153) (lf 6051225688587089690638) (lf 6510256153) (lf 6510256153)) (lf 16980599003)) (node (node (lf 88521357615255) (lf 123158187999296) (lf 88521357615255) (lf 88521357615255)) (node (lf 35738221912093) (lf 990890334647713818) (lf 35738221912093) (lf 35738221912093)) (node (lf 70925010329693) (lf 9445732849527552720922) (lf 70925010329693) (lf 70925010329693)) (lf 141304359002337))) (node (node (node (lf 1335435) (lf 3211569) (lf 1335435) (lf 1335435)) (node (lf 11745419427) (lf 9297933718055750565916) (lf 11745419427) (lf 11745419427)) (node (lf 116561924391044) (lf 76974940848136) (lf 116561924391044) (lf 116561924391044)) (node (lf 1080990369708572840) (lf 120958896275516) (lf 1080990369708572840) (lf 1080990369708572840))) (node (node (lf 1216014783430647814) (lf 3539315) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 61026049777679) (lf 9297996781644673400884) (lf 61026049777679) (lf 61026049777679)) (node (lf 14966972559) (lf 84671790792716) (lf 14966972559) (lf 14966972559)) (lf 2007267)) (node (node (lf 8043618172539877081226) (lf 117657945423896) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1466519) (lf 891811141637423112) (lf 1466519) (lf 1466519)) (node (lf 16846151899) (lf 8191093037137563779086) (lf 16846151899) (lf 16846151899)) (lf 141304224719069)) (node (node (lf 8191075032088930599054) (lf 139652339056726) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 139100906021021) (lf 16577200160) (lf 139100906021021) (lf 139100906021021)) (node (lf 8657838113) (lf 8781541979780278698016) (lf 8657838113) (lf 8657838113)) (lf 9482770506746634698944))) (node (node (node (lf 1105927) (lf 3350935) (lf 1105927) (lf 1105927)) (node (lf 11342766217) (lf 8855401012569777553438) (lf 11342766217) (lf 11342766217)) (node (lf 14027399367) (lf 7674566185375712411656) (lf 14027399367) (lf 14027399367)) (node (lf 69826572574767) (lf 8781650087062056714310) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 5704687641) (lf 10201686040) (lf 5704687641) (lf 5704687641)) (node (lf 62125695688749) (lf 1135017070146060352) (lf 62125695688749) (lf 62125695688749)) (node (lf 1080987069898670284) (lf 8781388846397831544844) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 7852564533)) (node (node (lf 51129505521677) (lf 95668786282536) (lf 51129505521677) (lf 51129505521677)) (node (lf 12416622761) (lf 936847138179645452) (lf 12416622761) (lf 12416622761)) (node (lf 139103322218653) (lf 8781650056275731136526) (lf 139103322218653) (lf 139103322218653)) (lf 141304358887647)) (node (node (lf 10625612834976808796184) (lf 8264843990133075312664) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 8523341883) (lf 16577331248) (lf 8523341883) (lf 8523341883)) (node (lf 1153045214564843680) (lf 96768029491236) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3326217))) (node (node (node (lf 1122313) (lf 3342667) (lf 1122313) (lf 1122313)) (node (lf 1342104577880981538) (lf 900818893063749676) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 1679499) (lf 8781496930589865377800) (lf 1679499) (lf 1679499)) (node (lf 140203773452463) (lf 130856648556636) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10671546503) (lf 17046790270) (lf 10671546503) (lf 10671546503)) (node (lf 1080969475564880044) (lf 1117015866312949856) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 6376054855) (lf 8781541968785162420236) (lf 6376054855) (lf 6376054855)) (lf 2089207)) (node (node (lf 846764701413228684) (lf 13423198254) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 855787295844221082) (lf 806232303759261710) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 105785658228184424664121374) (lf 7305757414586021543962) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 70927023808625)) (node (node (lf 1008911880453079192) (lf 9371720692151699734552) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 70922862567473) (lf 990900781685899334) (lf 70922862567473) (lf 70922862567473)) (node (lf 15369789605) (lf 130852890460196) (lf 15369789605) (lf 15369789605)) (lf 3277077)))) (node (node (node (node (lf 286739) (lf 3309861) (lf 286739) (lf 286739)) (node (lf 8412526040113757855906) (lf 9150548914451132366872) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 7121298999747529801888) (lf 1071978769118249054) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 16175128777) (lf 122057602613296) (lf 16175128777) (lf 16175128777))) (node (node (lf 147337511018500) (lf 3391845) (lf 147337511018500) (lf 147337511018500)) (node (lf 103365905588388) (lf 9372062976718496792620) (lf 103365905588388) (lf 103365905588388)) (node (lf 5302181903) (lf 6493893502061884063756) (lf 5302181903) (lf 5302181903)) (lf 141303419363537)) (node (node (lf 10404224882845128286226) (lf 1135039056821846128) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1098979476296319140) (lf 9298276037806919712880) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1549304248956272664) (lf 84671925010446) (lf 1549304248956272664) (lf 1549304248956272664)) (lf 17114816699)) (node (node (lf 88521357582479) (lf 139650862661696) (lf 88521357582479) (lf 88521357582479)) (node (lf 68723570810925) (lf 16577151002) (lf 68723570810925) (lf 68723570810925)) (node (lf 6510338081) (lf 7674584212968361459744) (lf 6510338081) (lf 6510338081)) (lf 141304358904033))) (node (node (node (lf 872488965) (lf 3391797) (lf 872488965) (lf 872488965)) (node (lf 8486285992611741450374) (lf 963880281889751068) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1630279) (lf 6936615357632695353352) (lf 1630279) (lf 1630279)) (node (lf 1925227) (lf 130854501072956) (lf 1925227) (lf 1925227))) (node (node (lf 783713206178758790) (lf 3187075) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 105015240155279) (lf 1008916279774150708) (lf 105015240155279) (lf 105015240155279)) (node (lf 1513271053890756686) (lf 6936696424625011425292) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 2023635)) (node (node (lf 33537319477275) (lf 138548666662936) (lf 33537319477275) (lf 33537319477275)) (node (lf 1368215) (lf 1112511162878771208) (lf 1368215) (lf 1368215)) (node (lf 9224371956933029675162) (lf 8191147080333092323342) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 1153060609606975676)) (node (node (lf 8191210140077751713934) (lf 139653010145376) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 139101174472861) (lf 999897534573559844) (lf 139101174472861) (lf 139101174472861)) (node (lf 123710025212065) (lf 8781587015776552484896) (lf 123710025212065) (lf 123710025212065)) (lf 3195139))) (node (node (node (lf 2617368583) (lf 3522881) (lf 2617368583) (lf 2617368583)) (node (lf 101716168319113) (lf 1117002670025932840) (lf 101716168319113) (lf 101716168319113)) (node (lf 14027399305) (lf 7674584199774221926408) (lf 14027399305) (lf 14027399305)) (node (lf 110621361578709332299202606) (lf 8191345275000580702288) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 10182981059645284696068) (lf 11678081070) (lf 10182981059645284696068) (lf 10182981059645284696068)) (node (lf 62125695672361) (lf 9371954901322555981888) (lf 62125695672361) (lf 62125695672361)) (node (lf 14698586323) (lf 8117360102938608271372) (lf 14698586323) (lf 14698586323)) (lf 16712114357)) (node (node (lf 6241624093) (lf 123156577386536) (lf 6241624093) (lf 6241624093)) (node (lf 12953526425) (lf 1112511163147206668) (lf 12953526425) (lf 12953526425)) (node (lf 8265136760400524181660) (lf 87971265249306) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 140204578824383)) (node (node (lf 10625756967207516209176) (lf 7084261376612771282968) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 12953575599) (lf 1153018270221000752) (lf 12953575599) (lf 12953575599)) (node (lf 15504023779) (lf 7674737337554715590692) (lf 15504023779) (lf 15504023779)) (lf 3260685))) (node (node (node (lf 1188972292462395396) (lf 3260753) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 1342130966965370914) (lf 7084387488397454164012) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 1925339) (lf 8781541966586139164680) (lf 1925339) (lf 1925339)) (node (lf 9372026984762366017710) (lf 140752387571806) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 2214797321) (lf 783712106397941788) (lf 2214797321) (lf 2214797321)) (node (lf 483379) (lf 1144046260170244208) (lf 483379) (lf 483379)) (node (lf 1108007568553951430) (lf 114358605185036) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 8658034805)) (node (node (lf 990895282651873420) (lf 138550143057966) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1126004372998078618) (lf 891811142040076302) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 140202833862815) (lf 108861986488346) (lf 140202833862815) (lf 140202833862815)) (lf 70927023743041)) (node (node (lf 319523) (lf 7896017195049270280216) (lf 319523) (lf 319523)) (node (lf 96718788228421268288241696) (lf 13288529990) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16443547813) (lf 103365904662576) (lf 16443547813) (lf 16443547813)) (lf 3195163)))) (node (node (node (node (lf 1106053) (lf 3162411) (lf 1106053) (lf 1106053)) (node (lf 8412526040113757855876) (lf 9298167903037351002136) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 9445602263833815416992) (lf 17181335680) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 16712081637) (lf 140749300564016) (lf 16712081637) (lf 16712081637))) (node (node (lf 774704907278172292) (lf 3260783) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 846773498580074636) (lf 1080973873409556526) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14027448519) (lf 78074720927756) (lf 14027448519) (lf 14027448519)) (lf 17248952497)) (node (node (lf 87421711769747) (lf 92369177608216) (lf 87421711769747) (lf 87421711769747)) (node (lf 93696104730989123072213014) (lf 806221308240166920) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 8255152219) (lf 6493974567954688507918) (lf 8255152219) (lf 8255152219)) (lf 2072701)) (node (node (lf 122608365609119) (lf 15302459492) (lf 122608365609119) (lf 122608365609119)) (node (lf 106115557187765) (lf 806234503990509600) (lf 106115557187765) (lf 106115557187765)) (node (lf 6510321745) (lf 8117360113933724549152) (lf 6510321745) (lf 6510321745)) (lf 141304224751841))) (node (node (node (lf 2483134469) (lf 3408183) (lf 2483134469) (lf 2483134469)) (node (lf 10920724719606218145828) (lf 8264916051025648255006) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1035945575865450695) (lf 7674539163777948139528) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 16846282987) (lf 114362497499206) (lf 16846282987) (lf 16846282987))) (node (node (lf 7600842271574514024582) (lf 3416479) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 131404458745999) (lf 9298167918430513791028) (lf 131404458745999) (lf 131404458745999)) (node (lf 1513271053890756686) (lf 8781370831999322030092) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 1859763)) (node (node (lf 6241361947) (lf 105563585773596) (lf 6241361947) (lf 6241361947)) (node (lf 4362543157) (lf 16577003528) (lf 4362543157) (lf 4362543157)) (node (lf 12839492372788973043740) (lf 103363622961166) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 2089087)) (node (node (lf 53328528793629) (lf 139654620758136) (lf 53328528793629) (lf 53328528793629)) (node (lf 9298023808194401697964) (lf 16577232932) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 141302345474257) (lf 9445723845626832846880) (lf 141302345474257) (lf 141302345474257)) (lf 3318163))) (node (node (node (lf 11208302727) (lf 3227975) (lf 11208302727) (lf 11208302727)) (node (lf 12416589993) (lf 9150593959243499175976) (lf 12416589993) (lf 12416589993)) (node (lf 876623) (lf 8781388844198808289288) (lf 876623) (lf 876623)) (node (lf 132507192090799) (lf 122059750096976) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 5838675991) (lf 12886040640) (lf 5838675991) (lf 5838675991)) (node (lf 11216124835161333678124) (lf 9298276011418640646208) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 981902380739747986) (lf 9445525676248111906828) (lf 981902380739747986) (lf 981902380739747986)) (lf 16443547861)) (node (node (lf 121506840682651) (lf 13423181868) (lf 121506840682651) (lf 121506840682651)) (node (lf 9150449853405299277976) (lf 16577036300) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 9298167940976408625308) (lf 6936768489915630878746) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 9445881521099733975230)) (node (node (lf 106113677893785) (lf 900812294651707416) (lf 106113677893785) (lf 106113677893785)) (node (lf 12819325087) (lf 1112511166368432188) (lf 12819325087) (lf 12819325087)) (node (lf 15772442787) (lf 8117504231320823922724) (lf 15772442787) (lf 15772442787)) (lf 3211535))) (node (node (node (lf 92919001325701) (lf 3277145) (lf 92919001325701) (lf 92919001325701)) (node (lf 3288702989) (lf 9371810775139363586092) (lf 3288702989) (lf 3288702989)) (node (lf 1712333) (lf 8781587002582412951560) (lf 1712333) (lf 1712333)) (lf 9372022478413690945710)) (node (node (lf 88520954929289) (lf 1008893187278503966) (lf 88520954929289) (lf 88520954929289)) (node (lf 1532083) (lf 9150593983432754987092) (lf 1532083) (lf 1532083)) (node (lf 9076798001593970114710) (lf 8781641047976964751372) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 17249018041)) (node (node (lf 52229017165851) (lf 13423247412) (lf 52229017165851) (lf 52229017165851)) (node (lf 68723839311931) (lf 16577052686) (lf 68723839311931) (lf 68723839311931)) (node (lf 8265145767599913156766) (lf 114359544709146) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 70926889525345)) (node (node (lf 1351717) (lf 7896071238244798824472) (lf 1351717) (lf 1351717)) (node (lf 106115691421873) (lf 999913478498795600) (lf 106115691421873) (lf 106115691421873)) (node (lf 13208400242012121219110) (lf 8191246178216592326704) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3326235)))) (node (node (node (node (lf 1138823) (lf 3309867) (lf 1138823) (lf 1138823)) (node (lf 11342766243) (lf 8264852999531353325596) (lf 11342766243) (lf 11342766243)) (node (lf 15369674957) (lf 6051162634893771505672) (lf 15369674957) (lf 15369674957)) (node (lf 16712081609) (lf 108864268189756) (lf 16712081609) (lf 16712081609))) (node (node (lf 7527046286980775231620) (lf 3375473) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 61026184060943) (lf 9298167915131978907694) (lf 61026184060943) (lf 61026184060943)) (node (lf 14966972615) (lf 6493947545257412608012) (lf 14966972615) (lf 14966972615)) (lf 958563)) (node (node (lf 6862900449933387776138) (lf 102264782405656) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1515671) (lf 806234502379896840) (lf 1515671) (lf 1515671)) (node (lf 14832853203) (lf 87970459942926) (lf 14832853203) (lf 14832853203)) (lf 114852675792889672658288700)) (node (node (lf 122608365592731) (lf 16913072252) (lf 122608365592731) (lf 122608365592731)) (node (lf 103916399665325) (lf 999897534305124384) (lf 103916399665325) (lf 103916399665325)) (node (lf 53332555735073) (lf 7305757417884556427296) (lf 53332555735073) (lf 53332555735073)) (lf 141303956119745))) (node (node (node (lf 1122437) (lf 3391803) (lf 1122437) (lf 1122437)) (node (lf 97318121824421) (lf 963880282023968798) (lf 97318121824421) (lf 97318121824421)) (node (lf 1035945575865442438) (lf 6051252706886319079432) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 69826572574827) (lf 120959567364166) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 14161240211) (lf 3408255) (lf 14161240211) (lf 14161240211)) (node (lf 1071961176731410574) (lf 9298167921729048674362) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 132506252353737) (lf 7674584201973245181964) (lf 132506252353737) (lf 132506252353737)) (lf 8389599349)) (node (node (lf 2214830093) (lf 105563719991326) (lf 2214830093) (lf 2214830093)) (node (lf 4362543129) (lf 806229005090111500) (lf 4362543129) (lf 4362543129)) (node (lf 123709890928845) (lf 8191291195521168441358) (lf 123709890928845) (lf 123709890928845)) (lf 115457138711704186634616894)) (node (node (lf 35736342732825) (lf 6420169582758764707864) (lf 35736342732825) (lf 35736342732825)) (node (lf 4362592315) (lf 1112511165563125808) (lf 4362592315) (lf 4362592315)) (node (lf 1153045214564942032) (lf 140748226822176) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3211529))) (node (node (node (lf 13355835527) (lf 3195211) (lf 13355835527) (lf 13355835527)) (node (lf 3154485283) (lf 9298275998224501112872) (lf 3154485283) (lf 3154485283)) (node (lf 1486246157188972610) (lf 96766150443016) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 140203907735727) (lf 140751448047696) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10268893319) (lf 15033524320) (lf 10268893319) (lf 10268893319)) (node (lf 132503030833321) (lf 1117010368754810966) (lf 132503030833321) (lf 132503030833321)) (node (lf 16443482325) (lf 7674737324360576057356) (lf 16443482325) (lf 16443482325)) (lf 1040503)) (node (node (lf 103914654638221) (lf 139649520484396) (lf 103914654638221) (lf 103914654638221)) (node (lf 94905178124558541550665754) (lf 1152998479011143692) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 69825498701855) (lf 8191147086930162090010) (lf 69825498701855) (lf 69825498701855)) (lf 70927023841401)) (node (node (lf 864779649745649816) (lf 7822194189957278826520) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 17114325151) (lf 16577429564) (lf 17114325151) (lf 17114325151)) (node (lf 195719848542244) (lf 8191345250811324891172) (lf 195719848542244) (lf 195719848542244)) (lf 3326223))) (node (node (node (lf 7379454317793297612932) (lf 3277149) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 33538393350181) (lf 8265096202707324796972) (lf 33538393350181) (lf 33538393350181)) (node (lf 1679501) (lf 8781641045777941495816) (lf 1679501) (lf 1679501)) (lf 62129856716849)) (node (node (lf 101165808427158) (lf 783720902490964012) (lf 101165808427158) (lf 101165808427158)) (node (lf 3825639461) (lf 9371954913417183887446) (lf 3825639461) (lf 3825639461)) (node (lf 8120967255) (lf 9445732841830971326476) (lf 8120967255) (lf 8120967255)) (lf 8389615675)) (node (node (lf 17044242358287) (lf 123157785346106) (lf 17044242358287) (lf 17044242358287)) (node (lf 68723570860061) (lf 806234503587856410) (lf 68723570860061) (lf 68723570860061)) (node (lf 9371950412022486253726) (lf 8781641055673546145818) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 70926620958785)) (node (node (lf 88255274378863047984037892) (lf 1080973871933161496) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 106115557171377) (lf 16577593424) (lf 106115557171377) (lf 106115557171377)) (node (lf 16040911015) (lf 8191291214212866113584) (lf 16040911015) (lf 16040911015)) (lf 3211553))))) (node (node (node (node (node (lf 155655) (lf 3195173) (lf 155655) (lf 155655)) (node (lf 95119098552453) (lf 8855392002071987912728) (lf 95119098552453) (lf 95119098552453)) (node (lf 141300197695665) (lf 1071977669606621276) (lf 141300197695665) (lf 141300197695665)) (node (lf 16711999717) (lf 120958090969136) (lf 16711999717) (lf 16711999717))) (node (node (lf 1269899) (lf 3293535) (lf 1269899) (lf 1269899)) (node (lf 97318390243469) (lf 9150593961442522431532) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436465167) (lf 140746616209416) (lf 5436465167) (lf 5436465167)) (lf 17248952559)) (node (node (lf 32437673631771) (lf 1135012668542779456) (lf 32437673631771) (lf 32437673631771)) (node (lf 846777897163571364) (lf 9298276029010826690656) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 8120868889) (lf 6493947546356924235790) (lf 8120868889) (lf 8120868889)) (lf 16980598971)) (node (node (lf 88521357615247) (lf 131954281152576) (lf 88521357615247) (lf 88521357615247)) (node (lf 68723839311917) (lf 999897533902471194) (lf 68723839311917) (lf 68723839311917)) (node (lf 53332690051105) (lf 130852219371546) (lf 53332690051105) (lf 53332690051105)) (lf 141304359002305))) (node (node (node (lf 1335443) (lf 3260721) (lf 1335443) (lf 1335443)) (node (lf 15503515811) (lf 8855220867485170778140) (lf 15503515811) (lf 15503515811)) (node (lf 125358017413252) (lf 8781280757807751200776) (lf 125358017413252) (lf 125358017413252)) (node (lf 1117019166727536808) (lf 8781641074365243818044) (lf 1117019166727536808) (lf 1117019166727536808))) (node (node (lf 1216014783430770703) (lf 3252619) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 91277957943850287122137102) (lf 8265006135112823734324) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 16040714383) (lf 8781343810401557757964) (lf 16040714383) (lf 16040714383)) (lf 2007251)) (node (node (lf 1286173) (lf 123155503644696) (lf 1286173) (lf 1286173)) (node (lf 1564839) (lf 990890333439754248) (lf 1564839) (lf 1564839)) (node (lf 14967070875) (lf 90169483231246) (lf 14967070875) (lf 14967070875)) (lf 141304224522429)) (node (node (lf 8191210140627843104918) (lf 131956428636256) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115557138589) (lf 1071955128343183392) (lf 106115557138589) (lf 106115557138589)) (node (lf 70925010214945) (lf 8117504229121800667168) (lf 70925010214945) (lf 70925010214945)) (lf 9482770504547611443392))) (node (node (node (lf 1006706695) (lf 3375425) (lf 1006706695) (lf 1006706695)) (node (lf 101716705222821) (lf 9371909846634584522782) (lf 101716705222821) (lf 101716705222821)) (node (lf 114912455614601) (lf 8191075019440519381000) (lf 114912455614601) (lf 114912455614601)) (node (lf 69826438324327) (lf 9445732873716808532038) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 10182836931263069306884) (lf 10470121500) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 35737416622121) (lf 8855446067257749012544) (lf 35737416622121) (lf 35737416622121)) (node (lf 1080987069898670280) (lf 9445471633052583362572) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 16980582645)) (node (node (lf 51131384602653) (lf 98967321215016) (lf 51131384602653) (lf 51131384602653)) (node (lf 12416622745) (lf 1112503466565697548) (lf 12416622745) (lf 12416622745)) (node (lf 139103053717661) (lf 130851414065166) (lf 139103053717661) (lf 139103053717661)) (lf 141304358887615)) (node (node (lf 10625756950164884652056) (lf 9371648634557661675544) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 4228243487) (lf 1071955129416925232) (lf 4228243487) (lf 4228243487)) (node (lf 1153045214430625952) (lf 8117414159328276348964) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3178765))) (node (node (node (lf 22541666164743) (lf 3178833) (lf 22541666164743) (lf 22541666164743)) (node (lf 1342130966160048162) (lf 7896017206044386557996) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 1794255) (lf 7674737322161552801800) (lf 1794255) (lf 1794255)) (node (lf 131407143362735) (lf 140752253354076) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 14429708439) (lf 783709902542848024) (lf 14429708439) (lf 14429708439)) (node (lf 1080969475564880040) (lf 1135030264822464608) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 5839052823) (lf 9445624755439914237964) (lf 5839052823) (lf 5839052823)) (lf 2023655)) (node (node (lf 990879889489084556) (lf 123156980039726) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1126004373065261234) (lf 806234502782550030) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 123710025195679) (lf 103364428267546) (lf 123710025195679) (lf 123710025195679)) (lf 70927023808609)) (node (node (lf 1008911880453062808) (lf 7084333434206809341976) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 70922862567457) (lf 999907980940656710) (lf 70922862567457) (lf 70922862567457)) (node (lf 15369789605) (lf 140748495257636) (lf 15369789605) (lf 15369789605)) (lf 3293461)))) (node (node (node (node (lf 548883) (lf 3375401) (lf 548883) (lf 548883)) (node (lf 8412490009117514285188) (lf 9298122867041077215256) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 9445602264933595545760) (lf 1112519964743286878) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16175128745) (lf 8781650074967428808752) (lf 16175128745) (lf 16175128745))) (node (node (lf 147337511141389) (lf 3424613) (lf 147337511141389) (lf 147337511141389)) (node (lf 96768634421388) (lf 9372080991117006307372) (lf 96768634421388) (lf 96768634421388)) (node (lf 7449862223) (lf 7305550241306580729868) (lf 7449862223) (lf 7449862223)) (lf 141303419363505)) (node (node (lf 10404368998033204142098) (lf 1135043454868357240) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1098981675319574692) (lf 9372063014101892137072) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1549304248956256280) (lf 8781343811501069385742) (lf 1549304248956256280) (lf 1549304248956256280)) (lf 16846250171)) (node (node (lf 122606352326807) (lf 14228717652) (lf 122606352326807) (lf 122606352326807)) (node (lf 68723570810909) (lf 1071955127940530202) (lf 68723570810909) (lf 68723570810909)) (node (lf 70925010329681) (lf 90170691190816) (lf 70925010329681) (lf 70925010329681)) (lf 141304358904001))) (node (node (node (lf 73733) (lf 3473717) (lf 73733) (lf 73733)) (node (lf 1384489) (lf 1008916278163537948) (lf 1384489) (lf 1384489)) (node (lf 12027736550504854511682) (lf 8117206978352254140424) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 909419) (lf 140750105870396) (lf 909419) (lf 909419))) (node (node (lf 927828394254614662) (lf 3219847) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 131404458762415) (lf 1135017069340753972) (lf 131404458762415) (lf 131404458762415)) (node (lf 184724396580942) (lf 7674566187574735667212) (lf 184724396580942) (lf 184724396580942)) (lf 2056403)) (node (node (lf 51129505521691) (lf 139648178307096) (lf 51129505521691) (lf 51129505521691)) (node (lf 2023591) (lf 9127223304) (lf 2023591) (lf 2023591)) (node (lf 1810525) (lf 96766553096206) (lf 1810525) (lf 1810525)) (lf 1153060609606779068)) (node (node (lf 1318945) (lf 136355548954736) (lf 1318945) (lf 1318945)) (node (lf 103915996946589) (lf 11006271524) (lf 103915996946589) (lf 103915996946589)) (node (lf 141302345490641) (lf 9445669802431304302624) (lf 141302345490641) (lf 141302345490641)) (lf 3227907))) (node (node (node (lf 4764852231) (lf 3547567) (lf 4764852231) (lf 4764852231)) (node (lf 12416524453) (lf 1135017068535447592) (lf 12416524453) (lf 12416524453)) (node (lf 1646729) (lf 8117306057544056471560) (lf 1646729) (lf 1646729)) (node (lf 110621361574202983892762670) (lf 120960238452816) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 10182981059645553131524) (lf 12080734260) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 62126769446957) (lf 9150666030031676768320) (lf 62126769446957) (lf 62126769446957)) (node (lf 14295916691) (lf 8191147079233580695564) (lf 14295916691) (lf 14295916691)) (lf 16980549861)) (node (node (lf 51131384569869) (lf 131952670539816) (lf 51131384569869) (lf 51131384569869)) (node (lf 16711688377) (lf 9395658764) (lf 16711688377) (lf 16711688377)) (node (lf 9298167940976811344028) (lf 7305649328194964455450) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 140203773386943)) (node (node (lf 88521357631641) (lf 900806797093486616) (lf 88521357631641) (lf 88521357631641)) (node (lf 12953575583) (lf 1153057306105086000) (lf 12953575583) (lf 12953575583)) (node (lf 15772459235) (lf 8117459195324550135844) (lf 15772459235) (lf 15772459235)) (lf 3293453))) (node (node (node (lf 9740061028098481635332) (lf 3293521) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1417261) (lf 9297996777246626889772) (lf 1417261) (lf 1417261)) (node (lf 1794187) (lf 8117504215927661133832) (lf 1794187) (lf 1794187)) (node (lf 8855513644349823500462) (lf 140753461313646) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 270361) (lf 864776899690758172) (lf 270361) (lf 270361)) (node (lf 417827) (lf 8265105231896812109908) (lf 417827) (lf 417827)) (node (lf 1108007568553951382) (lf 8781587004781436207116) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 8658034745)) (node (node (lf 990895282853224588) (lf 139649654702126) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1548349) (lf 990890333842407438) (lf 1548349) (lf 1548349)) (node (lf 122610245099679) (lf 9445624763136495632410) (lf 122610245099679) (lf 122610245099679)) (lf 70927023611969)) (node (node (lf 11208532131) (lf 8264952076524132401176) (lf 11208532131) (lf 11208532131)) (node (lf 96718788228421268288176160) (lf 16577511494) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1892455) (lf 9445579739234849751088) (lf 1892455) (lf 1892455)) (lf 3244315)))) (node (node (node (node (lf 1138821) (lf 3195179) (lf 1138821) (lf 1138821)) (node (lf 1368103) (lf 9371954879332323426328) (lf 1368103) (lf 1368103)) (node (lf 581699) (lf 17181892736) (lf 581699) (lf 581699)) (node (lf 16175112393) (lf 9445804919216218685488) (lf 16175112393) (lf 16175112393))) (node (node (lf 918820095354028164) (lf 3285391) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 1433647) (lf 8265105211006091182126) (lf 1433647) (lf 1433647)) (node (lf 14966989007) (lf 9445372553860781031436) (lf 14966989007) (lf 14966989007)) (lf 16174948529)) (node (node (lf 102815008792731) (lf 94568200896536) (lf 102815008792731) (lf 102815008792731)) (node (lf 1515699) (lf 806222407751811080) (lf 1515699) (lf 1515699)) (node (lf 6241869851) (lf 6936696425724523053070) (lf 6241869851) (lf 6241869851)) (lf 68727731888189)) (node (node (lf 87421577519247) (lf 15436677222) (lf 87421577519247) (lf 87421577519247)) (node (lf 106115557187757) (lf 891811143248035872) (lf 106115557187757) (lf 106115557187757)) (node (lf 8657838173) (lf 8191147090228696973344) (lf 8657838173) (lf 8657838173)) (lf 141304224751809))) (node (node (node (lf 303109) (lf 3424567) (lf 303109) (lf 303109)) (node (lf 10920688686960707141640) (lf 9371720695450234617886) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 963883583378350214) (lf 8117261021547782684680) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 137454927306978) (lf 8781587036667273412678) (lf 137454927306978) (lf 137454927306978))) (node (node (lf 1204243) (lf 3539325) (lf 1204243) (lf 1204243)) (node (lf 855780697969049742) (lf 8265006138411358617658) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 184725470445649) (lf 6493992581253686394892) (lf 184725470445649) (lf 184725470445649)) (lf 1728691)) (node (node (lf 33537051025421) (lf 117658213859356) (lf 33537051025421) (lf 33537051025421)) (node (lf 3825639465) (lf 1071955126732570632) (lf 3825639465) (lf 3825639465)) (node (lf 12839492374438441811996) (lf 8191246159524894654478) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 70927023726687)) (node (node (lf 35736342749209) (lf 139654889193596) (lf 35736342749209) (lf 35736342749209)) (node (lf 9298023808194401697948) (lf 1112519960850972708) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 123709890896033) (lf 122056528871456) (lf 123709890896033) (lf 123709890896033)) (lf 3547567))) (node (node (node (lf 13355786375) (lf 3260743) (lf 13355786375) (lf 13355786375)) (node (lf 11879653513) (lf 9298167911833444024360) (lf 11879653513) (lf 11879653513)) (node (lf 745539) (lf 7674638242969750470664) (lf 745539) (lf 745539)) (node (lf 140203907735783) (lf 8781650092559614853200) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 5838725143) (lf 1638539) (lf 5838725143) (lf 5838725143)) (node (lf 132503030849709) (lf 9372062987713613070400) (lf 132503030849709) (lf 132503030849709)) (node (lf 1744981) (lf 8117414146134136815628) (lf 1744981) (lf 1744981)) (lf 16443547829)) (node (node (lf 103914386186381) (lf 117659287601196) (lf 103914386186381) (lf 103914386186381)) (node (lf 1531963) (lf 1071933684510515212) (lf 1531963) (lf 1531963)) (node (lf 1826911) (lf 7305703371390492999706) (lf 1826911) (lf 1826911)) (lf 9445881518900173848766)) (node (node (lf 123705863938201) (lf 8264898033328603856920) (lf 123705863938201) (lf 123705863938201)) (node (lf 17114325179) (lf 12616958003) (lf 17114325179) (lf 17114325179)) (node (lf 1053968771944571042) (lf 8191291207615796346916) (lf 1053968771944571042) (lf 1053968771944571042)) (lf 3244303))) (node (node (node (lf 756688309476966532) (lf 3178845) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 4094009381) (lf 963880282963492908) (lf 4094009381) (lf 4094009381)) (node (lf 14832771277) (lf 9445669789237164769288) (lf 14832771277) (lf 14832771277)) (lf 1974385)) (node (node (lf 101715631349897) (lf 1116979578335592478) (lf 101715631349897) (lf 101715631349897)) (node (lf 1466531) (lf 8855446079352376918102) (lf 1466531) (lf 1466531)) (node (lf 6510272597) (lf 9445723834631716569100) (lf 6510272597) (lf 6510272597)) (lf 1153058410315284664)) (node (node (lf 18144022421519) (lf 123157382692916) (lf 18144022421519) (lf 18144022421519)) (node (lf 33539064504365) (lf 1071955127135223822) (lf 33539064504365) (lf 33539064504365)) (node (lf 9371954918371161194654) (lf 8781587012478017601562) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 70926889525313)) (node (node (lf 29140078370853) (lf 8265006119719660945432) (lf 29140078370853) (lf 29140078370853)) (node (lf 106115691323553) (lf 1112511167710609488) (lf 106115691323553) (lf 106115691323553)) (node (lf 16040911075) (lf 108863462883376) (lf 16040911075) (lf 16040911075)) (lf 3359007)))) (node (node (node (node (lf 1204359) (lf 3326251) (lf 1204359) (lf 1204359)) (node (lf 11745435815) (lf 6641602571436743295004) (lf 11745435815) (lf 11745435815)) (node (lf 15369609349) (lf 6493884492663606050824) (lf 15369609349) (lf 15369609349)) (node (lf 16711753897) (lf 8781541995173441486908) (lf 16711753897) (lf 16711753897))) (node (node (lf 1171471) (lf 3441009) (lf 1171471) (lf 1171471)) (node (lf 3154436111) (lf 9371954891426951331886) (lf 3154436111) (lf 3154436111)) (node (lf 16040714439) (lf 6936669403027247153164) (lf 16040714439) (lf 16040714439)) (lf 111830139851395718072385586)) (node (node (lf 8043492070650799079562) (lf 105563317338136) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 2023609) (lf 1112479277041090568) (lf 2023609) (lf 2023609)) (node (lf 16846135515) (lf 9445453619753585475598) (lf 16846135515) (lf 16846135515)) (lf 14020088513050675216444)) (node (node (lf 122606218043535) (lf 17047289982) (lf 122606218043535) (lf 122606218043535)) (node (lf 139100906021045) (lf 10737836064) (lf 139100906021045) (lf 139100906021045)) (node (lf 70925010313249) (lf 103364830920736) (lf 70925010313249) (lf 70925010313249)) (lf 9482770506747171700960))) (node (node (node (lf 11074117765) (lf 3440955) (lf 11074117765) (lf 11074117765)) (node (lf 11342766245) (lf 1008916278297755678) (lf 11342766245) (lf 11342766245)) (node (lf 14027399367) (lf 6493974564656153624584) (lf 14027399367) (lf 14027399367)) (node (lf 62129856929839) (lf 8781641079862801956934) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 945853788618670227) (lf 3539327) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 8781505959783715618958) (lf 963880284305670208) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8855446076609906966728) (lf 8117306059743079727116) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 8121131109)) (node (node (lf 4093911069) (lf 117658348077086) (lf 4093911069) (lf 4093911069)) (node (lf 8120705081) (lf 806232303625043980) (lf 8120705081) (lf 8120705081)) (node (lf 139103322218709) (lf 114358739402766) (lf 139103322218709) (lf 139103322218709)) (lf 115457138711701987074490430)) (node (node (lf 53328528777241) (lf 6641530511643681980440) (lf 53328528777241) (lf 53328528777241)) (node (lf 4362592303) (lf 11811577904) (lf 4362592303) (lf 4362592303)) (node (lf 1013431976714698912) (lf 7674638258362913259556) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3227913))) (node (node (node (lf 13355901063) (lf 3244363) (lf 13355901063) (lf 13355901063)) (node (lf 3959808045) (lf 9372080988917983051816) (lf 3959808045) (lf 3959808045)) (node (lf 1695949) (lf 8781442887394336833544) (lf 1695949) (lf 1695949)) (node (lf 132507191861423) (lf 122060555403356) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 14429659287) (lf 16107266160) (lf 14429659287) (lf 14429659287)) (node (lf 864788446912544936) (lf 1135024767264325718) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 134155184283858) (lf 8117459182130410602508) (lf 134155184283858) (lf 134155184283858)) (lf 974951)) (node (node (lf 121506840682637) (lf 98967723868206) (lf 121506840682637) (lf 121506840682637)) (node (lf 105016045559963) (lf 1152998479011700748) (lf 105016045559963) (lf 105016045559963)) (node (lf 69825364418591) (lf 96767358402586) (lf 69825364418591) (lf 69825364418591)) (lf 70927023841393)) (node (node (lf 1008894837821505688) (lf 8264916047727113371672) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 1581121) (lf 1071960077420576828) (lf 1581121) (lf 1581121)) (node (lf 1603345245797105700) (lf 120957285662756) (lf 1603345245797105700) (lf 1603345245797105700)) (lf 3178773))) (node (node (node (lf 900812294652502150) (lf 3342685) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 26941055082509) (lf 9150539918246993887276) (lf 26941055082509) (lf 26941055082509)) (node (lf 14832738445) (lf 122054918258696) (lf 14832738445) (lf 14832738445)) (lf 70926083956785)) (node (node (lf 101165338640520) (lf 109962706640940) (lf 101165338640520) (lf 101165338640520)) (node (lf 4094074917) (lf 9372026971011221946454) (lf 4094074917) (lf 4094074917)) (node (lf 6510272537) (lf 130851279847436) (lf 6510272537) (lf 6510272537)) (lf 8523833403)) (node (node (lf 34636696870927) (lf 138550948364346) (lf 34636696870927) (lf 34636696870927)) (node (lf 35738221977645) (lf 1112492472388780058) (lf 35738221977645) (lf 35738221977645)) (node (lf 1843297) (lf 9445723842328297963546) (lf 1843297) (lf 1843297)) (lf 70926084087873)) (node (node (lf 88255274414894044026257412) (lf 1117002668952191000) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 106115557105825) (lf 1112519963803762768) (lf 106115557105825) (lf 106115557105825)) (node (lf 15503777959) (lf 114361021104176) (lf 15503777959) (lf 15503777959)) (lf 3244321))))))
set_option maxRecDepth 524288 in
private def p31940 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21c0dc88c9079e068c07384ff11b5005e1a6801701f90d762a882ec802f009400b801d08d6037c504433d82d606bc46e88d51dde070c42388c5042f036c07e416b82d60cf446a416b86ba05ac19e81af079220f410b8ed1118d085e2088217118e0e9c2a088cf018a236241ec1b111890f260b581af07920fc6209832901f9085e10b88c6879305ac050834f069a0d7430688e1118a1d74472856906fb140446d435d979a23220b5c33d02d62352176c0870106233464e81451ab505ae3ce87910eb62f340d780870106232447288e107e2183436e83c90df61af42d5873d117222f445d88b5116220f466a816b1daa231c468837d05da041c1ae4cd586de1c6a5e7c2ed06b92f3619e81af010e02140d2856b179a236c46a83cf0f3a068c47080db0a0223125e6c1af067a0db446a4847810e021439fc31d0632068a1b6c087010a39c219ec1af067a02843b1836d1dc623921b6c73f11910cf63ad873f06da06bc0438083010a232477181a50aae239436e86fb17960f0c39e88c5117206f419e88bb118e211c0b5836f07d52f2e04381af010a237e06d81a311af0c6407e48cd825604bc66648c3917622e239fc36d07be06bc043808302e2059c486461d897a235a1b6c36d0b5602843bb877311be238430e88d686db0db439cc8c90c1b021c04283f11aba05cc69643f1810e02140ba817b1a0d0db60d78087010a3b8c0d285ab01421d8c47242638a320604087421782c22354462834d1cf205fe194841282fb1f1c45687eb021702e408740a18142232439c80851dee231c0e88d31021623341518e1708e211ac77186750ce2183446b410b8142232439c80871ac6020c66a808507b20adc19681a3035a07442d68ef3118d02860438d63010a34c40c08e1102e6366c0be817f179a020c66a8bcb014216b47058139118e075c0ec88c511aa0cf41f8884b108e22ac45d883711720c5410b829f119a0aec15b863907b61cfc47240a19186021c6b180851a62060470881731b3605c40418cd508de11942358ef71dfa15e446e836d11a20d646f781611c1600cc04587d1108a219405088cd1dc213145e740a18142042c1314bcf8b2a380a39cc085010e2f3c39c88d51ce30f3c209831d03451ce677b80851a622f3c6cd88c7010e06942ab8bcd1ac611bc235857111ca15cc1e180e703460f541ec88d1119a0d6c1ac82a304be1ce46f788cb11720ebc45d88cf108e39c25e7cefd039e2f3a781c10f1e033a243e34bcf979e237446284ff0a0a236c46c80e7099613c422088d69dff039c77d4efd9dee231a77dc4cb09e13be6019808a9def021c6b180830262335277ac855114e1f5a131c26308b93bce09c8e0a9de3220445688669dc302147704571835e021c0128017003a11ac0428eef034a15c41ee81a3141223740e188c49ddf23240dd88dc9ddb23240db88c4907722ec41d48eb9212070c4754eeb8a8a2436463890d11913ba646a88e10ed22392773c67f0cf6396a74fc3db0cdd20c611a83151d3e203a1b6c3d706d91ede3db88309dcb23543bd88de9da71b943808750921b06cc46a49038a8a076404380831da5228645087730ee2240a450c90d0ef6241a409c8a110253b8e04380850ada06921b6c08705ea1c341b6430f85e60c3a770c65d05753b5604382f51da93b7e380872c9dbb0bcc1a1830a9db720b445441a981b60f740d141a5834a0ca40d44c99826a326276cc1c71daf1f2445787fc909b1edc4264ed587960d92416c8b5105920ce38687548f731ee44198314902322ac4084ed3875a05aa768c0870106059a184c2f306110c36179830c9d9f058439649dd84f2334215ec7010ea50aee15d83270579140e4f0850313b908b60f7822c8fcb225c3f247338a42047a183c2f3060d1cbe39986a30e5d3b3637480df099613ba765c2f506c91056368873082071a8c35784de81f7040c18e80fa8823105418c8410960b2b34582877b16112c365678b0d0ec62c3a764c15f0082025a203c03f1d050fe620383f9066539ee0208e7a9d8f020c020847d0131283650683290ead3b161a5835103c93b0e143809894271d142d7867108da15ca506c6e509de1abc3a84a0981b603642ba846f005128165028a09141a13dc5094a059d82282c27c8a049d8313f42818a029d7f02140584ebd81ce15c41ee84ef0d5e1d5275dc03504fe023416987c9115e2092111c085015e02c403d807901ce0f641a882229d07020c7414eb9915a205243ec7cd103b225c43e46cf8d9e1ae23dac7b510392036444880c9d6f148c35c4817915e205a75ac29d01493a1674288169d67126c2614eb18a4e11ca740c0351d020232757c4990d12130a756c2311d5701240364ea98c5e0a6c1334ea78d8e1bda752c02100363a8e12b807a90a322b44284ea1862a20ac74fc8bb10653a7607681c69d37205445687c69d33013c0524e9784a201ea74ac49909853a4e0528e9188aa099a747c7c71d1b22b43e94e8b81ea0cca744c8ad0fd53a1e3f68e85915e1f52741c47901313a060fe8e7f8f96202645388088993126c05844c7898e117c2644e7d894619ca111c6e704460cca1b4c3d70e1a0da2104c4a7016908161028209005139ee23e84269cf30d340ea80fc9cef08ac3014e7581be13ba739c25504860cca738c33506e20faa103c5c90be9080e10182070051) (ReplayFast.packedGroup 6 0x211443884b09f3b00b43e4c08b0f9222bc3de8f9b81e201aa040c25700ff01fc00a80809f3311dc2da84c49f2f01244794f9581e616640e6424f80923bca10ac24f0665083610a801b041902c6042805b056602c27c9c19706653e4628e86b89f1f00340894e379c6e12242458e569f1b09641994f8b84d23d763da87f290730c5442788389ddb1e9477687a68fdb22bc3f648019eba20027c4c8011eba01aa7c3c62b0c5217343014f858de61ea27c1c4750849297e04285270336297a7c0c7bd1eff22bc3e44eab805e3aaa7bec0491ef700bc7794f798086109a1b4c2f506d13dde28d854c9eeb11d477b4a5f823e007c0574a5d8e161d5252bca5d14ae1d9c52f4f159e2a11843c640b3810a02ca7b9c7c9115e1ef4779c0f300d526264c689850ece2622059cef301651fae3f580c9115a1f7a7b8c3e305a93dbe2d78e6e9edb05240a68ce89ed703ac0644f6989961ae27b2c6871ec93d9e37a83329ecb1bd43d04f638bd608427afcf5f02253d86010820e9ebf003413548298f9e1f2444488af10521ff416a81c9052e05c47884f5d912e1f027adc4d90a613d6606d88649eaf05d47aac58d1d393d4e077802f01913d461f485a51e9f03bc0e64f4d8a623d2e43c88689e93176426b842a9e6311ec798478d8b5e1e327a3c44b09853d161a6840d065203fa7a1c0c91e831ef43f0c8af0fc11efe45387bf00e13cfe07581e49e7b1a4c23a84c49e770ca42064f3989ba136c78b4f378f9a3cd670181cc9e67010c2154f318a96137426d8f189dff1ba477f4f2f81de0322796c689097d13c62b986e901ce13c2795c8a70fc53ca605c81129e4f112c260421f843e0ae2792c0f100e300bc0384def810a24042ba80af099637ba1b3c2f506cd3c8e34984be9e43071478fc7eb115a1fea1f8c51b07e13c76028803900f53c6e4388803908a200a78ccf1708e53bee3748efa9e2f18d431986b89e2b064c4784f138e3238f2788c08501653c3e1f181c89c6f3c3471b848f1c653c3624284831c893c2e14d82d49e1302e40634edf8a36282476f85789e0f021c2394f0588ee16dc2604ec9810611fc76448f18b6623c23a7c74f0af13bf623b85b71def11342604ef38caa11ca777c2c105760a644a84eed8d8e1cc2775c70706cd3ba601c80969dcb16ec2624ee388ee16dc34484c49dc308c465d4ed5801a3aa2421c89710853b461408ce29d4f21143e84e7188a6042a70bc0511d7d38462418e429c171a1c3a086709c07225c4004815902a22b44114879915e21e26f7c05909e1366e2918d638dd213c2698c085120e00540574d078b4612da66ac5e50c6d2f3628d85789413146c3a28a089797146c504c5ab0af1243e368872c9213020c484490d88fa01042f5842692170214484c051015d241e23f8085120b057c04b4903805a0232480c6e90dca15f247dc6e90dca15ca47cc68b0cdd23de0b081e691eb0bec10848f3805a01b20bec12b02fa22823f8c8970fe123c63a2857891df1d1447148eb807a01f2472c057088610e2471c46308be1a1c2fd866a91c308ac15c48dd850a0b7a204c3fb08120cca46dc2f905ee00a246cc5950b4636c246ac0f700f123362fd8441087123264448828918f064c2ba48b990e221fc25784530a612286019813d0115219603d807906a203f2423c18d03220cca419c03d084d15ee02184288aef15ec23385768cb711a423685748ca7196c32984728fa7038c27747998dca0f5c41947558dca1d523cac3a30e0e1cb23c7c2f3068e0c2a176c2f505d91e3634684c48f0b2284482890f0eee242a39cc1eb1d011bde035860d8fa622b43dd4571863a0c640d643f18b5a15421e4c04706fb02343e488af0f7a01aa1b6c86508b90d96046835d895e0cf63e8884510e10bb61ea836483531b8c37b40a1914e1efa00bc01711c60bb405081af075a06a420842ed85da02840d7835d067a06a61b680a1035e1e1c0d4873886bb0db400b846f08ca0d74478436d802e238c17680a1035e1e6419ec36d11910bb605081af0c1a0cf446381b503620bb446e88c50b560d341f8433d8c1a028400b833d035e06a447183ad0f0e104219ec0a1002e240c47141a988de11ac2bc83c90ae502860d4833d014206bc043808508de0694235857301ce211c46e88d5038603f446240a1802e238c2b8833d010e06bc04281a50ad6211c0d4878501421e54470837d11891e163ad8ee90c3b1b8c753457197960cf60d48017035e021c041833d0c3a1e14483857111e51e16050801708de11ac3c2860d0afa23943b486e91dda238441e88e28f0b23ec47c876911ee1b8c41e8eec8c3b0cf405081a908de11ac2bc860d11ea23cc3b788fa867b06a4237846b0f1e06bc04380830e7224342d581668353187400b81af067a3b8c0d488e30f0a22e20d4c1af067a3b8c00b81a90f0a16bc30688f88353005c47180a10dca20f40d48ee511c115c630688b90b520bb40b388ee8353005c0d78087010a15c43c1878d120e24240dd88eb035223e230ec33d035e3b8c77688d48ae306bc2b88ee3002e238c30e88b9835e3bac2e34571814216942b88900907b0d4c753478f8af21ce21e4c087010a0f3c07381a2867b15c446a416b87a21e3c209401782d6237419e80170792231200bc739067a05ac0d780168e7306bc0438085034a1ce21e4c085035e)) (q (ReplayFast.packedGroup 6 0x42a604590a78fca1f32852cf2b0fdd428e13f808ca1071b3484150a189220604053509f83261294485509d894e02c4423890a9fd3129c7f4509b853241f474c50998dae0c3a84bc0b90262098a17dc027016e082c17d80cca12b10cc14b85ef0cdd424e14c8e990faa3dfc13a8ff0a123215443d508f89ca10c2846c817211709e47fcc62f03d63fe2844c3290579421e317885aa0c71244831508583e217e42eb5083869206a2840c027041d419e13f823120ce3e5a83fc4331dea3a6283ec7d51efe41ee13a808ca0f309d40485077830e02d283ac5290d714196023802d09264192839cfdb056202c40c8818d108e39cc20282e6a0e30f4c44b506f82e2042e098810aa0db0124835c02d02961f227cfcf9f10b141a67c0808aa0cf3e04481506585463f4c07886f6a0c706040514fd784f2240c3e38e8d1fad418652f87c6a0bf129c484505d9106158a82dcf7f012140d601e90349c171f3c3e387b51d1a382a82cc03503d6024474d8ea8a0af284c3ea8f7f011d41563d5905286170d1436c830aa0a71f1c04850518e021d62827c3d70e1a1d62748ce911fa53f5e2498fd6a09b3a6c133504b815e01641994f258f9602847925049899613ba823c03901314026249900888bb1fc422e5045894a15e23c7c6d90f1d410e28985309d1703dc74550218a264082820cea7011540fe3d787ef021940f62b1903b910a215a81cc8510f7540de26780bea06b110c02b8078a00f1a1c4558745200d40ce3a28572a06302e409a810ea05f03840728028a05b3a34051502b8fe21f6405150298faa028a813c15f08fe026a812c1eb04cd408e2fd8434a0431604298501f89463ac280ec7ab0f7601b280dc03704023d24067501980ae00a280bc42500f240567668436a0271eec4288430a01f403c1335011824e4032807c81f06d9403623e8041012d402e1378ec6a013011c75a500788da19aa7eec1f11fb9401620581e4a007222422080150851400602b88889fff1abc6b14ffd84ae0b9a7fdc04f10a23a34052864308653fe615182669fef07bc01448bf88161a3c1734841908222fa2f6c5e70bda1ae27fac52711553fce3a380f581ea09027dec03d00ae3ef27f8c14b011d3fbe28b8f289fdb011c0354fab87ee3eaa7f5c02d01153fa61588ebe9fcf39cc1734fe589ca3b0a45dc51911753f8e02380a29fc30ac47884fdf893e10da7eec5e50bef17dc2eb4fdb85623f662538f109faf011c7eac2a301493f4e02380a49fa3128402e80b49f9f110c21b4fcd8faa3dfc7e5c03301193f26046800101493f1e38683d706cd3f1614e8e989e2b06041318f0d800e028a781c5ad0a36128c2bc4eeb8bf610e276fc05d1111094e224807e8483090412983329d87013c2184ec1894201740574e37808e1f1c74680a49c17029400482669bdf11ec4194a5f9d1a284e14c8e98941b13842184a099d1a011c478c299014920c60168830919b12946f748c189463b7a111c051044522ee0198f028fa312043e848b5890212c2059c4a7016522ce2518a12915f128c78a478d89461e32456c6351c1522ae25188f08e9f128c3a748a784e22772452c6e514191cf60418ec28de3142476042078dbe081a2f9c6df0be517d636f85f48db71b6c37846dd8dba1cf239dc6dd0e7510be20b842e8867105c219430185d60c02218c4170861225e17a8eea911b223471b488f894a297a446c4811e19222624f88cc909f128c5044841909e210218ac8ab06292116455888e903f211440f47f5908a1fd23f4c8450fd11f7642287dc90b722bc42d47ad915e1eb2403c8af100d220645a88b290eb22d44464821917620823fbc8bb0fed21ce44488c090c7225c43a47af914e1eba430c8a710e521564538854906b22b441a47ab915a1eaa42fc8ad11011a7e452869e88bb218422e485d90be117242dc85d08b920de431845c906b216c22e4315906e0c523d8c8350629004e3d880128f5b1eb400947b38f66004a3d7c7af00251eae3d580129f87054404b8461023d3a662468e98907b1b8c41e47d389a61f4a15ec6e505791cce04387329d7b1b9475e4121810e048208ec0870239048e0438122824b021c09240ad810a02b2104c085041102d604280b48ea31b943a8436b85ea0daa3acc6e50eb11d4e3728752823f021c08f409b8106026a04ec0830139025604180948eaf1b943ab40bf85f202fa185c2f3061539de3738e768c071b9c30141f385ee07ca057c085015d132604284c88133020c04c40978106025a73ac6e91ce913b637484ec89eb1ba427a44ef8dd213ba279c6e909e502c625380b09f83126c4854895912a221644b88849e0704c405c8f0301213efe02b8443007a3a8a7dec44300f53eee021847b09ba17b42154f918a3e3e427dcc44f10651f8e45387e301913ede22f84670a993ed604281870e66078c00f80bb07ee10140568fb385520cca44cc88911313ec62f185e90d713ebe39b864a918f129428d85ad118d3eb625382b10cdd3eae2028fa681ab013c20b87bd0faa214c035806d0146029421880d5078e08644184fa780a63e9a7d4c3f7055e0b9a7d3c05506652416041847f120920c6479806b06830d044184fa5894615d27d1c4a30a3616b42ba4f9b805e3e6a774c08308fe057c77447d1805a1f427d0c0f110e23e7e03587c5908a1f123e8c08b0fa2) (ReplayFast.packedGroup 6 0x55439951b78a4e062c2ba4223807a110c1115017807a405a818c517206146d626c9020a367061c05751b1867a12ca418c02d008e3f4c05188f300d60f1c06982c3043220c28d7c867095d46b600080a2a35721a48d4cf7f234f00cc0a5808aa34b012421851a3894e385a382c5270241089601488db044a0cca381c7030e0a11ca8d0c3530201467e15a919d83223c428cdc29b04d1466623d8472a32f11fc0af854ca32b11dc2db84c4a3271bfc5e7519180ba128475f518f8df61cea3c1c78307b6197415e46538ca61d4a8c6c4751065462e24384b122c202928c4c7010ea9461e24a84450846109430280150871461628d84a308e539f63a28e7ca3070a1c04e518187ba1d6239ec03f0e7920be234865b0ae60f743a941ed83da086c1334813902620ba85bd0b7023d41ce34590729f6b05547da517f8a3645328bec1550a4215328bdc46d0a99139e2738c62a2f301641fc51778b5640b2858d0b110d1139e2738e1d22ce38828bac5a3005e3fec77951739d4e22e28b8c02d22df0514045516d8142093a66bc02d19ad459e01790f98902438e2d1824f1ff7456425744e789ce318a699c5210245139e2738e211a663674764802f1c3240342ca84d9024e054407890e31ac934ce2738e211a663fea871c517017243e27fdc04922d23fea82ac0a11f3540ce0248f9a9ff73fec6cf502d894640ca7fdc4af0b2a01044828e249f4340b43dd4e298272145c2984e238dc6188a273c4e718c532e613c81eb20a9327e01981310172022c3e387cb10a23cac5eac431221213fc06444e789ce38725e9c4a5032602ba273cded1c4234cc27348f5894a438a3fbc19303c51f2635986368d03010c2f5842a89cf38843e488f51b3e38840178c9f116a12bc2bf85950b1216842738e291c46102c0c581e289cf041402480f100d61eec428843109ce1a0469a888f17aa2f4c7da46819d1a01247fd8fd301461a04150889d0fee060a64fc0491f4123d6024802f11ea3e7c8b648f58092105c0178c9f017203c403587bd0f7602843f087ad10a221ac0f481eb086212bc65c84f7008617ac12588f501993e7e0988d6699af0234656cf7f195a21a42574cad8092459a3e4c12700923e7c8b78127005e45a42578cd70f9232b266bc127005e05542ca87c919ad45be01787c9193d3e7e0938f9ea2db022c8b484af22cf1f1c3e588510142459a7cfc0491f3e45a60178fa09f3f012401784af22d244242828f9ea2d345a43f080b922d703c4064516980921ef4429916780d613fc218516588160ba28b1c59d02e6121c8af84aea2c31f744384835906a219a8afc8671d1a3f8a814c0b9205145762ce84aea2b7219c25651598f8a21c28abce2d1c5e38ac71287450946146c2b951558e8a15da39cc2790e71454e05b87aca0d300b48344d33890e34ca8a8c1eb03f9453e42a886a9e973d2c29b514d894a15d270dc8b51bd70cf40464d338902120c2428d9d1c3e37ac6998e1b2297064c7ed504583264112857c02f215d452674688228b9b17442e68029087610e424e87d2a28f0d1c07e51458a4e06aa8a1c0071de54506220890ca27f00c4873513d845e0b8a843c48b210d067e0cf80aea273013c89c513b8926028a89cc48d0145217642a885ca26f1f74860510581e6441289ac90907b2385a899c56309c210da898c01f024544be24f8f18a25b0a7405343d582460f5408f42238942015c111511f8072447a75ac4931d6944ae23f911e8db70ce436d512985463a62893c32d057143968728732a247448c06451258aa2153436887030d71448e003806aa24302e486d470d8e1a0f5c3a9511f82b2025a80bc0510886128480b511d894a066c48447b18f62446e440871aa233218c42b51178996137a88ac1030c6d444e0bd85872195444623e808321c7066c29380af1e2211cc00f82ad21c60492887c8792085443682190c10fba21fa738c02f008e3bcc3de87bb0fda3a34738505d8fda41727accf5900f1442e227890ca21313dc2185107889e1092882c0472199440e0ac900ca053105c02781730f5a40a2880c7f10025174e020847d0e79089e11385d303e5088e21b8223087143fe07384f29f1b09147c650fd8a3243ee24788349f6702bc7d98ebea1f314c406490f78fd221fa87ac2b3056a0cca879c4fb038d43c60cf81a106653ece1ec8fb2a1df17ac2bd50ed89a6358a875c171015d410e2c390429df33dfc77c50e982e23b0286fd0df049d439e1278049202712242729012a1cb0664239812321c71c3c1b350e18a36152a86fc7bd1efe3faa859c02d2166093a0bec1750a3205f286ec319034d436e0ba8519021d41a609e90691de543663178266a1af016402d83329f2706647c9502b8a2e05cc0878f1f038d3dce0238f72901f145c0b9902b021d1ee6010821084731ee44078238a1ab3c5c80f50d38afa15d4868c7450b8d3cbe26c8f2ea19f3a1405350cd82f61634865d0c12193071c863ce030fb1430624890c0a18b03ec4884e7182e639c405150c381720322860c17b014542fe07690bd81f6248285dc04f091a05cc0958e8f81463a3c04550b9816e049280fc087203d42de2a9812307ab0f5444b50b581e63fb2859c7bd21633dfc45050af81423bca775c49f1dd53a4e14c81eb1d2542b601c8096a1571ed43d940c383d609c40fc80c30f5d))) (q (q (ReplayFast.packedGroup 6 0x1cee05c8f5c8ce7210439d466d8ce611a4336482b90563b6c36d4ff780c23fda461c489211d2126331866908e51c7637e871c905b04c409a8cf2846b086411a482b8d820c023cbc797069e187237dc087010a04c468646dd82c23a421f6c3db0ead0f0e37d83c3105620b43db88c3109222dc36e83ed0b0e1c727c7ceb91d1209a4132845b1f1d433e24990cf1ff139fe73f81fe9d231c9c2a8404d8dfe1b72025c04b009a0c52366c3cf081d0d263e38e8d0f9e1ed4748430986921b341845095891a4252980c69123293b7636c8edca5ff0284034505784ea415a97ec5a325f719f425b4fc3830e05447e18097003e117c05740e580f603947c652f982b2069297bc22b057d22563a481950af1193632688950ac14aa69548562a3db1f744454f5d8302098c74391ec8227145c1ac81131eba466a97ac35106654bce1d48410a293452416a478187ca1c643c052f1824e3d6a977c145011d4bb6169833b05a94bae019907a9ee309f47b852e982c64b3204ec15901394b9e140814f011d4b960f58ea8a14700d485152e39412219a970c08d1efe21a491852df8e521ae296cc51b092e4b6296ec05d00514b6e0558028a5b316a42bc52d781da08c403452d5a0aa1f5a90cc49124314b3601f92cca5a7167425952d1807e0a2c04c52cf87c6051c7ca52cd8516027274ec1411d394b2e02d82b8a33718bc8cd52c986a2096a951c04925454b1e2d884c0a5474a8c45a52c5868e0c1a961c0ef038d4b060f98028a57f015c03d4393821a06dc1c952bd89b2142a95dc51702254ae628b80b90fda044a95bc2b123214ad6025817701453e867d0806aa56705c407581e09fab01147ea52b1808e3dea957c17107be0722956c76f15853d8600a8f609137207c44d52ab892a111c02b84389d9f152c2a686a70d5e3b3a954c88b0fba028a953c27921163a6c7f852a5890e011c25892a3a2b201b2950c8b522b23e5a857d0af10d54a7e13c808ca53b0144264529b80723a0a47bc7bb1d1a3f5222cc3ff11ed115e22b800f08b2044c1ac92998fe64a5e3da826aa52b0574144809482270d6409d8112a23f11fc88f41858176061408f5293868a0c1a948c15d01294a3e02e8eeaa51b1294057528ba362469a944c58323d14a1e01e8428a50b0d1c07f528387561cba47cc4a7056223e2103c48d040d4a062d180f324693de623a8f78a12b013c7468851212a029293fc0511eb23f0289bcfe5009e44dc42c527d88f21cf293dc04909ca40f421852798a2e04bc08751d382860242899c5a1095d3b0e289885f1d1a161c860817b008a44ca103c8511d1a013c76180a309c2474a0f6c1ed040d49de0248432a4eb16a42605273805a437e0a290dea4e302bc0f2805900b61022937c0e709dd49b60c38ec0a4d711d421f8424a4d301e421b926781be2192932c5332083410443f5263817a1352930c1931d8109b61ab829704d9497e760856b1325472e8e5808ea4bb11047bc525b88f242b292cc02d2469495e23e8424a4ab00cc045833d1169494e0cd8124a4a3011c834524f85fe09f450f44b58b4212d2926c149027a367a925c1371e292a1e020842a94fb2a1c2838a7ca49316940e652479c06491643684aea4870d740455241808e3e6a91fc13d027e336291ec2ff137d48ee257915900e148e602e84a1086d408e24f9022a46f0ca418c8100a46b011c2438ffb9ff601aa919c0150f7148c6242867d096148be023837d805a0df2916c47b085548ae0b88208a4531204913c5a3095d48960138210a4471644257522188f600f4215521f89c248762468ec2a437121c25747bf8f7e1f2a90cc1811fc5485e0a4921585060242909c47b0845484624d80aea41f14fc368872aa41b11fc0b1809ca41717b47995209808e3e840365207890616242575201967a2d2c0c08b3aa3e70bd417992009f0b47d48f94a6fa3ea3342536c7251f090ee60b083b894c329845398a6b06e229ba530ca6114da0de45314a6186ea0e0c5304a4181b606b251fca3f148213f451e40d981ba03640145205890e0292901c4870def011c37b80a48cb3196421c454f82c21c9c2a7520182c2100c39383b69e2b3a2474684911e2947fe3f8886c9843011c0278c20a3fb013c8c551fb81c600a28fcc7cd012147de36c830ca3eb47d46f682831b8947d6140827f1b9147ce66c895b84fa330a4abc95912ae13f44ad51f18df6463c38e8881910222f24ffd1f123e627ec27e89fea3e7140427f8ae4a3e32b6c4fc850915b947be24380a6a3db013c24680a8a3d716248f4c4830969479e24384b08db71b0436d48b18f6e22da41dc83b11614796236846723c71b9c372866aa3c316246a151df80624286023806c80bf017c21c4af980c6236a57ac2ff15552bc616a91491d312bbe7468e98940b4284378ce8704c513ee50286f115de13fc27d8af495df2bc42828af88de3141c378850115dd47765b98e9917d5476e7d3807ca3b3126434684bea3af13648e64835906a12ca8eac19b1f81474e0b88574a3a305c40f251cf807201e28e6c14b234e472e43e8530a393144c241885a8aab013c219454f8a9e11842aa51c787b20ae28e2c479012d470e2ca84ae9ce304a473851ad9efe3a348d6808aa38311e426140e581ca036c03c51bf9c06071a8dec49b098146ee39b85648137058c144809aa373) (ReplayFast.packedGroup 6 0x3e663498f98a84b14840ad85509e4711dc2da8f22a1c311dc2d490e0a1e704c40454a0d90a2283446347bf84621efc85144f789ee43caa11c0511d2d50869fe8c86a83f0d647c7538b80a24e2c84e541d82aa4eeaa0dc3cb0736225a9d3c1550a424e9aa0cc3e9039907c60f88028a82f1484092541584fe3742997c34306654a4614789549d2f00ec74b51c7807e4a42115c05d094210e48c8822b238d3f0e9978fc2a82703c409a80c8a82316b428d874ea81f0d648cd540d894a064c05a540b8cba1994311532f802a00640c38151265d50266b1857ca80f47aca02d14f11854a461459290a8071ba43728576a8030a6c31781eb201d4ffe7c68e8b00fd4ff60c9884ea00f17bc80353fb8a4206123c3c78705794fe60c391b8a71700ec07b938a9e130f3415c412d825a03b417f8f08a1b71fb486d4f2182ea3c8489053f787c64f0607793c0904f380c41353f587a21d5a9f9c2970cd94fc6387836a822304b41ac8110a7df04cc79453ed846237429f5c12d039948ae022922aa7d3165425b4c478b06311a9f3c5fb08794f962d5854aa7c7144c9a646758e6a19d2893c329224d4f863a285ab0f4d3e2e7c5810ca7bf02ec01453dd8b3a38129edc1630519299617f8a64a7b30cb418d80fca7af13949df53d587a60ae29e9c02704154ea625093a8a71b12940cd938d02494f463da880d22a20b2481253cb8a2e4f2a9e7c29723214c8640680a126414f3600680cea79704bc29853c981b602ec399409d88fe02729e3c2b50342082210ac23f04294f160ac85210aa54f0e0ab828ca78304fc0e6422d8bfa08b23f5c0ed224204a405c87eaa77f05d428c856288bb146422e9120a77b05649ddc52102414ee68928472a38f3b048e39190a76f0f3c20653b5855a3c441e782e49a9704c409e814b1a95420600c9080a767050c0a78da6833f01640cf45338a2e04e429953b18412007c09253af87fe0eea7d9c05b1f654eb61568f10a7570174760818d1f654ea637386e900ba10f29d3c187024112d6242867909694e961ff840b1c5d4e8e202825505d137ae6f584b09b4b12142408da4a743160c2cd8db8a73f1b9c21e50d983d643629cec14520854e6e24591a4a1f7144c31790faa707091c9c153998a2e144c6b941118a3205d4088539785f20bd409153958b22169c7315393894a4e460cd80aea71f05540c38733271b007c057538b849a01da83ac52b20e947a62c891e8a713207c4385387a362022a9c2c4a503263c429c1c3030419412e423904aa7031ba407383329c471b9c7114faf891e3eba8ffd1ff09594d5e39b89b287871d841e145cd8d56173265cc035197140a62469028901f04bc407502b825e40aa466cec111993a4e1388e929f93121c7e450cf8546433a089c273022549ee244927aa26f123489b51118902457282cc27520b1401e25190069dcb12948884ea388a23a8a415c05726ad0ce619c882a912b11e477244578b662252008c01108ad3f962468fe4a3a700b48e9518788ea461a459c68d11654dae2ea936aa6ff11d49914555891a1552026c3c50099153e2dc854e813711fc04d5193878a464a8cfc4a7233d3fd60c58ff49fdf04d47f752e988fe4ba29bec3a71db9495e0209256950f11f454351f7868e47da06fc0df1df53f763198fdc8fa71ba43e949b78c5e09aa4dac737131b26d44c68773136d4dee1ff82e8a6f3125422384c2a6ef14840aa8550a6eb074c8dc5373879a0afa9b8c8692437168c90d536f84a201fa9b6c5130ac54dae38786368c8b19142b253698f5e1f5a74fce9f0cd54d9e24a84471e094d9607880c6a6c71f943e08f9aa6c3146c2d6854ca6bf3cac3ff40138fca004a9aec7e910e102560208094a6b7110c419518d889a46329acc5b5097d4d5e01c8495088e11e421c84c30c1e01ea9aac48124ed0906290815b0aa503d6120807901ea01ea120c05500a63a2c120807ea6a7062c2938153023d4d4628991cca69f001c3fe87e101914d362c684e50912158a9a5c5a909894d2623b8eae8d9306a435286c90c0618929a3c45104ae01fc34b803d08ea46349a18f83258e4c8c36a80551f0e4d161a981a8867b4b4c19e92eea68700f42278ea2a683121c8e1533f8b464b0a978c51725e2403299ec495086d4cee91191ff2241281614e8a04a6730a3476353378b8e264a99ac29912c949a601c8057092a111c934533394be219a998c49d08e54cbe08f8467015d4cb64048818a657011c89d53298906160c25752238906488a993c04721813cb624c8f2ca1cb0064872512182524482992c8b90f8a1fa489150c38252430a991c495087e130a990c069001207f278cc47d1d5d14e626d85391e313de62258f7899af120466b513d852e44f27bcc5eb1ef14c7e3488e94a63b1f04037531b8cde19b41ee86350ada1d5298cc5d908454c5e07680fb12294c5602488c2a0ab41543e552458a62120c40e9244a2e716548d3814b09b245ca761c4911d854c4e01e84430849457e243915f22b94aa60bd84910b0e144c9545311890e4572749c7bb1d1a1ef440b8e92a61f125c262530d827a4412985c5b7098d4b5602392d51d694c2634b84c689db132c2765307889a130a982c47500a23f0401e844d237a4c0e0e98078a58f1a4422684751d29432e13f8090a11f05ec8654edb892e4b1a420c29d1eb9)) (q (ReplayFast.packedGroup 6 0x17561c9804905f6026ca6b848b0c7202140768f7b0f7a1eec3e080a10fc22144701886b273622d4257922309c219dc2bf900d0082049c0ac8843094a146c0cf88fb22fe15cc8cc817103421c2431b81c50d661ad42ea83df017e39cc96d82e6908700bc6f18d81025a38aa1c9c3931b5519260f588428727535c17d94ad072640347638127051205a47728c731c42122c01780ed1bb2393c72a82ff0c5e161c28994e30bb2139432454e3805e2a1c26b80d1298f4c5442887de8727535c17d94ad01364034a6383931899531e0ac8e21082e012401780ed1bb235d40f580b9298d535e2e982fb85f6535aa6fc04308f6109aa69c04901e20df23cfc7350f3d4536293819b22990bee17d94d329b752b461254d3a9a60beca5680fb009203b47bd87bb0142214443594e4a9a70bec65954cb90d622d217dd4db05f5438e01690e285f752b417d8c48a57f0a1495f42fba996092c02185eb22e636cc91684d7005a01240788f9b195a1ef43dd8feb011a1f844288127026209bc17d93151a9a537c6db54cba95a532ca698d8d189a42cc65e54d3891652b4a698c3d21623072a69c48b295a03eca698ca901da00bc2d1824f21ce0284660886b22ba533c65f94e3198d534e245802d21c600b465694690119532ea6994d7299653a4a75c279196553a6659803129cf32b404654e5a99e122c8ae8cf31a02168c4618cf929c716ac49354cb8062532aa70c64321b1535ea6b8daaa9bf066c39954dd817232e29f2c51b27c9529e0ba91210a32529aa6bd4d3216633b2184c4d724250c1e18786d706120c3c18383450c461a9418d8602a9a7535ca6954db891642c2a6cc59523623fc2a6bd4ad184a122ca5694d5a1623122a69d4ad18e553460ba88baa1730d5c0b890b8a99f169c33c84b6a99b32b494f54cb8916438aa60c48b09ca4c5439b8857110a1582421c0b906b21ebc40c89b68fe309dca604393824e026c0ac8e21186a09dc17f80b906b226dc40c881b1e561fc44218393295d5326293819b023d531e00994aea98b05c494654c38d321312a60c359136d439620b851310bb217498a4a1f88fe0214895852102b243924ddc9bb258a287aa5fc14d0a6d49ee289927a907f20fc5e754bd8e4e0902a58d30529614d762d180ef095a4d74a5753bfa77e448282ec51920ba042a914c8a11efe21a491454bb82963fc4a54d4a90f9952e601e88daa96f00d490a463b885e18ec8f554b5a1f621dc8da53bfa77e222e3fa888aa9671214913d227011952c601e844d24fd52be01b813f05fe031aa56c051268552ae57488a515b526de0f589b6a8f31464099835903d618bc13b92991e5107fe17f81fea44f3dfca3c464983d60bfc13b81ff100a3ae4428885f04ce10bc3248560a16342c49134e7f82920bfc73f8090a95320748da419f894a067aa30c03b28c1529e3f688830ac95256a4a816f023d52963f2880aa9470a5c86c54a1a58a01faa4fcefb0a9951fe0a5947ea93b3044609833283cf102c2dc81e6a9371cdc4d64aeb84f22ec256ccba1174a0cca283cad913fa141c5755499824a047c0a983669d373a6c86c54978e4e509296fc72325bd5256092811f07320e8417453958b3a4e52a49c59f1c9952463528636944b0e0c512548fa3620232a46c34d01f9522e22d826aa9134514091548790c6143a1cfc20d21020e7a123c4931f4108f6123823d066549e60c4835f28393c360b98f0d24f15216a1a8d80a9070e64092533d80ae111c99e4a2985fe28a2114c22504520cca033c1f9000e019c063548184f63882a3fc1491c4950d624b85a928691e5e41e879703cd51f61ab89b695fb13942c5873715f932b62408caca8f7266c28389209a8b12146a246c9898e518c23b85b51d5e1b247c3547990d2489aa3bcf7301153f4e2438fd2a8eb1c6429b547389223e827bbc5a91eed51c613c8bb4a8df09e46ef546d84f23742a35c2791aa551a613c8d8ea8cf10046de41bf836a06fc7d05465a3ce19dc7e9d0a1227a3f4a52dc73714b546ee2498519030246ea3a7c35301f906760ce874ea7e717bc9f942af808a10ca155c2ab055d4dc67bf9370a8c71b9c3718628a8c30bcc17b820aa57f1004a2246ef888e4afa157c2af06651a7e34f86ef1071517e02c83cf0c39517674c86430aa9515e73982e28c3b388ca2b45538c3a06a43658552a8b70ff4173545987f20b9aa2bd32f04214d2e23b934aa65f0bcc99741658e4e0592a2ac28502b64204399545382b61cca116c05b0459514620082e0a89f39cc170544d890e21a4433886b1efe3a340508feb1fc606c47f649898e6a26243b4876f1351512e9969150a893102c34a8ffca86350c47fe50fda1fa219aa23c51102495116125869505d14e0e142938291bb0ffc46e54438bf6408c02f866b1d3e13bc3578754a8832e3c5c883328877015c21d543f8d5e1caaa1ec5b708ee1542a1dc1491c413e860238fa0a8731b94336530189324c02418ce8d014220c21cfc39f024550de2338461098550d628d8206a86716c4263543185c60ffc149542987fe50a2a17c6e30dca1e9aa16c4871bd53e3e34c942a9dd71a5424f85fb1dd6017c7c78e729c17382c0464eeb8d2a3baaa15c5bb098d50a614282e89dd7127c2fd8eeb0c52017c03086f506663e3e15787470cd904de1ac81371f1e414aa13c05d086d) (q (ReplayFast.packedGroup 6 0x19fc33e8ba1182a304419c896b0b46259c3ce878b12c619b416886111289013606284e705820c8c19082b712a20a444b483c3119221bc3c4875b096e1e4c1b784e70582254417a896105e6257c18b859d0b2207044b183ab02d625b44b7871d110201320e0c79310463a344128f7f018a07040dd808f23de2cea3c4c4e705820c8c19082b7062e104c3c489628f27208c74688251efe031459f8fc916c90f0e27382d507861e262738c1507d22e821e1c4ab09ce0b04062832306420adc179895f12a20a441b7828f03ea25a497682d50d0e1a6c3ad833912d61e4c3c4879b12da25bc4b386c307860c0248ac29b122901d603a80730051245614c8b768a8b02149f8440d8902013c40741b99646284a062c47d018a4b4427382c1018a2ea41918321064a06e402882b7081a068c2a28b9516ce2df414c8173127115160628ba9037201442068bd117422fac5b994e9171510360ab9144837306e45d841b582c6403207cc0f9036906e65d08325062e03e427383230582096c59881b5846203cc48a40c597b2139c5d082c106420c5c20686b10d520c9417983e30a8a40344b9897b0e62151c4c180f9018a247a0d8c1b5037206c451541b593ee06d44e0454589ce2e841f182c106420c5c20686b10d521514398897b85ea0bcc49dc97312f60de44c545459752014427383e306420c5c19282f505e652d40d180fd201a25cc4bd893d123e0de40dc898b0a8a2612273cbc109ce2e8449d8b7297a3020c5e84ba98106010446d493b890e24ec5d481730256486c43491ad10cd2ea65d4893b26e22e2c047812722892ea649d826f17522cc4a208aea9753121c016944d28c212bc0df8fea967b0bd417c9416927724ec59e808325822ea49cb84871d1a028c0b890c117e32e2c17a82f929e12ea69608e8d175224ec2438bf1164e011ca328fe297e32cf49608083090e0bdc17c90af29e601145f854f39d1a0bd417c80a3218205c4a78c1250a4e3022857c93b1632011c8579310a5832ea43dd886725824c449588b26a5832ea459e844f0d521adc96054ef83d607fe01b81fea9730a240b44ba9967a24eca5a8b8a967b24ec2438b3d29be021c8a2812729721fec99f493b890e24ec5d48b4929cb5394433931097530c84192810503462ea25e8c03920312ea60948173020a24c42ea816896473a34433921a92770c84192810503462d4404d847f010605cc17a8b23007224ec39e901906b22ea45e894e983d600dc8144b2382e6121ca74835916463f8c3ec8e0329db04a499f54e982e653a2a5cce8d297153a617a893aa9cb3a347448f0ca9bf05c417a82f916762cf40bd81250a4e2d2aa5ccfe301462c549cbc04529714516190832505ea0be408e9145272d535e151862f04f6382aa4ed37111414a060169280a8cb43040b8939b85ea0be45c2939b180113fe27f84ae9ec70bdc1798f62a8c300b424387c70f963dfc74680a110d25192a20c24928c1139e2738ba097bf049c0a58131173247fc5bd4b8f888248e2273cbc1171e139c6048bdf088248e42d1925e97bf2fac5ef8b5121c712048714bdfa95a2c549148b2489cf2f045c78bdf05624644a568317064a0bd407c85d31d8e0a24273938d1811139e17a82f3288203b448d891d09ce0bfc1ac8b7c89cf12ac273544185ea0bcc58c8b1d16462f9e17f835912e12f7e04284ab05ee0bd417c8bdf271a303417d944117cd2f7e04282f705f252740b88bdf288301745f8c04100512f7ea5684ab062e0c9417a94df17be0bec5c080f901da24741ac85d517a12f7e255832306420c5c192944129be2fc402494ad062e0c9417a80f901da3dec48e87bd06b21fb45ef9031013653a2a4ec32306420c5c192949d1d8212ac17d8bea971f2f042558321064a155ca6b81a71fb63b04a728175171e0bec5c054e9980e0bec5f254e59d82537ca568317064a03e4a71c0ed1225537ea568b3705f62c92a6bcbc129be535c994886910f205048da54dfa95a0bd417c852123fe0494093815902e216442419243162a03b40e38e0310da488a921c0332485535e5e094ad164e16442ab84ab062e0c9407680f90b7e249a80cc2f705f24062a5ac15923fd509e2408049215e45729c6c52727194fc602894b8a737149c092535d82b647fa96dc54123fd4b0626f92568e3b1b0c38e480f8172203a8ffc521272d456e74492baa1d301742508085284e10e43e985ff2581403e3fd81c68f4b1ea43d286f50e920cca772c441108539660b3891082cb05942a548f5a1d2071a43ece530b0e3962421c5eb29bd190e0b88f54895b00d470d439390fa14da183c27720490beea56830718920bec1c994d7060e363c76380310092122c20b826f0512367c31781eb0c9235344218db7201a05646d985830a264724807885310d24d5432184ac90870a24042888f012623d2183d4d707260bec1838843082e3b1ca568c7b02820a2480681691dca52d463f48438092122c7bd87bd0f760284428886b26aa45746ef862f1086190c6834843902e07ac80582668bab0a24763445d8b3a456a183c5d505f6535c1c9900d295a314c04d848b085a056461c80b908ba0c1c9ae8c62860f52b461c8c53013611fc31c8677060e210c631445d8916164422e91ff2241210e17f808518fe129428d835908e64fc44b8445d8916105c22e863d294d) (ReplayFast.packedGroup 6 0x1dec3b48b1095a31d943ae8ad096231dcc58851ef8eba1d9c56551e7864a1adc27751dd8b1a4b0a889c141222547660c090311d0e44e28e8d1a7029652a28d7c049262a21643e28f9aa35b144c8eb519ba73a0514886887f00023a9e753916ea30704c49215121a80a12ba780c03302163c04879503b918640ec9a64f1f9e3e448288bc4b7220321ac0509240a15f04f476c88a0a0fb1624257914f1fc907260bd85830a2614c443b887f103a3a34401886d014e07241659288a07b456c43b503786ae466a7f7c0010282001c7974fe38a4e021c9984fc989b24c9222ec67d1d1a1172786c7ed1d1a3c327cece8d1d693d8e24e8f5f80ae10e4305807a99731f54429886919713ce62268eda9dff11345be4cb9a8ba479a5f3c157111d2f463fa836c9047208c16a4ba1a726066c9c6805b27aa3c425bec49724e92dde07d891296e7062c8dc4b67833615e259dc69126fd2c8e00a842495d709d40474ad78106495c515cf39128d27062d791d88cb3196474a498b869a03fa4c1c485238525f6016809092f7055c966497782e644e24b9c271280125b624884e5207a48723bfc6cb222d1de609c90568ed71de43b58ac90eda2c223b5c76b0efe2b5a3bcc77b0ef21d94566495f81b60374057494f931226b208ac0e1022a40da4a4c51b205a3bfc427494788f646123dccebf07b202ba01dc03b0f7201f24a2c4a1275524e609c808a92670a0404848fd88f24c3a476c59f2831234626980e3017d233e01f91829197126c26248bb8d9606a240fc94f12920b2c4a247f58fea207c7af4881806a50b2412c04304963d8a40ac05d094210e23dfc7ed021d1e760f58359006e02e400891011fdd1e6e918867d10d237ac40b8793800a3aa23c5c52705ea0be43c9471da2c244a2232d16111e10f0e91891612011097e04282f705f24b7212dc15523fd041e9188869102e09c47fc40c584b6041c5e08299013e031402686a90d6e097c60183c316621c745a891a70f8e3a348ee90190886119426f84248e3b11f48568bd104c205748ee8b8b17b24ae43ea43c384b6041c5e083b385320eaa12fc25b020e2f0414c825f07562cc212fc25b020e2f0414c809f018a0134774825f16a24774019907c875700bc078920284bf2f0404f832306422f4480c8b51010e05ac15b8b8b053223f4098829102c223b2083c25b018a0134083825f17160eac23d890516a202e4019813101161f2c0508f2b0766135c06480eb01e240d459843b3a626490459843ab98061364601804d018a097c5c583b316a2469c3e58f2b006604d405c8f6b07550ece94a85d317b21c745d843ab84b6041c81a8b31008e097c5c58c030a2e121c02691a7239a1f1c2bf859b1d1a3054051840b23a10d264be897706f226aa12fc10704be0314043901916620bdc17c8029008a013409381511f3a2d4212fc0c5010e0bdc17c8029008a096c243804d05ea04748ff81710316300c0518c091d1a160c8d7410784b6027c062804d06460bdc19282f305f2097c467802900c6041c5c5826116a20d2449991ff0296300a1a4c2f305ea25c435886a902a605545ec8c030e6225e41ba871912e6102c60a426188fa04260a890ac820f0314179825f05ea25c4026810716a24a54130410785e60bd412f897106460c9412d809f018a0bdc17c88cf0052018c1a48bb117d6013c20b8487006a041c3e3929e820f3a340518107021232e21a4d441050a09861ac8bd884bf096c5f5804f082e121c04f80c5009a0c8c17b832505f2097c014806304c209bc1a49295050a2d445d881eb006a02343e38e8d0f56028c0b883ab01722e2a1d5c2f505f21e2a1a4cbd9018a0bfc5d882491ec5098612d804d1d8e51045a88bb10786013c20b82f505e60ffc1d9812702a653745c5425f84b62fac0278417013e0bd4041808711a22d445c583491196097c13091dd006602e49b4434981062d4400e826f19ae4d0c598425b86922dcc06282f705f2021401480450a8a0134191831705e62cc45e083ab1762096c018823100da1ef47bf90a316a240344a3815d07870bfc5ec43ab818a0bdc17c8085005201745f58545166201341d5826f19ae2d4476486a90d6e17ac26f8a8687570bdc17983aa8693031417b82f305f22dcc04294ad005201745988beb06922ec42e98b51005a539c137824b04150d2606282f705f20214014805d17d652b4598804d00620d2413794e716a24a547e18bd90e3a2e2a1a4d4ad018a2cc401881f505ee0be4042802900ba2fac76383c316a103160628b73007a1e6c598804700862ec4243802b002a09e40f5808d0f8e3dfc1a48e8d10a221a415180a3182205c44448beb082e48743d584af0ab602e45f8479b80822d423c9c18b0249019e0048066818b00f40628b308f17054c08e4789902a0b4a38ec2f505e62f9a273c58326a103160218041005600540268b5117a630240628beb07872baca7340c59d822bac0b88187018903e607887be818b22ec5c5404d86460c5c19284e7058201340428ba10a8a2cc406288db00862ec412d80f8818b01342a28b311742031402e90e317d50eae2f58212818b03145a8404d96e6139c14c804c867321a44338f7f1d1a3f220e0cb3b02e6537a026c0c509ce01340b5c27516a1013627382c1018a0bcc1918321056e257c4a88291051e0dbc0fa804d0cee))))) (q (q (q (ReplayFast.packedGroup 6 0x3d6c7104f739ee645c27aec12722093d6e34b937e97b72f6c7ad8e1c97b72f6c66c833f1c4211d424a843f269a130476d8e250afe46b47154f5b9eb6318c19f8e2108ea46bc715844b1db53d6e19f8e2117ba4d1a5edc33f1c42403409381511ace02e45ed8d351eb6318c7df92c71e7238747168e2b05463d727adc33f204e38825edc33f1c4240340a88d6701723b24712851724fa372401b84d91d8e09bc09393050936318ca0987e70fbe1ed4744810f02e23f6c78894a31c592f6626c84f721ee504a27bc5951eb50cfe5ee8bd9067e13dc6cf8bdb18c600f402b907d08f64c4c26b84dd09b6168c077941d19b248fc01988a1215e1f2c0b88f2b218603246b380b7010e14840928029225e4dac2398fe3094238ac0bd8d34a83b0cfc5ed8c631f7e3b1c5ed8c6325e3442c146507d867e2f6c63184f71b3e389483e8cd925e221a443c81410886495c26b805708fa38948108e2b093a10dc265941ca98b00f42f58251085208343c788eaa5e32f6c631833f25e212148008e2ca5e313dc8ae8d9e97b713dc6cf80f300ca0cfc22090bc912f054480644f797b6336444b8c6309ee38948e7d00d202f049c7e4489789ee389444b8e2b0b060cfc80b8bdb19b1405e22180571c5611f4084900d239e405c6b381cf03ae34d40c08940912f0cfc9788c6300ae1274221843709d213dc712941d08fa225aa0ed31326b64f4636a84dea5e313dc712833f24c234d488ec02f0b2a3e7e078923497b713dc83e4897a2e6336227bc33f09ee38ac44b8019005600f40208b7318c633646b380f121e61f2c0508fed17b5225e27b8e2b067e225c631844308f63d8c9ad4897867e13dc715889717b7498469a4897867e13dc71585ad0a3603c4017849d08f6121c7f68fa10f7a02840b88f7f10d6241466c90f31fd644cc6b381271c5e50742a88457112d13de2418589095e21a47bf8ec919b20cfc23d855709ee34d480b8c63005a12849c790f31acd13de2c48ec919b2120c19f84af10d221ac7bf80a109ee37b47df924118c513de160909d1f950cfe7cf8cd900820cfc71284f7120a367a5ebc7bb1f3525b60c085190b1225b23d8c27127a113de2d18e1d1f3e336424084af20221ec427b8c628f6321ac05090331c3913de438880310ce217c2d1833f1c4a3e7c66c8e1d090213dc69a911f00a2359c9eb8e2b298a4cfa27bc8671d1a0cfc7128e1d1f3e336402089772256359a19fce1d1f3e336423e848117b62f5c2ca84af10d2219c435887110f23a3442880a110c2200c27b8d35009e028c9028555243a035c1e3821b223a13647cd8c630212367c0778141039a143c2988537067e1dcc35e85150f61447670e84810b2a12bc43488791f3e447466c44f79c3a12042ca84af10d221e47cf8cd909ee367c7e1911da5e2359a27bce1d090216542578871100621ac050886710be21a47cf8cd909ee40cc63144f790f211f4041841700a24034093911d1ace145c298885b0c5a4f5c715928d094a05c423984f70ade159c4d0511da01a049c88e91b51c551176240845d1f893e7e70e8f9f2452367a7cfcf9f20fb45cc7124f9f9f3e387483e8c6322af00b46568feaa0fb3e7c70e848120fa05546b392430b12327c715804f213e34d283ecf9f1df2387423d848110d212bc899857f0b1238bc715909f0a3641f27cfce1d0902049c8ab8c63249a3e7c7bf8869095e44cc2bf85890b2a38bc7158e25213e146c23d907d9a6a153465c89491c593e7e7cf8e1d22ae318c093848128fe3f2c290818529d234d483e8e2b0b5a2dcc0c590ed283a3f1c2bb54e9a95a42728abc1271c3a438c6cf8f9f28fe3874024802d090214bc290818501e23e6c8d78ffb0f760284715857f0b423a34428886b16e612c487688c722ae517469a54dd808e0a8c902507f8ce219ac14b85ef20fd4c06243907ca57b122402491218b124482813c69708f24c8c70e804924fa3724a6e8d9f11fa38ac27288c301e2214c42b881710c64af47129027260209bc7fc8e2ca57b160495e54dd8d2e11e49918e1d24fa372401894dd29bf439c71554dd892e3d1a47ec5b111f9355625380b1233e412a684cd55295a342279cc4751e71427613a8dec91ab014446a909ca02b110c02b82510bd623ac9ad928708be4052a54c67d090a09d46f554659e3a518630c8998a8af015c74b4f0d90d23c34433544d805a32b28efc23123bd462e14e918aa88312c48ac8fec9dd71104775542b9fd20164158868b276a515a8bccfe9016245e27fdc4811ff53f26017859501e23f22a0cd25b231a113401e807b00f2075c30c84c6a82f114475754059d3e0adaa00c47508963aba9f8c3e91c5d4eae045908b8f9e1ed4845539780aa014c03f874f1f0d4dc624d93698d2e11d47a346a58d661a9426f5347889a3e3c9a3506b809e41aa9a8c44b1e594d3624a843f1e093b8e24c8ee2a663112c8de512d892644b2924c3e901e64922992c54124ad4c0e13c897ca5bb017c824498b83be262c0f152cd89364e3a961c45125831a4ca154fc19f82014498152b99dea487293ac65d07b61d4a4abc29512ad480e00c801f00f529061ec8a408037008400d807aa3ff09fc6ef4b138f720ae2588c6b71ac52c361e683d903c92b563b2898c95a32c4458947658ebe2c345888ad08ebf1d943b6875f15a92c4e3bb8b129623) (ReplayFast.packedGroup 6 0x1adc29685670a7a11e4998891492cf146c0d3496592ce25ac3b3896e922b14f42258d4b06420c8c15f891512c92dae1478950922b24545e382a316d52a6e23c92d08ec31d743b08a9a9f3b013c7ce54f3887e39ea742ce85240953c640b9024a64b496c7ba844d2649365e0ae900c8cb311d421f865892ff03c4a20497992f20dc44bf4d4b8d1214f227fc889002a110481184630c6a109421384cb1f6110c602384870f7a214c4348fed09fe10c2658cc590296307a49fcd97127e365230bc6190c2e006a651c3d10ea932666a58c99194604a465854e9894a429aa72c6ad09bd537e74687dea94704bc6524c9982823262a4dc135193952266ff82711bb1250e0198942905b20b46bd5441890e51028ffd1ff19e511c62388028a8e70f3411251f18eba47c24eec27513b93ece1978fb2a83b165c2c08cfca14f016c05749438296469c85380d0927f161c2c18d9291b314842a5455f8b1223622aec45f08c215e22acc55f0aba250c2ac893e8abb156c2ae89a4826f09ec09b5413879e069aa08c47f0e7907be0f7820ea7af0bec621521188be10e225cc4950971157e4d689a10abe250252cc75d14b10476a44811ca31f0f2c1b3511b80b6484245ec02d06c9088602d82a901590876110821c878b1bf41e2918f223622f29d0c02f09b2504a9cbc58b29353c9e24b85b108ea3c9a843c2070f753c0628c8f00a01f05cc78a900e9ec73d8c843536b887e49ac2a084c09ee700b47b946598cb208aa9a7c65d05714d2e236857d0cb6198c1ed85af0ea53a9e31a847290ff3a9c43f5347806a0d92887d10f0c8b05ec28984870b3a1f544348883014e1914969510d82824432983c5af1e794c168e1804922d1460e0bd90cd269e477264fcc9f2305196602e84950cb2464297fc49b23294bd60bd9472919b50d43dd47838b52146c0c98d35270a4b64466878321c141fe027848d20fd4b968b881451e6d44b60bd912c92bf129c02880b100f201ec3dc895f25e949d689c921d0ab612ba10ec21d005117462e88028a2f71c243a84f4b8bda482c35c86d9042522a62ce8f4b22b91b6e231917a8aa73b04057805909e50d3e1a785528d831b0436d911b11510806018806883f7080400281faa1b736040bd8d0ca077163428c817509124f5c81d8883000e436a91fc5d103e52ad655a83711595488e19f83591a99439624490e4a3df126c23944b9893212e431586210486180a8e5c49508e5456e097902b02e6000c0e388012169452624394e48713125c2d88193033e3c4426283850712358a897c1871215425e01690e6a0bb060482e4e87a12e3a1c90c5125a62a448e84891b4a1e740c4445936c97b302e428b802f17b143b68ad87dea183112c5be50518a82264a5e7c1411f912a960248ffa95433c5c4a34a89840e11b484a4a6b8b52298e24b84be907702e409980c88a5711e476d4209856a08221c8c52b0a523ec21c5c4cf099a048a1c4c6af0a4649d42bc43858aea15dc292927487030e041c2839107162aa21c2c38114e60e3c5314381870a0e241c08a6a87e71bf438d883b179d0fbe1ed905086230fcc18883ee950b0e341bd8aa0946f126c25f4a3589ca2aaa389c46708d21c4a4eec9dd1b890dfe1bf8a81146a157c544437f86fe28cc2ac8a3686ff156c2ae8a8486e70dcc1c3837f1549427618d832d0201421e02b8443007a40d403d8ecd0c1610ea83ed22322c2430280ec4170092407277fc47d21593ab60188eac9d5f09ec84e4e8188f24c1a3b2c7350ec938b63b491ee9c4b11ec77f4e1d806643ca11fc1af05f508b611f822c8fd700bc3f54ded8b3a4e824a2d3a91289372620b90869b3f09c49724d6788f24c7a5efc13d17bd2df623b8b7c9a6b125c9a542238a8a088a0cac19528212fe600a912a81c7038c876453d818a2fe206ac48d01a914e629e85388c9b123c3264cd9805e448a631c46d2249257638484728e7705448e2433f8e760cfc6cf8cd921790cfe4ae8d9f1cf6010419f8e2108ea109436a84d719b21cec63191c5024e05440af8edb09be359c715802f099602e406487df1d1a214490c8d3524724c5470e4d9f867e112c7104cd98e7603c46314bdb846200b48518e810f96002497f495d99b22f6c6f6873b18c6257407c8dc892bb0cfc7bc8e208e770cfc7108bdb0e7609bc94d909d19b11cee19f8e2112ba336439d882b1c391cee19f8e2108ea257466c90ad024e52c469a8bdb1bda013c7578e2d053a389424b8e2b0e76367c813c0ef21991cee19f8e2108ea42b409394b10e7634d2712cbdb1bda0cfc71094b11a6a257466c8eaf1c5a0a740278475215a049c01e844d084a3bdc2a08e25204e38ac27292a91b3e1cee130873b1acd409e19f8e21089a11d426186771dee2f6c6f694b11a6a3abc716829d1e7216bc6cf8e2f07d245247e24eaf867e388423a941697bb16648e5495d97b637b419f8e21296234d4044844d08ea3de414a8bdd1e724b0c7158eaf1c5e38b414e873712a20fb44ae4bdd867e38847bc8dc9006a367c92680910f8e1f2c7468f2b067e38847bc8dc9006a2f6c6f694b11a6a00f423a844d084a135c07780c9000e3ad4716900120ae38725edcbdb204e38746cf8bdd18c60cfc71084750d2e112c7bc84c31b92125c01894de97bb0cfc7108bdd007a113496386971d46095c9cb5027867e)) (q (ReplayFast.packedGroup 6 0xf24046837d195a01145b080f9151e0214253888917022e0c6a780431f7617ac7ee922d16cb3e4426d8f1723312a3e4448d0a951b03c409e81311a9a00cc13a8a8d151e162424184af10d602847cd804516c334347f48d5e951f3604686914b1abd2a3624392591f4216842c481711b12213c6c04a8b806652a2539c31d063206aa538ca8b14e61d745384a8b8ed21d8c5454a75951e29d43b98a8c9697186403d4b49846200c450c4b4382ae0a2404a490f8e06243a2b7c56f24dd2cfe1e781aa815b4fe40c3801f01592cf623a84228dbb146c36e4b39890e028c8b09310966f38947154b318d2e34d2595c03121f12c9e293811e964b160c2899244963b1a2c12b8fa905f12c6e26b9318963300f47b14b17a71248c258ad46919651efe90c81810a3202e43df87d495e709bc13a8ec719652bb60ad8d3295b3125c291847294d72a541f68aec948f1ee40d34a458f8e428a300d31521224082030c0610c0210e2521c4a70a75158e24084e50b12158a3c4c7891b3d286602390a10c1a3ad24d2d3cf1d752216434886d902e367a412c4511e311e4e3e787b51b3d1b362ca836481fb036407e46cb889e210a35ac149248514ee2a0853b0a8e3cc2358c4a728551aa676394b9201914e626e85388c8f11d422584268c7709d43c9907a8a673d6405741f183e21ae2262c2b1045a129c345824b1fd23c4417380150042517a171cebf00b20b8c9da823c878300fc04b42eb85d60f04750846a89730f4452e440f881e1b341e5812088d71b0c1c1830088ab1b2c9a2421d807a087447542ed822e0bb2074c0e923f5108676393db20190db624a8447097d0c5e272845b08aa162418b88850ac218f432391eb229e10ba18bc4e508aa215c436863a85f30be402a805327fd0be603c807b048a3a2a17bc58b29810bd6317848b06d9083605c902a8383092c10641ad854605ae01a82791c15018e5e08063020314f401e802b089a4dfc7c1802b0d520c8c18b86b704ae1b2426f4063978214f40318825163a07040158475098a2eac080896f235e2eb2080d0b31729018e29e8bc102d6018c080411d8b5e12fa080c44b08ea00ac0808497098504061928b1708960c8459591e7098a2c942728101035a2c640c08a3c82032cac58b81c1009e13940808b1b17be409a080d1e71656112c35886a906421adc7c7825b28022ce43aa8b2709be2cdc26c873715e5018e29e8bc1089605ac23a81c100561ad43548323062e0c9417a82f902023e3c263937f12de130ca1b81a90b6e018c23584b911b6108408e812303a2049208ec11d09b2263a080c53d178205ac08081c0823b30045b78e87170904061928321020206ac08e82f722e216643e6881d09b2051417a82f9273a14c42888517024a2e1a17bc325064206ac5ef82f7167a14cc5c38e7116e114ce8828b611e3e3d5a08ec325064206ac5b28b9d23a22e6459e8e8716f50406225847500560c5c192849714d612fc2bf85af020204742998b65173241ac5cb4533806a14cc5b790df16d914ce0798557006a26945f2848d1f4205c40b9939a823b1aa418b81a90afe00d42998b651732011c08e8b7b0ad7145c8eb411d96ca0c8419282f505f204742938127024a022c0b8856b0f8e408c746913b174d14ce2bf803500560bd417c80f314862dbc5bc814522e24b943e68e03103a071c0b88a190a664994a238b6094331ddc3b98a18948703cc2bf89a51486049c09591451709290e079857f0aae290c0b8856b038e408c3fd8c071d1a4caa521d39b02e6273a4d2c557028a45c43e68e03038e05c40b98bf092df16c4987496b85ea0be4293925292cf00b449cc9390f962456795875981724e82320c2ff26c9180e17f891a898b00ac9bf42f796de2e6459391051801070606282f7168a112c06282f700562d1423a8eb3098a29ac5a586b50d620c8c19086b7064a4dfc98f84c7168613d45ac86030eb216dc59f81ab03821902262c0c505ee2d1423a802b05ea0be4262817103822cfc76d9437024a4802262c0c505ee2d1423a84c5084a00f458a8b4900564dfc26184c71686125c2bf927b169519062728a45148e190452144c58d6e1aa426f42f78d521adc020847d17520bdc29e8097122a13142a084de898b00ac1918325098e1314226849b00c52456225842485ef00ac9bf853c85e711dc535416b88ea126c7a3802b922a2f040b5802b04e22ec20b5c02b05e602240b542f3805609bc17b82f312d618644b3821292d700ac13782f705e6082c4b3c03f16a1245634b853c805700ac29e464d894a16b40c98bcc8a5b38dc481402b8d2e00aa08cc2b9270900ae29e89150936352c33b86b106421adc1928c1100561a4c3a98c15023214b40c993850b62358c1c2452d97d61adc1928c0909ea1cdc27289a48233126c02e9261232211148d98c09052e3c1440a92391716146439b8c030bde13842c2864c805700ac5f58bc102322d44190832506460c5c56c853d122a19dc3498c1507d23f2c3e788c905aa0a5c94e90b3166100ae5e0811916a20c841928323062e2b646a58c11122a14f433b825f00561a4c60a83e9011a1f3c4648f0a823314f448a849b010a352c35a86b106460c841928479057218dc2648f1123de00548e281190a5a241c4b3452d922a14f424d83211a960c8c15c8f11099200548e281190d62) (q (ReplayFast.packedGroup 6 0x3b341294ac1888220542fc90e8957f0bfc9e681fe89fb4a2c22991cc81a32b0c56084fd157d032e06880030195297626d854c84530f6c114475594ba25743aa4bdb806603d40484bd9852e47f21cec39d0f1d1c6e1c1871a96c705145b140a782f6029a5e3d46f19e52ec602792a88e3b1c749a04a6f863a3cea458cc3918f631248a48c308e371b0c23588b10e350fae97c85be85970b2c1f543f384f60cfa1dec3bd07e5256e19f91f512b629ba5d6c6e30dca1e825d5c29b054634aa379c6f30d712e5e01b8b96905f11b44174a85950a49fa5d4c3db269d0f360eb83cc8a3f19fc28f4b8584e6503a1fbc16107ed1b762d586dc85eb105c17a4ad18936530a542cfc117090e1e1c38a848edb1db45684ba7826a2f625cec497260d17962f290848f0f17ac92e466988ee3dda116c2b3045915be226866889a313442b74061893e01821e8c3d10f0d2026041875e81ab00b406a47a5a85e1e92061c8090185019e00080668c9309dc3244b99893e510a5cbc2831cfd2e5692f92389727118c6314b91a8c63e1a5c4c44f29892b4633b8ad09707050479749498b562522096c03102592dfe0948f20866f096c7da4235866e08d230fc3a11f8d0d161a2830c8477187c108423784760c4c11b42bd87ba0af2235c33508d52d9e01689031efe03525b1c17b1d1d2d8696f824096173a34428945c8def00b437b4b03a22221ac547c0a1256108e62ce823894ff42544334a7b801a07e253bc2751f9a23c253ac22f01d601da538c1eb04624072520c15d23892896252808514431494753417f863a05fa4eec0571f9d26ee88c850a936b00f4230852310664f4421249a9994204d4674451f8cf2384a1c0c51f1c5e0e045108a251375263e53c8a7709fa29ea4c6c18f1df5262628b813509ed25de0a9894f83161c12453c3e727812106244804f02f6028c8638f0e907b3f148b09230905b51ec4c745098882408a282cb0b29363332168c3df0cee0b4440f428b85160252281c5030a0a142453f48139b2a16546c9478595e6366239fc08700a64f7a1e7c527094a2d9a1e6c5410b8d0c061e783cd1e2108d636181f70602204c11a469d8a8e10521a8c35101b201d407f43eb877e0faa11ac2c30469194e28d85508c8b2574329463fa1ae02d231ec97729be430a2f0c73f276d0cee01a9216814f144c243859d0c8a472431f863d014e47b42b24239890e3c342594219877e086419d82388bbb177434e85e08ee7512c6cf476584de4a6c3afc9dd114e330a334c03d1f05173605c88408a3f29c453a437d88ce11842604131890e523a07ac13106fa03d461c445996022c0c3b98ac687ef16e474840f5905a03d45b0436186c20eda0f3c5ad171503d60a48131027a3534585851f295a079c81a80f516fe2d8c5c18459260216b45c440f58a3e049c0a48b0b0582018c2e680f483cf052419f80f5029204c409e8d4d1616147c09382c100c6079c41e847b295a0ffc1fb86e517262d8c2d0894f0b5a14fc5c4931326022e0a1fbc51f0582018c07a8b0b024e0fda2e6c33f07ef00f423d844f171614fc21241e78b72079c393840b03c603dc1fb83d928910fde5bf8fa7268503d60938149026204f46a68b0b0a3e0b0403180f507ee16e40f181e7295a11ec1f88a4128910fde0938131027a3534585851f295a0fdc688847b07e236149808fbf1add0fde0938149026204f46a68b0b0a3e0b0403180f5006619a42e640f585820ffc1fb8b7f1a1211ec01e83f101ea38ac22193011ac919a60938149026204f46a6851f0582018c01986e30b421d7c334803d089e2c723afd08304de4ebc19f4669a95a2e441b245cd8b9a19a4a568b910b421d7c2d683ed04ae3ff416f867704de523a334c5a10ebe16b412b868b05ce3ea43c286630cd229748cc475f935626a43b989848b9b26343b2868b131a26242d685cd1c5626d46b445cd931a26242d6857f0ebe52b412b85cd172212cc4348f7f011a09bc54783b89723121c2428d0e8b9b2e444da8b890b992e465c885cd807a113c07a451f972a2c2c09e81311a9a052409385cd0a3e15fc2d6844f108636246c08d530cfe120c5c6d1b1214517362dc851f818a0cfc5c68b8a88df11ec98984db09ba4d6c02b8443007a119c237851f16f640642e686b8972b04c46af4b8b88f600f42278fb9084a178c2f484db1f224b7c2a840e5807a113c0724b879efe21a49034b6d84f2386a416c14b16da20b25c2c475237915c62b880fe96f313942c5873729552db61be813d026235340938c3908ee16dc22892c3282e3b6c2608467287a36246c38d811da64e5a1becb0b06fa04f40988d4d16da35d49a680f100662de47f64b819f224ee25bdc6e90dce10d25bcc7bb1ada46bca424b718d2e112c2634b6f89ae143a5b6cb0b16da11dc09e81311a9a16dc22591bd1a192db61be8b61826235d21bec37d1617052c416c0891059175e23d851d0a3e3ec421184dd0bad2c2613f8bda8baf119c2368f910bf2175c0108438959b4acc0514a8d96122c2c3b98acc86fb0df40a48131027a353419f80f100662d846b692bd009236047fd85ad0b422a325b0cee528d52a3e1e982de86fb04c41be8d87006602347bf8869029204c409e8d4d090a12d4257857f0b120cfc546c47b1b121b746c043c98756510416283c886fb03c40988033151a) (ReplayFast.packedGroup 6 0x13da74bc2b11fb6403409392af05cd2afe09f8abe9d23128c8f288fa9d0f15e49c085729d0b377c0868b2b18f539fe1f193ea9c6f30c46dec2fb190936d673282fb1a8136962d1824f096e2c2c3dd4d9590e2200c9e04885910a4bea454c2ff09b2365227bc14109b203bc27b80cb1152143c476851505fe1b026cec2ff0195365607780ca9897221497e4c3f87c64fc25b3c4a323c63adc2394b158072257a449c6071f71216e7b08b88821b04346d146e7a3564d02256c28528a1060e33b878e821b12b40c1868b10b6113ca56810d0bd6210c7dc845f08c634743738db2821b12b40c1885b1b2a04344494a7f8b120d92449c68b295a34746c79301006a36dc58a878f8946120404683650f8e15fc54446e794fe4d021a2c7450b8e081a108c44f04ae00f42f5820f250e0844142878e8307216c256818309560d146ca844f095636ec68e804f0dce210c6d9889316cd1b9e6c7946917d51b8e37386e30c4d12b66cc885b1b2a113c256884322e636ca256c85b089e00f46ca8275095a12046c780351c360d9433f85950b1236f46d98db708f62bce4a484248f3736749b782510bd6014c8a39232895b36540c1879b095a120422788431b322bcc65594d91b6512b66cc82751b1e32ac256479b890230fc62582750f35006e01e844f0bd609446ce936f00360074919834701f936762278e969b2b04346594d6f8a4e520c5934c439bda36d25d1c8690c773dfc40b863a973709dc7fc496da52652823dfceb910a240949f98554821b04340c18b9b08fe365439e809b0f7e35bc62147bf808244ac763809b08fe1cf420b8d4d04de020c68e8d8f244625b402781eb006e02e45d187b3128e1ed43df496d9a3a25b46db4d95973622b442d4d8b861e25d26c2c67d23151bc637890629adf362c6b28d9c9737216c5cd8ec70512174c19f8d8f1acb0bfc80681271d8e09bc23e8257089e3ee403f92570bb203ac26b94ef294a032a5d1cd8f180236ea5cdcda317362e8c6cc4d4f88fe056405e90b6995313742f48a86980f113c56b4be5861e29925d2c5ab0e42194a5d1c9731b652e6e0868d1c970b21a443c8988962f3a3475480091d6925ce50988939d1a219c9a0410d83060434a568c48821b01344498ec7201a09bc42d905f234605c414b8973223e043421049c586b22712086cfbb1a9a058c09384a701062e949118a4301722a1c08685e70fe63e443da91990c5a09a24b9c89310b6417c0b884a7226a0144806897302ae353458b90311d1221dc4c44b17809a2e6c072497392e6216a50fc14d1649271605c8f8a915b442c210489380824034449912b02c635344568973a5e23b1a456c183187e312c6208b171709224e6d1885b1b4a36ec6cc910b082e40347638db31b1e0a344b9815717c9216e0c18c488ff30954a2d44c58bd613123facf2b01951efe316826a8e8f18bc28b83590fea0bd2320c0490a36213c2d58641205914ee23f8fe9002a025c02c809b094e0ac47ed868b0106146c51281a111f63cc429d8e73150e0b9c2f491790e5901b60188049082e219c177886700da214436f93548c8305c427080a31dea46922fac6e72871172e15884a7115a013418a82891fd201640588fdb0d1612ac3a343159fd20054253868b0d62026423191e2845b0a249064183830608b40188da3062a32ca1e3c03129990c56a7594e68307060c1168031180e368c02483151a3a0f1c1378289180236ec0f580830092105c2189301102e1eb46db80b7128e18b413583572446056469943c7a6c601040188095241a0274093833f1a9a02e43204315830608b40188c071b46012420b89c51b76129c7ed809b143e05c419f8d4d244607ac09980b9207d08ce09987be843709dc5f54183a39e36ca06bd1c300db00c40248481082e21a4433886b1d1a21440508e9922724d548d2806d04360f1c06b8233062a20e43fc88930bea172c42d91c90a2e060a5cfc27729dd2d9e6dd82fb2252347225ad0d10af908b66038da31a9e32a425a868b045a092c160848119662e8c5cf8d1d005a2d9c069826f04f644cc1749467067d08b6603868b1b4608b415884a70bd6092c711804d196600b495e8cad1b6e240c13781c11ec20b8405a834321e112d66038ca91a9e368c6b28dbb058232cc5d18b9f1a3a00b45b380d304f612d419f92bf1b79359660389c51b7532a66a78ca9005a368c6568b151205353e60385d31b1d352e15183aa8fbb1f7445c4d0f8902470a171c2870562129c1714c07980e3662684c51d09b6498a603cda315e6301c66b8cb2980f301c33f8dbd195634246d184811a1e363c75687bb10a2469498a84e11b6e344628d91769a1f3424603867f1b7a32ac6d185eb150e25248d78db69a1705247f54c07980e368a684cda3005e2a946d94cab8cfa36ea631d173195530560178aa58b2a2a92604c02d04ea539a552c0f11549301e0249169116930061378bea97e345649944747a2f20b9c12a8e7321e21d1c2df8eec97d70a8c7428ff8868305c40cd90311a990a8633e82f081a7011c243886710d63a3405080a5014642847f682a1053e034c1a04be58a2e35324e2c4ab0f130bec6d14345a95a4f5c62542f1853608c4138878885df0bbc17887aa83771b641a241b79e564f320d8c1b1037606dc0d989c497bf1b547b44ac3a67a4aac8c6856f0c16)))) (q (q (ReplayFast.packedGroup 6 0x1f0c3dd80a1100e205c3d6885110d646949aa84b709c207b405a82b119a102d605b851b16aa13547d8922d002a02e405a819b19490a9610d812f021a013429d85a3226e33fc5aa8b4f16a6330c67c88b108f6309401e844f1f72109426b84db01de3ec437c82a51a0216ac4c942a58b461204a67886710d63a34428886122723a6495a921d0aaa143c0bc82a509c617c4376869e8a77086c0868cc3192a12ac67f82fb18963342299c03d220d11768198c1c843704bc10d845d08fe020c240810d009a12ac299853b226e302c654860318fe113c7dc92570bc6135c26d803701de3e4435c863d1e2e360423981590bb626aa301c09f006203cc1278fa10f7a05c40b990db0fc2056436f8a2f0e65176e5c592df06c617143a087128a7744dc6f14533821a11740268533165614ec2108909295a30e499d8c7e8a7732a408685a308fe01342558d4316ea30c4272844f1f72495c2f1933b01de136c2768d0d0d722b6c4fc81590df2171429f93c9228e1d3c516875b15be2aac56e813f0d8107b60f58031046209c43d881f90b9207b4362889110ea176a299cde3235e14cc629445d88ba0434026853b0c060104210822d14ea020c28d8b35195207ac01b9029154230e426d8d4e8fbb1f745094603821a117429d804f082e01340188041084208b419f85a3049e1ef43dd87c110a2380c90e84e1114e28a229dc0830a3601345da8ca915ae2a8422784db18a639c46a986df1a9d1176086804d08ba108459580410a7608b43018a75889e1a2c12b946315ad180e07d8ca901de180a29dd00d05623f6c02084a30d1614ec2d58541263648b4304925688bb1204026842122ce168c257887110061174a568a7488bb1a2c6158b1f1fb63a5c0cf845c94eb113c5b48ad694533444041851b182e32a40f58aa10f5a136c05b84d492132fe47f44603985a0c3c30148b985821082232d4ad084111760d08e72843704bc086845d009e119445c89090136086a484c8b9116224240278c5d0082113c92b803701de135c31e8d5f180202724d5c33f061e04fc51448b988fe168c27b8c53089e22e227bc02f09ed1196027847f090201346f28c130b4644dc735851b14ea32147dc844f24ae00dc07784d709b618f47d88d8702b226ac23284b70cfe2e947374a75806242d407987bd1f421f840b881731b0e056436f811f145f0cfc05b94ae921319f47e291611a0d22c601884f7a16a45646d2445d88fe043422e84f7116230c422785a31173495c82890ac916312ac21094ad1b7919262d18c5d0adb19f41f18d95096d1176086804d0956349c6f282fb0b46371433e84b70a6621ac62980a11ef90f9e07989fa874730fc70a83e7067d06e601b8648825f04bc02781b9021a33cc6618b2b184a00f422783a319a2103434591372682452459c8cf910ce32940b884a30a4e42542318fb9145e1092206ccf30e3a33fa1d1c10d198633cc5958c25089e167402784ab08ba33fc2068ca5226e4d0499b8b3919f2219c3a281710946149c428921f0af904be0dc810d192a0e8c67f812f021a33cc6618b2b184a113ca56859d09560a3c3af81eb0ada129c0868cf30b3a1204255852703363f6414b915d14f221a42e388170e8a09942be835701c604922b6c5bf14f104be0868cf319862cac6128ca5295a1d7c097844f295a0a3c0b38a22874733cc6618b2b184a52b4668859d11090d163a78b9085a700e40288e1712120a5c0b882d314ea071a0dcc1b9068a0e8c2b68973021a44dc086871d229222e4227925708fa3ee402789ab1162149c5178171167122c64588e0c945f178c02684ab203e128c31a890117be434a4d5ce1311632d0c45848b98d52357a3eec271053253c43ea456d874604340dc859d068a113c92b84d70ada371412b900d00fe1aa4093815701d60cfc9a086e190d221c443c87e1100614dc0658383039915b6227925709ae013c2ce848102821f7447843a383720d140268533021a16742558abf074622e469743a3895604342ce8abf16ea113c92b84d708fa3ee42f4804d135619f433f8d471a92050401b8b031a1a0e441d1833f05fe1b821d1c14124ae135c2ce8157012a137c07780bd07162c9451789c3023e0e5c1d18d430ada3d9410b4b03a79602e443d8f2b17052afe227803900a2264c2df819f10c926ae227925709ae11f47dc85e90bb2167424092d328ca21a45ba88790fc2201c40b93cb1a1a1efc19f815703d609c46cf8d47028214c4821845b1a8609ac86a8357071514ce23e8d27176a113c7dc94ad162a3714a32867d1bc906e61a2810d0a66377c0dc8e071173403435481571163359419f47bf806e09f455f4533868a14cc08641ff801a07fa299c039009a12ac6028d41295a0144703847d089e3ee458a85331e3a399425286190b7e19f472f8591134d13de595810c868b043474284f716060d1236fc15720190d160868c53009e1b7c1a28c8508ba31745a1821b84360cfa370c59d09b203bc45c87e901951b7e04f88b0868b1b7c62e8b430d160cfc89b8c7f04ee11f42558527203e128c316934110ce0d143df46df858240349e18ec68b970ac42fa442f8dbe1b8421744f7821a3a14a13859d0956314c6188b3509ee317417d8ec7190a0a242e5833f190e171c3978719135513de086859d090212bc434886b10e221e43f088611006) (ReplayFast.packedGroup 6 0x330c0f9845d118e193428d93fd0b5a2124a0680591df63b3c6b1445d807e33e20f9c03f03e63092161c42d016a229c03a845d058622020f9c4e5118501d62538085007a113c028912f1216151446a818d016201e403d86ab0d5a02fc0f9807488bb129c21680b5007e120465f8595095e219c435885110be028447f8cc1213e117247fc513262a158c60e81711215230e2408ead20724692453c03f192918f60b0863c910300fc2408c25192a33e41188ead0062064c95187bb0cfe2144680900724ed0b0e01f8cf3184a2fc4756418383060b0c4408481085a11ec01e844f1f72109406293011186383445388f9a1620432461c03f04ea4a42453c4a30a36136c45348b1a4520432453c5ad11f63ec43a58f03131a15ca440c2c3030610b405a804f007e11ec01e844f1f7210942f484db018a33445aa88a7110233e2453c03f085a155ca0384e50b1213b433f8adb0b723402440caa11013202414788fe8587220416188039b8a00d413c94e718b90b0e44081831006314c23d842d058600b433f90e3260232b4086890305020cfc6f386dd1bc5220601f8cd1085a02d401f81830f62309401f804f090208c4756803124121eec0b88851234a13847d188c319f1060e45388611c0e00fc8ff8ddf260200d444081831cbd229e8b9886090e309fc01a867f0b3604c2430c03f19a200fc4b98cf28a4711842918fb11f71200e83090a2900312041b2878f243a156c63c47b390d221ac7bf80a112060b3447942c3805a120495088b51bd6219c1618aee8f6300fc66142d3a60231fa01fc2d3220600fa3d7c7210aa11d3e62e91af1c191c768098eac8e272dcc8c285ad0316038c32d4623805e4bd2169c089085a01c444b803e854b3614642421b894e3eec7ee85eb16ca10aa01fc62308fe00fc39e821a807f00fc38e8d5e807f1c4c0d78089085a02d42e98713035e10b404480b5007e0314311847f221617ac169842b09ae0a923a3c7ab17ad1c4e216871302191c762168713021a188c38e821b25d20cfc1f1862325d20cfc024842d021a03b47bd813f0f82380c2d181cc8e3b1c7410d910b18711d0678d93f68e3b1c4c216810d0c46086c974833f090203bc2d192471cfd0b4e974833f008211fc0418b3505a617ac99d842b145631fa10dc42d0e26022410d47139d92188e044842d0c4601c2360c2c10c05188e36086230e26442c6ef47138c4635ec01b86c11d8e09bc806815d0c46105c05c8713295a0cfc6a081eb06b21be602786f88e2707d430146c18082188c20b86c1252a3b1c2e9833f1af631ec1378ddf009200bc05c835903d61be62ed86f18f66116c94b46c18c4635ec23e8623017231ec7038049005e29c46ef91c7067e04cc2f58f331f3603c426b8f428c7b00bc02480b9082e07ac3d9833f0f6a0d642ed82772915188e36086a900821b0494a85d30c7a1bc423e86231aa51bc631e900d024e3f2461c46c18d82022421680710c7a471c8858c39067e1bb60a68fc88dc3167408646d7806e053413e82ff14f609f417f901a8d830224216860300e11a7e6cb833e8c931b5c543463d89022e148e14623867e3ee422782ff0bd2362a301cd97267117c65948c7d20e630ba2edc133017207ac1ac87af0fde3ca229dc04f0de114ce2409120851742b4823812704de0a2a287cd2f18623ab469344f78946288209dc13b0e8d0b4e3248c84854b012401780ed09ee3dea038c0b5003601c20f6c68f1cf904be1488b8880e302d409781ed00e204342878c25009e1204255911122be458c83e886702e221448d284e1194a33e4251852721a501c6086850f0902457443580a1016a07b408682a510d621844338851021a143c2ce80b5025e07b4038868b049630949aa85ef11f217ac23186231e661bac169407190e2200c43580a110ce2144086850f016a04bc0f68481009a12ac2f58c2516aa33448d2935509c217bc079931500e233e4117819f0a661a1c3a286230cda1bd487a45339a02171c476914d2945143e05a81ed19e50b4e0798b6e851721c4401886f1192129c16941ed821a07b423e859d090217ac8858a8709ae457443488792796509c61c897b01de0504370833e83db442c2e985eb18f6381c543804909ae03cc0f6833f0516055c6bd8f7b005e13de7a090c283db168c0248f7b10024fda097c12f016a07b467f833199e61c7464a42a59efa306a0f6c10d03da1204885915d10ce21ac74680a1054a44a48858f7d18610a96240915d10d602847be8c8483db04348858e651a8213dc63d412f816a04bc67981ed008604342ce81f5095617ac67f8c2505f6113c028825119a24a1c03e92fb09ae03ac4348871028221e43f0880311da073429885370196145438d41ed821a02d4097942719e504be086812f08fa168c24085eb0ba6442c79984d718f632148ae886910f24f2c61c897b0c920cfa097d167021902d6086812f043602d415241a386620cac0d18900816b013405a81ed192a44dc67c44e3a27e33e226ad137198107b60268cc308f62cac5aa8c95184a07ac01e844f1f7210942f484db006e40a486a8ca4816b02142538b55198611ec05a8cf9227e309401e844f1f7210942f48a430a722e2c4d540b588f62d540428a2b016a14cc61240b5810a2d5451584a708f607ac4a3862d144a168c31c8481082e0124018824f0f7a)) (q (ReplayFast.packedGroup 6 0x33cc9828c24854310b408682a1007e32540278cd11b0a3252150c2a100da210c2278431807e12046128049235e3e6c67c8a0d0f750a8601f806d19e633441508c25081b113ca1142a18cfa120445a886910de219c44c8851234a138420684a503260a82206c03f082e43ec67c43c791ba19dc5ec431180324892150c62f0536372432585110e6a15f211bc5890ac63bc425b41f78d1e16cc1ea41f3909e34440b884e1257244e20c1c4810faa214c4349274811b0314240808d06ca1e3c3e3857f1d1a214474c91390aaa487414b81710ab617bc7368c0b118619b206bc58306c901b60368236819b02e409980ce816b02dc5b9406d878e060c15081f7085a07cc05a81af007e1204066831101ae01b489940d7807e12045ae8b5f01ae33da188c1f3085a02d40d781f703060f1c15080cd062219dc02485b3081a0f545eb440d807e12045ab8b5b01ae33d21eac4a31511033623d85ad0a3600c401f80cd07aa16847cf43d58092340c25190871f35033601884310fc2012401f84810c821b7466d80f11f360bfc7d092350f7605c44289109019603340938133016e2c9c65343c7830607dc0248f9b0f76028458594ca83070a840c1842d03e602d41e3803f114e452c67f43ab8a3602148a584a5033e231c32683ab08e50f1e0fb81f3078e00c401f8aa519e50f1e150842d03e602d401f851b0c72325404284a5033e231c32691990757358c38487c8862300fc45a806d80da33ca157c6791a010a860f981f7007e46bc67c426d8b7a269a0fbc1f7046f00fc0f98cc283ef060c0f9803f29b607cc01f8c25030607cc21680b5007e07dc64a844f05d210320fbc42d03e602d40c1803f192a113c174847b009e33fc0fb8bea83e748a40f9420780320f520f9c1f303060b04216810d00c609b4103802d195a08dc8d38dde846f4c0423d8de3005a32b4045812707e2146c66b826f009e10b41d58f9b01e203d40a482970f765104043871303161c140c2867716162edc6e5835f0736513a103c2a1260210b408681831bc6146c2d682070066022c62981490582095c227894b132608dc2d08811274a212c1888980840f12043e38f7f1d1a081c4348cb91d32128c899829718aa51246f4426d830610b408681f3054210b423d826d055e0f1c0168cad1fd6049c6938de30a3616b4463819f293d0f1e2408b1f185631442d68bd3066e011464f8c32855f1204a568257089e4d0c6929203008a327c5b98d0484db12041578533257a16240048045185612bc7f4886918aa205c18b8833186602b413693a6855f4d0c022853283e707cc15786ab22e609e4216810d006a20f466b808d0f8e3a3489c88511efe386c65c8677100231f2157c1f303060f1c4589173295a0b040318035090210b413c808d1c3611743d887cf0f8e31e408687b510a2064c25285f1015e538415748b1a2e63502401c68b100507ce0f9842d1161230e45f8ff3200907ce0f98279118507de12b803d089e252c03f842503ee47dc4ba48c3806a120404683651bd620f466b87c70cee2c2c7468851227248742ad8c850f1e31fa440c52107ed21b617f8149019520f60c18257006a00fc240808d1bd61f1c33b8e8d1d320a5ca1842e98d160b040318257007a518c58e41f383060ba41e381f28f5b1eb4060806a83e752b4160806303e620f48a58fe920e601142998b2c907b52b42408b35190a19e464385b9066e30e44198c7f03264a340228c9e9067120420b8589062e43f42574803856217d483942e983060f1c61881f30cee0b04031803f085a095c23d803d089e4d0c6f784250102518c58e80551f5617a42f18b9105d23e4422a83f7052507ce01a8b6c83cf03d49c3418383e6060c01f8cd0830707cc0c18e1303ce07cc40191731b81200e0f981e7006a00fc2408e070b2a1d7c1b246ab84f200d43d841e783e6200c0f986ab1b8a10b40f388b08f63120491341e7806a1ec4141833f02c22f047068bc503cd1ec60468f7f1c1a427c65c8d2e8d5707cc6e2803504f211720f9c1f30d5609fc01a87b10cfa386a287c0510a1d1ec60f986ab0306428c7bf886904fe419c01a803f090210b43d8847b190a113c41985e908ba44cc8588e6b1cde043436e829517ca0cfa3d8c27f006a12041b285951cc91aae0f9818315163792150d1731bbd07ce35587b103061ab433e803f054220f464a81f318491ab601f8cfe8d571ec40c1803f19e600fc2408595095e21a440b8d9f19fd143e3dc82f8858721b43ea41f3807a01442278def169626620c1c1f30586060c240842d0a1e200a2a6c03d089e22020c1c2c3030634ba161c1f305861204216854d006a09fc35586ad21463dfc434827f20ce00d4240842d08ba44cc1b285a3021a508463f488188f6129c0428425084e13742f18b648d57153413f9067006a120421686ab0d5b0d942d1807502191aae24083650c7b165463d454d890210b42878c0918a5143e03a88f8858707cc0c18481085a0b0c2878d27006a428c13f8f7f10d21174899803d08f6113c6a48af31a85143e69390a30f96028428742c3858600d413f848106ca16546a0445d890229fa161d1731a4507ce0c1842d016a00fc0f98bc1191a32dc5a0808500ea307c0248031154a333423d8533199e146c2d68a2b0e26153431e8c9c83e710b405a803f114e021403a82c308f6) (q (ReplayFast.packedGroup 6 0x3d419f92790a420a149c1818503de0cca046c06d0bd607dc23d842d007e01c4859810d04ba07cc0ca808d0a3e1d3c70a8cd70dba3aba0fbc06d0bd6097433b842d007e01c4859810d03e60f54703824b285207da0cac0c507aa00fc038806d085a07cc2f590b3021a097433b81951fd6240c09386fb029203d4137833f046e0ffc9c1824b05c2388c15882ab27f6350212ec071007e00b4024806d0086120420b92a10fa212c46f5822f10d221ac137820f014207a43d642378086381c6978bc5066107de19f81951a1507ce0388c09007d0656038944d007d060e0fb803f885a01b4046803f078e060c0ca804f00e212046428cb91efe092c2f593012162327c7e58c7f021a30e4137908116e5060e036808d03e631ec7dd8b35032a01c406281830faa1f5c7bf88551c3a487461c84e1046e0b4a0c1c481054a12bc2bf808d03e631ec0ca804f1d3244e40b8825d10a6060c90e8c7f09c2146c7d242a5811a07cc63d8195009e21a44338e8d1d3244e40b8825d9efe02340388417085a00cc4508fcb1c3a043412e8c3922a646e20f9c1950dce01c201fc03f032a013c04682a4807f00fc04682c518ba22d433f8195011a321c0f982d2858b023462e933303290a961528c5c807f00fc0468d0f18f500fe4348f7f011a01c401f8033058a022a0cac2cd011a01b424084ab085a0f1c23d8c3105be12bc0ca8e370756162463f4195810a065216fc08d09560b341e38c3100e221a44378f7f11320fcc71b82ef085a01b40468c8508f60a141ff824b257e50a416f8c87075619dc14b862f1f5e31fa1f9c085011a01b40cacb3508f60b040318194878f023424083c710d218f425743c7811a01c48d48c7a866311ec10d42cd859a3dfc434806d008602340628d0f18f611ec6188b3518ba0214918821b19090bbe1f98fca859b023403892eb18b90b1683d8cb085430b341628f970493183474c40d580e200b4024806d03ea120420b87c70f963dfc746885105de02844348e99085e23cc25882c901a9030603889031fd600b4024841710ce21ac74680a11d3201ac12e80c10f5507de8ab8070816b17ac42d408d80da02d412480710d9617ac046947f050a3d849a1408d80da02d4365808d00e207dc77c8cb883ef52b445840b586620234038806d054210340fb804f1b0a02d2150c08d00e20a848b98e06854301c433e925483ef052c6a040b58296381a046c08d00e207dca5680c500da092421680b5078e351c6099301029204f407a8e6b067e04340c582a0878f02d4036807103ee023423d8249085a0f1c086814901ea0cfc04385212852237432a865f08e50f1e038813d011902d60468071016a052c73240b5885a01c40fb808d027a0434036947f0492237414b828526f619dc45a88671d1a3a642aa408d83ee52b40468d47009e01c4240842d0066022c3e387cb1efe21447958869078e3994980921b193e490c5ea8e6b021a02d46c343c783ee52b49a08d46811b01b40fb94ad049201c4240842d08ba043421983c7067e00cc92a808b0cee3dfc434913304f602321e3c06d078e50a2219c06d00e21204019924324aa16242d086771a863524a1488bf1fea0cfc14b81371a190f568b9807083ef01c403681f70b7a07dc2b18e1283ef01b403883d503ee052c2f341f783ee10ca1eac43300da158c1ea85e78d96381a1eac0710902490c92a91a70afe160c33b87c707aa38322b1c07120ae10ce21985631a8d16f60a586cb1cc9158e206806c886701b4365844f00da17ac94384d704a201c4240842d0066155404592550f8e1f2c33b88511e5618942f78433008a001c7b588ea8aab031409e814b021a3504602938a8a672c4c75f445da45201c20fbc04f00e2120453b407188ba00fc0fb853300e107de01f81f7192910c62d1856c83ef10c40fb81af007e12ac2aa82fb19fd1556218803f0aaa33fc33e8cd08aab01c40fb806d007e341c43580a10d963df4612445d8d5a10c6218807100da3eec02181f7035e013401f8b550d9617ac89b80fb184a48b467c80f309b62314550443180e201b401f81f7035e013423d804316aa3254042821a8543148423d8043050a056ca2a87330242179c01380bd06c63d2a11bc51b08f6021c86a8a2b24c507b6042847b032b010c10d4071885a07dc0d78070831f0654205942f1a22213c9f0818f0dea0aac9c085fd03d907de11b804f054210b4086803f03ee117421885bc88bb00fc036845d03ed10c6980823683ef08dc01f81f7223a33ca0fbc23708620a84216810d00da00fc6128cf304924c042ca934119f221a443381f710f23a346808e99052e237419f871909b252fa11bc4310582018c03682a1085a043401f8c9516aa452c1588fe91fb602c48cf8cf900b205c40c38847047a329420282e70a3219dc11b4431807e10c42aa856319a116f667c8f9b0946146c2d690868ac7013c52f8bd68aab1554036803f08bb1b2c61244318aaa10b4086845d00ca00fc2188c948ab71d2c83f45558aaa00fc60a8cf28aab218422ec2a1085a0434036803f018a1172280c5011335117664a8c2516aa4e2a198c6cb00d90a8601f8cff085a0434150845d066200fc64a803f0a6701b4421844f1a963092198c2a1085a043422e833084234d0c227802104220202198c03f0661117622e94ad0861117601f94ad0902) (ReplayFast.packedGroup 6 0x208c40392388183144c060489f924e253484e92c8913722244118b2291271374276830f14cd096689f90971979085e5398216848b113c73d910b010600f40288f1d00f2091412c923f01f906de0a481b68c37113c30d825310fa3b344ee843b08be224a43ec03d262610a422f860711c9186e02b844f0c3618449088fb890c352ec728485ba97634ea425c44f133101f68fb81bb00f903a601380e8908b3f0c7648d81174e397a20dc47b083637ba390c03d00ae110c81a92671fbd1126766928683673834224847b0366395401f8e6d0a7a302c72185b9104e175c2208ee5108a057c8cb8e7b0aa2136c3908fb0908b378c715827d08820a544aa483da52629a2413c47b23e60fdc201942f0bad11260d98e550892397c23e88271a8600fc72187871bc620cc2198c7e906711f43e448279cbe3f0c3e88d81174e31fa411c4410bf6127c96e850884bf0104220825f1cf6495c91c881f8bc6040c1c647d19d8e365c9784449836639543e88e5f18fe33e401f8e43088211246a18811808e4d043d98998889311042508edf247239ac33e848518161124403d1e70bd615ec26584ef063a0ca40c691270c7d1f4672a8cf91cbe1df601f8e43200239ac33e8485202a11266f18595171906ce706877d1caa1f4440388111a86121c0d98c7f008e36dc8ba8c7e83674004735867d089200e46db85a30366515c6f141b39a8639ac14e8db70366207c71541b3a41a09bc0d9481f9ee2209c9fb41b39a8639ac14e81630576367c8678a271d7206cc411481190023952403ce55100211042de4801807e390a3e8ce550efa00fc72187b188fa1284220805d087217e43c3804121d11df67068e551b6e33e43be8d430f62397c01f8e4308f63b946f190a3006a1f2c05087c918fe011c96b47c99f72106e20d93128f63121c01f8e430f6219f47359001250231fa3becdb7007e390c67c8edf1cd6121433e87b11cbe3b943be8de318fe08c44d247b1807e390c2ce8145171a4e1c6f1802d202a31fa3c9c44113311df623d844f007a3ee42f186cb21d108ae220822a80e30aec54c406180c201c23b7c47d25a1169e01885a68ed704f40a08cf4826b03d467a8135194d1d9e0a18f4e8e1745ec3a8870b08e50ce619c92fa89030a6c24047619b3e32ea325c4e515fd183607a8a308b4f0bfc13b85190bb60d640998f290fe6158c3f744818c5e12046cf45238f26428a28ec5a1066300d4198450384f637aa240c89b0c9502a62498181237647b405444698a06169a1bbc76b06ee11a43be876f161d11a61bb876b15a61d9c56742d182a60482164c81f08d20b441644469930e0b1c4b4440d8c1a3c1c76542158eee1d82101c085042a016410141bf88da06fa1e2c5250a4504be885812e877b14746a7434183260d021bac37507790eee28d89b481d3006407440b584a202d203ac40d00e90ba622782e8871b1ba45ef4235871a08d21c0c32308d10976240825c866b0eec1c04219858e0862175c33505d50dee1bd83c48baf11042eb421d80aa087220dc41b163111a61968fb2871311a49a5432fa4c20e2215bc32f056d1eb60eb807e856f0cac15b85f485930b244b147ab9c5638841528e188b1f166c2c78e3a8f1f03145f0477b821a36823bac19328111da67658640854337c466482a11be5134e19f827304f63322074c4d301d113d64cf84f51c5a4ab227acae915ce1d7457240e981d213d23b1cd2b1bfa332c6ac863d892241722d3ca7d13bd161631e85a70b0a524c6d44761859e385231ec63d10fa36ba2c2c5930b0a369a2d3c5a71bda163c6d8474f927e16449ee471d935e26cc3ae89b08e2700649e947059eda388237dca6f2919177644f88450bb9116622c86fb160e1dec56546fb8eee1dd43b88ac88df32a743b08a9e8de3295c52c8a548dcf0f743aa46d78d5e13ba356c99d13361d744cf420983320822355ca8d1c5a2c1c3b18ac88cdf1ba49cf465f8cbe2ad455e465f8cbe0e0c1bc8ab68cbf2a8c1ba8aa68c8324ec4bc8375070625c21ecc3dd07b219c21c3d075023d0dde3b58b0516021da4563437386e629841c38aa906ee2ae21b9c3df06e6298231ed3951885183638883668be30bfc4a945e782822c922dec5bf0abe264a2b1c80d1e56019a2aac59d188d142e1ee9188897303c491744b181e2496222ec483006a10f613f83648867121c8e1915923bd10be0238b6287e709fca5d43d5948e02ba1e3c483073f160c879433184fe04c2177c0ef0a150b7e113843c85a7186c3d042cd8b3203bc10640cf85fe052406742c5806609d4a1642ab850250b2152c5830a263d3494442a189ce37d211bc0b9046d097624184871a6d08de81e8988836f0bfc19d8b97036e1f2a067ca7b019d07de01b81eb06b209dc2ed80b90de107ce01b80b906b207ac13b86f8800714ec78a800320a507be024871c818700c406141bf88ce12e433840c3846223c474980c30fad065627b8b668187030c0344183a2463f9206acf8112f903060a28bdc811b1f8440386d680e35014337406d8e8a16bc2bc403f885a120401f8071011a03547f5802d018212bc0df810d0afe240c25882a104de049c062806d03ee11ec2f5814901ea0cfc93c8521284a06141cf824b178a0852046c0c5007e01b40218071085a17ac859825d021a19dc0fb808d0496388c0c181270292)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15c221803d0f92117c18484368d4300fc6f984d905411a7e852810a8bcf117c23383f682631d7c09845bd81de244a244c48910b90c8e192832315f115b697191c286bb000475a41c980aa2e420afc49f27cd035e248835c818306cc060853d01ae057c0e488ad0ad901f60ac8ee901c20d8c898807c8adb120c2b6810d0b1200fc6718bef0d9637448518b8d0f9a19f47018e49027a4cfc2a6817b1a7115b623d803d0d96113c7dc84250bb217a42f184d7007e10f66718bef1c9637447c8843c8393057c06b81b30182120c2b685bd021a00fc71e844f24ae135c12281c91a7116f62b687d102bd15ee71e82371ad915b60af81b30182035c10d8483007e38f46718dd10b06139ea0a93468437113c87784d7007e38f42738ce282bf035c0d980c10906057c2bd803f18d6086c6e882310b123b2408680f32475086e2bd803f18d62fbc020808308f614f4974833f0b120ecc69c8ec9043604342b68e488af700fc2bd8e4a8b0f2e1c481457b807e338c23d84830b1242c492180f5021a052429083f7067d057e06b81b30182057c2bd810d007e38f45e78c6a8af715ec241803f1c7a31ac6e88583095e08c4020847d10d2023434f457b8bd62a1c26b857b021a00fc2f38e3c8af7471c19f803f143e38f21f9c03f1c79057e06b81b3018200fc71e8ce318d600b424182750d99035e06b883302bd03860ac8363277a34cc1db80e1167d07260a081c882bf035c020847d0a7a03040d983f3088239ec92b85e31046230c0af8589201a44ac2a081a5134e2504655817521b5057e2208e7b0bc6010423e925709b6230c411815f0b0e15ec33e8e6f18261eba2c3cb350f5e321a2bdc8230882162457184b70b72219c746857a87e7035c06081b30882495c411890d04be161c1f9867d190a37942198d4687e7110448692571046097c2c384d707e5161e63d8d411bbe2d24732457b9a924024737445d81e207ee0778c4881af035c23d87c903f510f61fb8035036e0cfa0fdc0d7018206cc0fd8441087a32cc85f8c24887b3b94220847b08ba19f421e445d9dca120c2c480fb171a24ac6c780f318a507ee06b853d018211040fd867d08ba2d5467f84ff093e3b7c030c5fb00c11176772844108f610f644d8de501f232120fdc0d71dca10f46128d01198616e44138231067e0a544ad81fa887b035c77280c10366120c2c48b8d134e16e46f342cf9986221467f42c38b0616446d940d7859e400480a80c10366035c6798cc319fe160c44240d7a002405424182c30cfa3794732803504fe035a161d001090610f41618dde887b120c2c19289171a21a431d8de4885f0a7454a42cf859e11042de80c086bb00b421742cf888203043c9867d059e30946798cff1dbe208c64a90ef0866330a167c2cf067e03042c381b309060a041ae88bd18f50d7619f848306ba4b9a167c0c10f2619f42c381b3090610f41678c2519e6325467f8823200610cc2f58cc2859f03040d98483059e31ec6a080470f6612ba167c67d059e321441190030bd6117462942cf8cfa1104241802d0af61a842018365059e2602350c45d1bcd15ee22080430bd610a441188111a8d10f6220928f19fe32142bd802d087a3792321d28b1bbd161e06085890365112635094e487e7404415243099ebe1122161c589171907f627f8b9883f7292417f883c819f43fc2a940c1836603040fd81fd019e22b471a84e51b56393c1228bb11a7d033e0678dd91b56088c69f90011cb60b0c89641fd836603040fd80cf1bb236ac0208c73046244fc2c68e3503fa110492b84d70fd644ac6ba41fd98e636ac07985bf113d033e88580ce83f703043e880c1036631cc0fd8dd9046207f471a8259a62a21643e28eaa83fb3b246398dd9006208c4220925704be208c69f8a191cb507ee0d980c1019f31cc8a091af1c69030672e81b319da23ac6ec827f006a033c6d580c11c6a12240fd803d089e237423d8def084a176426b858d09ca04f407793bf012235d43e787cb0f9a20347958e030f7e03248ee833f016e05c4a2941fb818238d46d5825918e50306060841b19da36ac6ec803504fe31cc1188441027a03b404887cf0f9620340508f2b0402002400381fd06120322060cced1b56376401a827f1c9e144c0a28587018245bc93284d70f8e1c5442f81fb00ae110c989887d08be10dc27090011cb6123c2df879f0ac107ee6d58ced006a45bc3e68e030f8e3a340a28c73264e34fc3218ec0819f33b44758dd904fe397429e8bfd03660fcc727847b019e38d40fd8c73007a13942278fb9084a1b542f18f9107ee388414a82ff112507ee0d98e5d11d60fcc72780cf1c6a33b46ec8231262a40e47cb40cf88f633b46ec803504fe033c01e846f00ae110c111931307ee34fc03e8e21052a0524048924f0f8e05549258d74819f16e46768dd9006a09fc63982310882209c710814905fe02443e787cb101a3cac0fd80cf0613176418443f399da0fcc6ec48f9a7ee00cc82d87fc91bb06cc46e8e4e91d706cc4758e4f1dca38d436591af18e523ce792897c91d706cc46ed1d119d90b4617f8dd4831306241af82d091ab03cc917441b8886106a3d7c5b90bae1ebc7d848c38f0e110487448bf8a82403245ac7fd0ffe1f840508cd8916303ec49348a78eb243dc8da4807827e48f22bdc4410f0e117c5bd85eb0af6) (ReplayFast.packedGroup 6 0x9d48498480811709440988d970116053c1eb4251829e04c46cb803b0cee0cc4446808b0d4200fc19c858909fa38ea045c1311b2e33b401d81b7011637fa0dbc44f007a00ac02881b6811704c46cb82510662053c71a848101161f1c7ce843c8903216c69e443d90c2395a198c331087a053c0988d9707ad0cc603a814f087a097401d86870f6619dc198443d8262365c6768075029e37fc69f82811c690f5e01f8ce286630cc419c803f0b36160c72342a1807e0a8219cc03f25162e346e742c588f62202140c033213504c601e803b02620144140847b089e2d2c7dc42818262014401e803b0056113c0dbc07b0c323ee4214845f0892143a08ac115005104c60a787b30262053e01d8fbd0c1e1864472845f26b504c601d81310d36053c136875b089e00f4015803f036e3ba423d86cb1bde10942ec85e90bc6135c21e41b7807e19dc227803d005606dc806910b1cf6495c4b681270c3217a430a84d70892040c03f87ad05f21cc40ea87a30e920f5c32087aa836f00fc162803f1c92338c71e829d0b2a0ce20a7cd3f1c4204c4227814f1dd21b2c6f78f85052a17a41878e35089e00f423d84250d963ba428f82811bb2395427682ff09ca299a0a7ce21007604c434d844f007a00ac240814f201a09848858e7b24ae25b430c85e90c2a1124081807f0f5a0be439881d50f461d241eb865f0a3a06dc718451d8b0239520dbce511ae21734726414f826233b471082751c9e396c0a786cc826304c40db826d807e34e20dbc13100761a1c33b844f0a3a1b2c19f803d08f6109426b8def0bb23ba401f8ce3007e09b40db8dd28a3b0cfc01d8677007e147467182610af5147601f84fd1c7904c622781311dd21b2c6f785e90a39147e5328cbc8a3b0c3c14a8f851c4217c46ec413182621f4467641319c42120401d8275011e1f3440e8e4f0112094c2cb84d902611206093900d1ed906de01981b6885f1c64703435d89060d7220ac3591a19031e17f8149018d0fee0aa8d8686c301fc901937484a309446764331807e39046e7858f17190b3e33b84fc858b3b4419f42ab8e6e1202129c6871cb9094613f8dd8826338843829474811700cc851808b02963752038c869102e1d8201dc253007637fc03888330446334469782510b423b94800803302610946129875b06c2094c01d8dff1c0e166c03882231a5e20cc6688dc5006a4004098c51f026101c63d9803b84a60944162803b1dca19fc111883320020aac67f8c95053a168416785ad00e10b3e8008cff08861d6c67c873714d50aae800867f059e349c1558d46859f400433f85a1066206cc6f2403b84a60b14128883308861d6c01d867f0446168480082cf07f6349c5c684851a8d0fee24383310c850b1612882c51dca094c12882231a7e20cc6768e4f0b2e475c01982750532114c22d8e0a858b3764128883319da088c85187cf0f6a09fc69f90011cb60a7486c425184a21b2c1288ee904a60fec33f82c519c637442d089a7171a16b470842c5807e0fea136c51d1ba10946128825307f619fc1368d97058909b612983fb0cfe1d6c20a909f0b4209b220ac03f19c634e46e888711c790fee129875b06c2180c129884b1bb238d477380751a7e33b401a909b19d90946128825286c3113c01d4251889e1d6c01dc2510bd643bc315908308aa00ea193c161007a11ec21284db1bde178c5c58fb125be076c1b082f8858b1d6c397833f007e3c4c4d842ab8b4212145c6425387f6094c41982ab007e392a155c00b064e094e1fd800b055638545e08bc5007e37dc02b849d088623941dd843708ae13ac12942ab87f6002c84f853d007e0aac6718c951a02105424e844311ca40041dd8cff08ae10ba155d09f0556015c3378d490ef20b12337c49d0886015c21b84eb11ca0eec337845704a50aae01f803d1c962fbc155867d1c92128c22783c508ae0be2155c033007e427c69c84fd1c7a11ec36e82ab067d13f626c859509f9094e2ff8f8d1d16094a217d2f7085d1e9600387e28ef319f44448e6e882b19f48008cfe87f739743bc800b064f365c23e85b31dd200e42278fb924ae1b54224810309be105435b82f906520c9c1fd87a48de717e437947799bfe33b472e800b0ef2396c84f87b0850305241408e5b213e34fc01980910f9e1f1c3da8b16902311ec36e477980161de47279001109e05c484f8d3f1c6a252489c854f0faa388440880331efe24ca408cff501e91de600590011fea427c69f8e350ef235d23d8c1b31a7d1b3604787c71d1a34fc7e28e348c7700fc71f45918172044a298c03521950d762438d44854b2e8c97d41b3853a124c31782750c76382c3ea835c814f02e40998a04801706cc0608dff0d6a1b346cc800b2676357a005c0c103661ad48818dff0d9a36642418e070016317401f8df72386219c74693270f6234ba005c6cd1b32381c23e8dff102237dc1118443262634bc26b85130b2205048868531054a002c43b80a71d86127c7094811807e37fa366cec91bfe381c3668c5d007e37dc12f87bfa23a34ba366cdff1c0e09846cb8d5f046e0cfa35ac1b3018237fc2418cd10d6a42c46cc46b5818238540d987bf0f6637fc2c48cd109061b3435a833e8f7f03046ff81b31c0e160c28991d719a11ece6ff87af807e37da3cfcec904bd1e4e07990ae8d9b16e44134309a06a)) (q (ReplayFast.packedGroup 6 0xbfc07892f51966102c2dc8a6d061e2ab21dcc35d058b15ec19f41e78f9602843e38e8d008e2b347f6411f896e047c2bc840d06ba074e2bc802d01e248d48588d1c823f140c2c1802d091211ec3c3844102c20ffc1ae840503ce09bca389279058a1d5c1dc872306ba12cc4338e8d03ce148423d855f0aaa483c21292130032185408f81d3105915561ae8ae90aaa351c6a187371a910ee60b08521030a49e473982c508820ffc23d93af07720904841836309ba136c7d886b90bf2189a2afc35d005a37ac137855f1a8e350c9ab8d488b07120c20645039cca33cc6a08fd70382377a25bc4b7067e00b41ae8502896f325467f84b729b915ee7328cf31a8200b4a6b45798b12168c6db41e7805a079a2afc4b310ce3a340168047240a44f495244b79d1a219c24184b68aab011c56692588a0b03d47f542c38586397a244c58912fe350a241c58919f110f62c48e5e881b445c64a4405896e21a44358f7f0142240c201d24119290f1e1e982ce829f053c1e38c5c87e34d4c24443c7829e0fc41e38403007e10145d38d56880b3f0c2414403807e45cc66443f1829e0f1c76f852f04be100c220840d07e22e52201c52f04be100c2028485238614144348f7f1fd63342201c441102a17fc91c84a100ba061c83b86ed067e054c20193d512ed100e893840287e314bc25583f0881b12ac297874f0b7e03ec49380f318c510165d38d6088071f4c2778529023d08de2438583251208dc43343f18b3a204a1e3c14f0f7d0e7e27082379d1a217c0528561052e19d20a7c14f046e0c5a008c1390a2e004218bc03f18d508de0a78237022a053c11b92b7029e0c5c2ca8c250ad630e218bc14f046e0c5c1b3c19b1d810c5e11b83170aaa31fc8d68c24862f49849368ec102e22e3c270831719020f1c61d4317a4c249b47608171171e13842428c7f073e30e2008c62f04f60d640088bd0846f018c11b81fd190908de18b85d506ce0cfc11b8c3886cf0c5c1b3852f08fa18e42208e7b24ae178c1f8436786ce12147638287067e30e410d8c5286cf30c444b844124ae135c19f8c4918fe05348874341800e029218bd17318490a1662981ad8c5e06b2128c0ef1221053e142814f04a2045418b828480eb1c3c03a4317829e094418b8bcf1d82260c43487ed06810c5e255814f04a20c5c29785bf0abe03ec0788926862f2e3c9308ec102e21214270836702960c5c8e14367a4da15ea18bc86910ce3dfc42f8feb087a33e2167c3670e1e1032128c317059e0a2412842cf862e44741678bcf0dda345a167c04108fa225c763826f050e025c09382cf067d0fc688a8fe2862f45cc88e8c94860f062c1f8414f80c6100c0a784ab0af20bec18b84051d8e11f402085d3112e025c137833f024e163c4229385052e18bc09d8d53060e136407882ff0a1d163e31790e4880b0c5c2ca8b55067e12ac17d8417090a18bc8728cf9094a064c9c2819f214e0ab419984050912329428b821b027620d4661826f288a0aba244c193251a007c0cf84a50a4e4e34a4c8fc70d5e1dd218bc4ab05f6365c25582fb082e163c67c8513062e12222c7c193251a007c9a9857b974e32922bcc14f090615ec242857919c515ee2418d9719c515e62e988970ac7374419f821b1ad9100e01f911d1a71053e0a791a6850b0a1420185790ac645cc5e78cb5022b110440a805d010a11f402085d324ae025c11381151d8115e614292b70ac70a1420184828a3f1ff43ff87ed0142450c0874483979e0432201c4030905143e3fa8818890745cc24092611cd649b428785d30905143e936850f1d8e365c137833f1b0e379428ec0110b4d143e9368483974e329a240c03f1c9110f6241858326d9100e03188028663105c0fb4285a23a0cc20e0c78708c617942f5824b08821b8c877845f050a07047b08103086e1b647b443f18b66127434a84410a4e46dc22b857909d613a473987431f6218ac379862486c351b41b243398032109a0fec339093e11045bd81fc86731a2c25184410a1217ec5bd84eb09d213fc3358e9f0e9639cc7d886248663473c8b98c9483fb1a2c2208eeb03f90b3e6868d270a2e00bc05c92bb00220bfc3f987ef0ac6176a140d3cb21ee430a12ec4411cf6178c92b847d0106142441184f70719094680b80948437145c31787f104ee1ed40088836829f3dfc4348982826300d4845929e80eb1c44239403b807600ac098844f029e022c23d8def0bd2178c30a821b0d3609443d7803b0262053c045802b08f6113c6f785e90bc6185410d869b04a2385401e842509b6094c03a861902c2365c6fe8bbb1be213942c58b8b06c21d8a128c02b08f6113c6f785e3007a109426d825300ea17a430a821b0d9605846cb867704a2097401f828119c60a865c68dd0850300fc2bf85a117e62e2a129c1610a360fc42d684a311f64b7a128ce351b2e33b403a844f1bde18640b0802b04a634fc5fe8e550b162e2c272863d06c235d210dc4030e4e0fdc2dc87a30dca3e42045c08b029e04c46cb83d70262022c6cb8cec8117022c0a787b28117053c01d808b059e0fca0dbc59525f5022e0a78e350116427c1408d3e8117053c0988d97036e0f5c0db81310116113c87784d7029e365c150814f036e00fc71e81b70efa06dc045814f0262365c10d41b78262365c676803b036e053c7278dff1c6a) (ReplayFast.packedGroup 6 0x121c2b64107807e2f3c5d38106836f00fc0308ce322e638f2083cd6d1f860432030c1071dca01840f3810680c3041c0308c251dca018408380c5036e0bb464241b780c208ac61884870509041e0db847d0f0e01840838c85036e031412e41078456018461880a3020e314a0dbc06118f630940db8c5303a6321424f80a3045601846188b35018a1e1c44485090bf613fc02284e1053631fc1b282368537018405188ef190e19fc27e41d380c23094051822b036630c20dbc061184a31ec1158c3101462cd406282c1095621c48518c87036e32142fd84ff0d0e0c1c35a41b79efe21a40308c7b036e028a030c1d31dca01840e981e79172028a0e9c0612282018411580a303a6031412e83c3071d074e2208e7b0bb203146938031046209c48a888051d72367c12e8d4680c308ac05180c500c23b94160875f051e0bb415d8eef12a20a6c6a34061814608ac0f384410f0e117c5bd90ef00c207d421680c50756074c41143ab85820aec99a4061992a3504016907b1efe21a4220878708be118c13a802d05824fa4970867700c2351a0f3c0a305821d7c0f340299dca00a2115c05d111208aa1cfcc991cb108ae05182c104550e3e6a38de50866399211bc513046d0c1e251830686cb0b0425586770cfe03021b0c68b1fcd0d76022839e860f1d14343866a840f11fc29081592256081c2a842df855a4672114c6e5045109b687581c6829f397c6bd8ddf28f20cfa073c05d09423b041ea80e705be40ba051c0a3029e3172014c0411582010402e80850882495c40a923909b6089c2758029220602fa0a7c26d0146053c76f87ae84db053c051822b0f5d053e051814f04da018c01f8df705db11ec44485090882005400e86e9084a28ac411426d814634bc0518d4b1c2507ee0b0936083cf110494841d38c72110428485fb0f0e17ac7ee84e9132e26542e485f3112221d42ef86bb0d7e1b1435c899b12ea1d2c4719082829f053c0518e06821f12140d640a381460c5c087814f014631ec2e981d3008208b40c78ec901f6110492b8c5303f60cfc09f82ff0b4627bc2a089be83a73b24624411f82e653b2087c06303fa018c0a780a318f6043c612811f190a1214a6a411f83ce30c2087c0a3029e31ec6428487184a3b9414240d381720604087888b2375028e0a780a301a6047c02083f31d9208b4086833f007e440c6b68e711a723fa47ed85d3008a40341768dd104da07da08fc2c501a7028c0a780d3023e12ac76380410ba60a2419f81d31d9244ac086803f1ba239240968d6c83a73b1c144833f0ba6027c71e8ddf082e01246da889703ee35ea0c7c30f09ba192208fc0a3022a034e08f80a3029e018c020818f01a504b609687e70f6a1fc20c7c90501f60104116890508fa020c220890d19520cfc0788e7b24ae0c3c26d844113d6063c2bc89fb0a7e1504500838f1385063e220849d0a362dec2398fb10e061c3c500837913e1034e7328d410ba6011c763826f17d6377a051c0a301a60ac418380631006063c08685a301e641a491590ae831f028c76f80d3860e00fc05182c501a604349408d3881a7028c162803f1a72028c0a78307058a0fcc01f84b901a6074c72140d3807e2fb45f484870d1600b403185ad031e392c899827901a50c1e05183d7058b018c0fe426d86b2234a0e0c16107fe16b43fb40a3829e028c0e083f307ae09b408682c5005a11ec2f58f3309ae03cc450813d20d21e943e542c5890200fc01684850b460d82136c4ab08f60eac446847b07560b142f5824b1e6609b440080f50b12490a162c47b075600fc400946d0b0d0b0e98a82af89ca26ea136c52102aa4fe40c3818528aa0c449428edd03b90706051814f00c6070422082c503cf110440a85f9094202149d485d7233248e49308945063a1b5c31b41c180c6110491c826d038212ac6d982c303ce43bc76685bf07cd079e67981c104da36cc16181e7052e3f440b8879284db0704679926d1d8205c472f8f011af5079e7328ddf178e3a6c48141c199e6079c930802d03820cfc7328db304f652ca0f3d26119e63994242802d1b662f1c91340a38146047e136803f1a963922051c0a3029e018c08f82af1a8200b424e84411dca2dec6a38d27090a09e485889031bd634743e781e70f6a204418389b7082a0cfa157c14f023e0abc6a58ee506ba3792162c0fb01e22482157c063055e121c0e082c4855f047c1578de106bb09e425c42af887a047e64a8d4b19fd028e051811e83a71624258411f807e34e4400858907ae0d7408f835d220212ca051c14f00c6028a08fc677005a481c2c483b88147047c05184050cee0d740e981e7055e0d942d085891cd90d960168364855f0abc67f41d38cee11ec1ae872708022eb424185d707ee074a1b2c36504de1032241c47b192a33e477285d719860fdc01880f125ea32ca202c67706ba101221ecfd71bbd103620684ae880b33cc0168e5f1a8210f490383b986ca09bc20641e79a8e19e46a440a3823e0ee423d835d080a0cfc3c384830afe15e468587c71d1a478402381e70912028c205917d02aa4ddc0b884dd0e5a1c1c9dd41e79a1615e42bf802d008e079c0aa8489a0aa1412241c02d06ca12bc141886710d6349c5d98baf1061103643580a110ce3a340168fd2880b11ec33b833f192a33fc67c8483055e11043c38cc30062))) (q (q (ReplayFast.packedGroup 6 0x6c6bc43d7803630d21eac01b1ad50f2600d8d58878b006c71943c38036319a1dcc01b1b990ece00d8cdc8757006c7184391803637c21c7c01b17c50d9600d8e3886c3006c637435d803631da1a6c01b18890d0600d8c56867b006c6eb4317803636fa184c01b18990c1e00d8d8c85df006c6ea42dd803632f216ac01b1bb50a9600d8cca8543006c69d428b803634fa138c01b192209941118c2284cb3ba41328451258616dc9b38b7d04e218e46478c9316f2325a138c4510b6e131c34b8b7d26ce4b0c774863904e2339c6708cc90e6e162c14e8a9307da2ba2138c4510b6e131c34b802b16fa4d9c2b7918d007a3de427686190c2a01ec03f805523ee3ba431c8271064e0cac5a08b4d057e0a742728a9084e30a544ad898e84cb006c7748c91003600ec7748b45168e11ec01e8211089e3ee465e8081084a17648fb8327023e3882111c0470926088a11cc58b1325088e47b8f9a825f127428d8472821b3ce456141018d322252072c47900724a6c9bc82dd0ddd02d623b849500824dac806409d857a15ca03ed3d5024901c60a388a880c300cc09b401d88fe0072026c33f085e385200ec521003900fe2dc81e2803b05642a8401b809a006c05a801d06ca13f200ec061003a00fc03890011bed006e030807d04460274097859d00fa01c40268061003a006c01f80e506ca338c721847d051647a203ec03f00f903966fb82231a5d013602691730169013601f80710956018400e803b009a01f41118051278e338c5f780e520bd02d6080801d007e01c400d84ab00c200ec0268d3917de153471e409d80c200fc03e8223013a01848858ce2813b018403e822319c6119471e407d8036040469c404b894e066c25a914c803704042558061003a00ec086803f0096338c6fb84870b46006c2738dd08097018401f804b22163742025c4ab00c2007401d810d007e01c403e8e3d0b4611f40418bef1bee013402583650cfe128c27b83c51c96113c7dc8fb108e61d1492b862d09960a64138857d204a05c40a080ef237e206a025c09d06de12ac030801d0076043401f807d1c7a2fb45f48df7090e4b4c11c886910de219c6b6881711923a340ab809504de0a640f588f105aa4bb4812826507c2012c318883e813b12ac030801d0076043401f807d1c7a168c6fb833f0e824d0203ec4ab00c2007401d810d08fa01c401f8bef013e013401e910b1ba2113c6548fb924ae2b5c2f184d709b603bc01b8f91016a3ec46b6809d05424b7c03e42a1803a0a3214dc341170504be2558061003a00ec086872100e1029614f80a4803b0184a568071003a00fc8008d38803b01c4030900100390406038900100c1007600e812f293a043200ec061003a1754080807103fa0f5a142c4d905dd0076030801d025e006a00ec12f003a0a14030810100e211f48568083007a113c12b868b1f724d0c752807f0d52518c1c8805301fa0d4c73c862905ce199c3308472850b0a4c097801d00c233cc19f8cb31986051c1eb8277088605bc5114237882e379c6a481f31b1104be03082e900e10076030810100e2113c12b868b28c611ec7dc85e9007a10942f182e926863a9403f801d00a603f45b2831906a60d34314866706c101c601f8061025e01c423d87c91c9104be01f812e844f426418784dd244104be03080710d9608dc0388421046e04bc25580610076043418384851bee338c2d182a080af020c2378057088611ec01e849d11ca10dc239822708e2440c468423780c201c4365812f295a12141428d3919c606b46e8412f80c2106c038411f85362e6a05ad0c326be047a038c23700e218ec01f80b5025e018425594ad00760912097c23700c202d4a5680711be6337c2558061007604342d182a480e300fc03882371c9101c601f823700c202d4a56830700e21214255803b021a04bc269833d19c504be03080b5295a01c40288ec7025e0a32038c03f046e02d40308071295a0c1c24284ab00761b8494543078cfa37da038c23700e2338c23e92d11ba101c611b80b503ea12ac03094ad00760914255806100761b84664807125f50a6e9968b9e816b00fc11b80b51c79043e14d8d6c816b08dc01f8e49007e08dc05a810d00c212ac04584851a72043c67182611b2e174c2b1429b84363742087c03f00c2043c1088dd0816b08dc01f8e49007e02d42ce82371bee34e497d886910ce1f847468fef1d6902d605a8237090102d611b8061016a00fc142cec705120cfc2e98d651ba102d614286790cee121411b8061007e338c69c8e4b04ae113c31782a3035a37442f590ef0c4a0a6c05a826f000b4bbc0028e0a853712b43528e76850b08dc01f8d39090a167425988671d1a01842428fd526850016002904c846f08dc030805709564d0c0454237846e0c24030423780c2110c02b849d086e13ac01e88648457110c02b849d086e13a473d93d124ad079e24f85090bf60d7444441d388f613bc2688a5c836f14248f382ec820f040c26f8637099a11ca07cc4df099a15f2062c6870015028e2f185f680c3018418b80f9020e06dc974833f014600fc0308bef018a0ecc69c8ec903da04342188e48836f028c07c88b9020d03e607c80a3007e0184671802d020e2fbc06280f1151639240f683c91a7103e6051803f00c2338c07c8dd0820f028c01f80611c7a06dc01f81071a72) (ReplayFast.packedGroup 6 0x21b458d80c686571a5c225930b026230f2193d055067507fe06d81310965031e0ff80c680ff036c2f985f700fe091c6c78d991b463f1484687d480ff17fc22885b7098e00ac1be84771db64b0c1b18639007a46342b786190c2a13b403f807b23ee015430b8161064e0af419582bf0c4a0a744b28c168c4b38545dc8afd1779185e13c89568bff11442db84c7005611dc76d8363231a15bc30c861509da01fc8fb85ff176a0c9a2ffd1f512ad17de01d84aa819b095c06645f38be604c406d45f384ae18e425980cd88a211dc34b826300fe131c06685b727b1165607885950ded168e23b85a2818f00d406345f181e20a8c37b4363a6ce00ea068d25b02c611445be882b08fe06bc7dc856f04ca13b426386930c2a0e8c20880d0861b05642aa830d100d0c3e039813300ae0382186c47f061e1b4c36c93c481c306bc0f780b581f602d200ec159296a112c92b84db0082191c2f18ca91f624b7c1b1801d277616a4539830d01c115c609f9104816b112c92b80410c8e02d45be85708b9b0d0473883c883df010489585cc80af11fc0d78639089e3ee492b80571056496c94d8e2503de09940b184ed098e1a4c30a83a30b0f4bcc068405781fa127c2598587219e18bc0bd87dd095e015c25845e582f6100207ec44f24ae00e423f8083035e42b412b85d526863a9488f896d0a8e01fc07e85548bbf163480740fd80a603f473c83190ed1176e07782ff1395173625a8e71081904ce679854d1ef204ca2d3cce721ce33f226ac5b5292d04ce2a68073026613540d78c2501e603ec147875f122d143621f82f289ab06bc26a8c8b183603cc5988c930b1a14340d785a68a1b324c60d80310c72323c2728049262a215c42c869710c61f14286806f0dd608bc2258b9101f60cb427989f889ab135461281af01f603cc2e4c4451241169e21f90bc8b471a649ac44d59662135434b8c21035e112c07d8c2501e600c403589fd25ea1eec5858ce08a1f27e487f89ce89ab135465d44f5887e2df2113d4350f7642d2099c54d00e604cc1138c94882b1a4c2da8af687a344dc6644227848e3344228856f044e3c8c1e8867b1a010f462288f23053a338c68083e90eca2bc2113c49709da089c33d8d0119c633e42da84e50b1a2682113c49719c633e4272858d134612ec4d0414f8b52194a099c54d08ee01cc0d7863908a2098c34b825700fe4f64066cb9106a61b22053c13f05fe143c5cd408b951e1f5a039c0db1b66036c113808b029e35047bc844b0082191c6cb852b0e7642640538479089601043238f830bd2137c26582a109ae4034093873b0a56365c0398e5f02660332150c4952646181421a4133969237cc19f82ff1469033601b8c61186e0bfc05c80cc80e701042258f830c8e17a426f84cb0d6e365c80681030d3a112439d852b0c724b0ca0c82f90ea20c6445d8053006e397c09980730c3227fc0ec8ad51ccd04ce26b87ad00fe03ac73c84f51afe04cc71740a79b8237746e380a71aa1053e06d8227029e022a0dcc69724b6114412b87ad098d053e34b88fd24fa365c44b814e81170a8420a81b90116174c17784411b2e39ec1e885548373105415081b90117122404592d506c106e61d5804f082e365c2e988970aaa0bbc0dc83f2844f33cc06dc0db1966089c05a84aa8b4308c418343d18bb2047a168c495088a1a5c8e0422799660b441e884ab1a32112c5be8d1b09ca089c61480fb01e227e42769256844f12ac225925b02c6345c68c8b7d1a3613947bc9257044e344c2768af487a312ac1e880fb08962df492b8e7b0ae3099427684c70c2a27fa1e8c4ab08962df488f8d4d24b6058c01c80830c723de492b8e7b04ca135c2a384c70d26185430b8619082201fc07580fd06321d5c27a8d911c5e36e401b8132868b507c3ef42d1996612ac138c6970896131c132c8bf24ad07be34b803904ae07bc75142638d2e4de2123c44b08ee463456192ab0b52181453142338896095c34b934303df01fc02a8053068906162c58a8081b73b2406d8270813b02742ba4181a86a2f5a06dc26504c63de49a690c1184a036c6468c8f192607bc64540dba18230941e880f1005e16dc23b844b269a3c141be84c70d2608cc0b0943d1f6e1e5c27680db05a206144c58171048d036e4ff8105030228fc06d857084670f4414a833f04660b440aa818526ee1e5c279875f131d0f466678b4919810af62db943d057a0f440f142d1993a2d2464d42638b6e2dc2099c0b90266098c41d40cd819a098e85282628037006c168459d80361c122cdc01b2731165600d8baa8b13006c4d44587803652222c1c01b290115ee00d943a8af3006c9d9456d80362fea2b1c01b1cb5157e00d8bfc8aab006c7104551803633ba2a6c01b19d9142600d8bf48a0b006c6d645038036308a27ec01b195d13ae00d8ca089cf006c67844d380362ffa268c01b17ed12e600d8684896f006c34144b5803631ca259c01b1bb112c600d8e34895f006c72a44ad80363972255c01b1b55127e00d8dfe893b006c7004489803637ea243c01b1775121600d8ce88907006c72744818036394a238c01b1c9911be00d8cea88cb006c6d44443803631c221ec01b1cad10ce00d8c748863006c6fe442f8036364a20dc01b1b5d105600d8da6881b006c6ba4405803635da200c01b1ae50fce00d8d7087cf)) (q (ReplayFast.packedGroup 6 0x15c92b86d50bc608ac22484df0d6e133c25884831f8a1f64701804f01de124c2cc8141101e4fdc0e3855502e210340ab8386836744dc1c840c1861e06cc31c829d054611f4041807f00a6027c885844f1f72015c92b86d50bc616fc26f84cb018212a408340c1889e037c30d843b13fe181415f80c10b4a2a620d9c2a30446014c04f80fb01de110c806858d02f6249c0d98912861f0a8c03f8431044601fc1a0910b089e0c5c02b9257006e122426b814105f1084614e809f00a601fc10842f981de460a123c0ef1dae23b2053c0a7133108ce01e933d048e08ca151c30f1ef201fc31c809f05460be2195cf7f20f1084631c80fb01de084215fd3d9057e0c9e19488d6861f01fc111830b096a0a7404f80530c72113c3cd82f8861701fc24f430982f64f8a183c1730bc90be615d875f16d50bc624b8eb085070054119421185762462099c3e905a1029e34985c1132616342d285991cc501fe03f8f7904220a0c25a407f814e04cc928807e85a303cc2cc92e48543011c926833f220a0c9c6f1429b8b4a1664240411d8d320472141c06502663de412b80a700fe124c1518033234e1f1c3e58e8d1e560a6a12bc6cb090504ce12b80a702660a0a12bc25709650a1e635845d18fe013c09e90cc84af029c019807f027a4eaa11bc5550af64852119c43f08ea49ac40f842684234194053407f814e022404f807f1ef206a602984aa814f088c053411f9256248425e8926814f029c7bc80a701a7174c2a640a781a604cc0298c2500823b1c144844b0c8e495c2ec84d7023e314c07780a7067d047e620811f187904ce0298639021311d43e4823281a7034c02981090612140c1a680ef0b32136409980a70aa904ce1a686df041a0f5a084c0530a9a17542aa8109096603bc26c80a6821317542aa8d65060d034e029809f00e604cc18780d308f2042462780411d8e03bc1448c61023e3d2405341098c720396072823281a704cc1778361015317546b28554811b410481040818eb2100202acd9f0679014e04f81af01020224039852f015211e402a80530082365c39d833f0212112c486864724ae17a426f84cb0422034c0d4810f20121f543eb8855262a3744118808c83534b54706410f850e37da084c0810152365c19f80410e76403404f81af011201cc297849324fa112c32382d124ae4c247c7909902060764397836b021e08dc38c8aaf15760dc456240d398d630e48ec8c7e80ab020477480a900722904961872f03721144415833f24b6049c23c8109013e06bc044807300a618e48c6856f283224342f49099089213b4081805509be1d4435b82f9063206a412b85130b020a846b680d31c950a8627291d91aa6362417f871915650a1e8ec8d5e84af014c04f86391c1a378c736829d05fe165c1f2871905e2076455440a984ae02a496a84b481bf19dc77380c08153127c12b809f035e0204044807309260b0405480810ba6365c06f42578102014c04f81af011201cc29780830c7211f43e484a9089e3ee492b821b8bd207562f18106839f13643ac90f70a6d04ee0a6821280a702040e7813b25aa014c25a413b810204ec0e7c44b0a5504ee09d8d97010104ee24980530102027c0d7808900e602a424f80810ba6037e2aa8047013e06bc04480731d8e225c13784b30f3a1032054c3411d8e225c6cb828707ae155410d8308810306bc04f80a880a7014c1608f390075014e04f81af0152014c79c85d30075014e0318f39035e027c054803900764a542aa808900e63ba423e8ec7201a1f24130826f04ae4d0c22787ad00aa014c040925712da073c0ea80f701be112408183330aee1a741b587490cbe165c1b2813b07cd039e04280e6850b0d9c1f84213805e45aa108c4450541083e2cc828481830b0406040e986360e02011c02301d1074626e8b64836707441f540a9815206b67bc807e83071c0c3954131841e0c2c10940a9815204c42498595007612d2098c0a900fe084424985f1096902a603f8f790a99003e8da887710f643ec795800f019101fe03f80a90262363a054ccb300ff060c19581ad015206cc195807f030606b4054836307de14b48e8833a8a5b3f5c62d43ef9b8247446e14363821a4b0c7068e071bee144c70a87370b16124c27285611b92220a19dcfd718b102a60998cc3015233445a48c24831316ec79e40a9889604348c6856f25861b542f1941d19a23404671867b053a00f4249804f19f2144c27287370152158444388730f022d445aa8ca5067e0be483a818885e31aac9b986f8835b0cac0c1849305e206b479c849318a6371414e82750a590bc624b85b108ea112c25f86771e72330c61282f119a1060e1b1832b00fe060a0e4c7a707de1ea20c1c4750c720cec34b932312de07240c1906b23a2390a0c1c14b18fe060c635433b88ea0cec34b932312de31ec72f8455a35e38f2157d31509b203c42c082ae86c70cac099833b08ea1a5c225932328663e3c6128ce319f2340428982f6867718e40e4c10d089a15bc01e8f8f01023a8c34b825708aa0722195c54d09664a9c19d41ff89b20cac3e58f2b03fe03c425a433b80fe120a195c59d296e15520ffc59d1b3a155203fc0db00fe3f5c03f81ff25aa371203fc0db00fe0a0e0988c5283ff01fc06d81ff0d2e112c985832b1fae363a063c28306761f3c3e5880d1e56) (q (ReplayFast.packedGroup 6 0x10cc21e8041220a08b409f8554823f03942b140fd8152013400280fd00a615447128c2701f600bc02985511c4a309c07985a9092e42d43dd943519ca10fc4fd85a30b4a340a07ec05319f605ec04f80ef01fa188c61340fd99f615442b7844d158613b467284e50a1e085c51e40a9809a02a408f8177282203f20f7c41703e505de08f80a903de013208fc04d04e202a605492c7000a1532054c04d000a03bc612854d0d2200bc2a692f5256233e43dd82f3286a10fc671404d800a014c054804d0912382466688250152013462c811f1c0a022e0459326823f01340548c59000a33340298e0901f600bc00b848908f213dc0798bc1089609745ce8f2d24ae37cc70a920f0afe135c1278a01023e1f043b89486809b02a4026849e828f0d047ae900c809b02a40a3804d00a605da111c44d08f2126474a82371ee905de4128e12809b02a40a38c5d01e6014c70984790b32005c07d8141041a00046af8e0d09ee01042258b9d0c8e17a43958a011386055c026414781520014029940119a502a60a3800500a605dc2a685d3015212ca0bbc177258e33fa10cd0c9227105de96380e4828f001402981471cca120c679844b1acd051e00281770a9a12d4079859922b610345a18555028e1364958820f8f7a1f0443c87e11c0614dc03880cb1f2a1c5c38c871a82ef117407d844b124105ae2cc8c2501e6456c652808700a633fc04f80fb0806047c0a084d900021ef43e08cf910f2380c43184f705e214dc74e8f95041e05c43bb84e1071222cc680410f8c6a156a084c4750106010404b8e83051205a406ac2f1014a015e2259256800b03540028e0700a6384c5e280171782015c084856f09ae28ac7068033027a0be2084c0d5000a381c02b8c5d01e600b497a90b51c1a1eec5be9435087e37da002c0d500ae042423a80531c26005c2b784d7233638348c686d50bb201940a28599177e2f0c5e08f790d1240042f18dc51bee065401a848d009e1d94316916f1d1e1ce400280ef0f9a05dc10c8f34821303547b98c5c81ab015c06a8109021e4b1c0298e491c4a44dc73540cd88ee505c066410f88ee098a084c05701aa043c084869708960bcc1118286821f0354084805702d61a44031810f18d644dc69a8c7e821f126423b802d216a1ef43dd8f7f053a50d46b6810f249a0cfc13d897c853b00b485a87bb10a203cc97a8e431816360484a921d010e18d431984e103a234249058b61054105ae0298c851c9203cc01692f5216a2334735410981aa015c24a843f01f611742d18b3b00a63214737802d0b4a4bd44fd85a91cd5035602b80d5258e042206ac0571ef20a741628089054604f40b58c7b006642d45e380d482d7117409e80fb009e123402b80530b323dcc08f8b2f1666314c25b803509b2475c4a188a31d1e116c17e816b053e05e40bb8838854738f47b98c6a81af035c89b8e5f1ee631fa06bce3d18d6035c721429d80a632147b98e6484d74b1c2b7847509321a2410882b70a71095e26082378d1a1702115cd7d1ce231f2111c12b005a51da108c4511e5906b605282f0835310fca1a8c6c821f021c0ad85a90cd23a4451540e19db2023a068c053027a441463e40a58d4a4452039c0531ee6320202bc06300ae15b403981f504ae04f401980ef0b3213648d391d712861f1c3e587cd08a63a347958e03103a4ad45c181c7039a14dc00380a505d501ce01980530ac601cc20690bb200212c2039c03d027a03bc2af80530ac6021c03f848308f64004258804f219a01cc257407f896604f401980ef0b32469c8eb87cf0f961f3422d85110f6a3cac701827903d62e0c0e390b904d501ce515910680af015c0fa80ef01f6014c2b1849f0d1617ac49589290bba12da02bc063093e12d401980ef01f6014c2b184b3027a07f448884b11ee6093c85d84830f7a10347bf815b046d014e0298057013e01fc0398089035a12aa03fc2a301a2442c029807f00ae034415180e124d2496c94d828d02ae353423c8639010614bc8c6856f0bc617a408384971b4647646db40e180ae06a2068c05300ae088c62440c1827a415a053c1cd06561ff2000c4d9028203bc889800105f1015e02b80e10ade135c151925b024e11348c6805308fa01fc31c8f7901a2178c06080a70cee3a046ef8497006e0be472f40a78daa020c10880a6818301fc1518f790ade135c92d81272536014c93480c1053a18e404f859901de08340878fc50faa1f6443c87e11c0614dc06593f7039a23b4361833f06ea0e8415d8960821f16646b68dd102ae0cfc9fb935f00e10386151822301c231ec15180570896495c02086470daa038426f84cd0996135c060847d0106088c2cc80ef0282043c635804f1f8a423c3ec8c7f1c062e744768c86821f0a742498495086a472c21b86070bde181431680451d6a1f543ed87d910f2226470185370c9e073447687150e6a0f7c3d08c86818303042b7918d0daa0a8c92d805324d201fc5e0847d010618e47bc80d10bc6040c1c6810f1be6084403f8dc101de014c249809f1c0a16340bd84e5277e356c0ab833f21320bfc51c821713d9043e06082a324b615bc03f80d1231a178c7bc86d500a649a423e80830c7237dc6e2810f1c1a084624b8106821f043c184815711060cfc3f08070818301fc1118c5c80af03041858211054611f4885844f1f72) (ReplayFast.packedGroup 6 0x85c23a918d0ade113436a86a509be14a42678125074a413c08380d70b82264a06bc0d70976264a06bc2d3059103062c685991cc102760298017012a1dac07790c5013e451404a806b013a46342b786d508921a9426f84cf070d02768a2808714e6085c8c6856f089a00f436a844909be133c1c5821d06be06ac8ed8fa70e7e081491f409580d603040b1925b010611dc00b809f01ae047c24b851b0b52053c33481a30e4e1c8c04e84cb01fa0104a7980951f61047e06b806b0182058c92d80fb00a6005c077809f034a051c48940d780d603040b1925b01f6014c00b80ef25d2001416080d7023e0fa42d281590b5227dc0bf816a82b301ac06b80c102c60014160809f02b205fc59f93bd0e660e5c00c920c82b30014029801701824ba4035816324b603bc06b811f07d203ec0ac411f9bd2047c64441598582027c15d829913cd03f628d85a9092e027407e90891df5007607581c3003903060ac80c107be01ac00b805301de33fc6c3803321762dfc72484f51cd50566060806b08ee005c00282c100a614840ad80d702fe0d3ca46816b01de05620b5c0d702b614849ae808708ee125c2d482f1029e19a447d809d0e520e6c2658efb1702048c21f85cf067105660bf815b0a4214bc1b7809f27ea2cfc090873306be0e5c1cd839508260d2c389875f13c227244f189e50d7a05e48f840c180d6005c0028053013e33fc608803301de03046c381732176392421f823301f6244c5be81a4818333fc09e80d701820fa4737414782e605ec6c140d788ee1352060c15b126901ae00b80530ac501361cb918e803b274451d81bd1439005e00280ef002e035c00e80c1010611e40a3814109b2209407d892302d605dc2258e7b0daa137c56c862d00d623b43ff80a11ef20134023802f049e4fb4034406b990e392c023802f00d612340ac417782ee53ca0b5c4790f19051e00e80c108f2020c06b84a3002e00144128c7b005e39c46bd82f10532051c71e8249049d030600e80d70946005c07780050182050423a81b301f62314488878d02ce0bc40a3818f11da05ac7b98c86836711d40a0918d0ade113436a89c109be132c99e818f11da392c82b8d00831f1ff43fd8f7f1d1a469c5098ce28183128c6798475027a063c07d88c51222059c17881470181063e601918d0ade1a94081838d267a030200ec0d7002e03bc00284830b320834206807f0a9a11f480f862d003a12c480084b50dbe011c01785551f124b3a00ec2991d321f743ec84b31c0625ec00e407f89b205042cc80ef23ae250c8d3807f0a2a1f340fa8e03103a23b40e6871b0a6d05de36a84df0d6e09720a3c43f26fe00ac3288435050610e208fc047005e08c4749806881af005c077800502ee063c06b811f18fe397c738814109b2360436f833f116a4b3a08fc1770002051c22a8c7a81af11d408f80d702d633ca0c7c005002e05dc111918d0ade1b5426f84cb267a03040a0800119f2415c72140c199e6030471e417789060004257415994121eea0a3c041104649aa08fc47509324dfc21f8256815316fc493858d0b3211c204ac02b0a1a0c8a00bd401015211fc00b80fb01de0014160809f118a0254251918500824034763912b02c6155414c83e31232247c33185e117964bca04ac0a9002e03ec0779103012902a600b80fb01de001446280a90abe14f42a68947027a415c27f84b0815312d42a6930d095d025604f8307034a244a00bc11f09324c9408f849901de0014160809f012a146c2d488fb231a15bc22684db05e600ac515801701fa1d2c2f68808812b047c00282c1013e15bc226900109da02540d2815910860a3c3af80a9028d05660778ce31c8635b409e85de812b027c04a4147818233e208fc55f0a7a047c80084b1180e44dc257411f800a1534390813d20ae12c207ec5a90a3613c496c40a982f61394519409588ee08442b7808725b609aa00bc5a908ee4aac223801706da461480f865711d2237c96c408b800a0b0422786cb0ebe4a42026cc6b0fba314a00ed3f70aa9005e955865106d9001602680a9000a022c029809518be2f2424e847f002e2f040178e711ac2056400e8e0f0b520bc433484db1726173ca7982271bf10076029809518be39c46b0802f01e6011c5e4849d08fe027c86690e7027e37e419f878700390256029849d24b6447c0938d6124d237e4712903b1c1d022e026800501522f0404f808b012a146c2519103034617342258ad6812b02a4002808b009a02540da809f034a03ec07780fd028e05ec08f85b5074610444e6414798b639c46ae411f8b1a05ec4e840958152022c00280fd0932013404f809525d21a2415b801c812b056400b8bc1067e02541468fbb023e2c842b88bbc823f11fc29084730c6607441de8f1681fb051c218408b809a001404584992649022e002804d01522f042438c07015210c480081b2800b02a4026800500a60a9466980fd183e022c66786891a6903f600280a91682014c66982a5002e2f0402680fd145615ba07ec0a9000a333c0298cd320020f42054c04d015203f408f8b3102ee01041168053086603cc23f80fb1ce210140ac88cf061a0b520bbc0531c4a158a08fc0fd01520134029809f023e05dc93e809b01f6440c0d28053031e403409381f3220a538c0b98d8283e7014c6408c5518ca05ec2ed417780a6))))) (q (q (q (ReplayFast.packedGroup 6 0x13e01680b48037006c2418563009e127c2aa854d1f861644206404f893e155401d8275096a021448187cb1e56010c26c94bb20da1d6409d84af0962103405b81932322149c7fb807c8037006c301854c8037155401d808923ea1674027803309120d84177801b012208c407887cf0f9620340508f2b00ce01a2027c03b011207fc2594047817243b43ac402b8a4e0672012c15724b5000e2808990800300940008053000601042b1873b1d92361c732804f190a011c015404f804a014c00080030ac63b2473280410e76361c23e87c91e7239248ec8e6a80574d8c3ac4003804a014c0018cff190a013c724802b20d63992015c00300a60094642804f1c9200ac02381810189013e0628001018200ae012805300063214735802b235e3922015c053004a39ac67f802b23a23992015c04f0189000e00180c50ade135c0008f39004a014c67f8e651cd600cc0a5808c8007000401280c5021a3ce42b784ed00a633fc7248e6b09ca03340158e13067e09d40a4800307f624da015c001018a11342db84c700563bf40128f3900a605842f38b8b183208e460740c580a600942b1408fa10608ea012d401011e120c012800101aa12d402380c50966034420680d79d8e365c137879d0aa9034644b8000818b035425a8025011e120c00085d30ede127c2aa814d01a212bc062840d0eb20a64139834481a3035401284b50a7a034206ac02508fa000401d8d972002098439e8555096210340f784b281a346bc12e84b0818b471c251815103161e2c293894f164e3f1c2be825d01c5030e3ad80c4811f00947648000804b009404780010b6201aa060c43f08ea3b6a035c47526a1013e9a68000804b023c000854d004a120c027803b096a00b403580b592721032035cff5095a41b40a584d9234e165c25887cd1112207400f853726a61c642aa404f804a120c29e854d00020ba40fe84b520d612c2012c53d0abe153404784a3000211ec2d682ed004a01ac258855501ea103420b804f03ee415c259849f1fba3eec340868b09b6043c35c40a392ce0f52012c4a30b5a146c47d847b03f6137451584db1e2e00940518252813f052c26c83931fe10276353943e811f500404784af013a153425784910a7a157c0fe84ff036e1104411849f090643bc28985810966079c522409da35e12c2047d401000212d4174803a811700ec2214073821a00ea035c25b08f6021c8be801d0c660742000c053000236eca00800109550076043852108e5005e0d889b9003a286a002c59909b205041074001813e001400b808f0116000403580ef07c601cc07d82c1123e2e74208400187c6014c000805318fa0274730408b800a01ac045807305824bc494d409f80e60cfa047c06b011602d40358e25000a005c03580730116447c92d812724d2023c1f182c100a6027c0d28147127a1bec2de408f80a635a470f80b90a762cda045c005011601cc00b8053011e030406183e31cca0b4464240c380a6389c7b98c648183005c061408f800a022c039806b002e030413a80d1028603545be8053011e23540d487c681ab0304002801700e6022c068814307c609d4029808f0f9a380c3b3858d11aa3202068c27500a6235463240c1800a0b04045807300d6005c0298c2719b603cc1f1809d19f6125c2d480c10b4a3e6468140c1930a3d14493409d81e616340bd9327218e072a045c0c101160272061c05319fd03060398017000a014c0608cff04ea399419f859925de3b5c9fb40c1800a01cc029801700d6030467f8275010e11dc17885a90a4e125c09e8c11067e03bc01983e301221f3470181c502e24b642ba8709231a15bc2e7838c818301ac0398017000a014c060858d1c5633ec606813f0466415c72240c180e60014061827501de0302061c07300d6005c002805316b2336c67d813f108208cc6724001800239aa060c13d01c2023c0bd87cd1c56380c9fb409589ae15ba039c09500e60274035801700a6030424b80c304560b346c340c388f2020c8c6821b0add0306029801701de027404f81a5028e2ddc0298017018203bc035925b24d2049c10c80d0813b005c029813502ce01ac04f80ef218a0274061844d1385030e24b813502ce431446f918d0ade113436a81030776137c265857d0aea16bc1938752813b027c00b8053026a059c0d28147126101ce04a806b002e021c039809d08f2035204ec095002e014c077876b013a0f7c7328599039a1ff47bf91a719fd02760298017012a03bc04e807300d6001448f83e9018616647b7892681872e74734409d80e6005c07d8087012a01ac23a81ad0add01ce04a806b002e0014039847902ae25ec92d80ef01f60b0404f82bb00a602740a0829913790276160809f0576398463e82991bc2124402388e7018501ce0298017012a0304077809d00e60eb41d383990752035c493892d1236247448b85c10f221b0c3ad837b125d035e04e80730732005c04a808700d6027c07d8e79042e02ec06e812508ea46342b7803d08ce1b542e8810681a3014c72280011c7d01ce002801700d6025406b809d01de014c1b7891f07d20f84068810301fa0414489817b19f601cc7304105820a045c8c0891d125e1bfc339919281fb113449040d181de014c2b7892309b239840688cf481af02740298017012a0014060808700d60b0404f80fb057e) (ReplayFast.packedGroup 6 0x13e027854c83f31b1c39541f781ea16220f9d4d3075500de01b854c83df11d438541e787960e641674117889639ec08b8619262d072e34b8e14838b181432341c3893604ea01dc35d001200ec20d4035801211d433b8c391ef21a4c6298c5d031e321c042849b237a0fa42bf8035184a495c73d8265037b178c36a868908ea041a0dcc47508e62b642928fb0836f126c042846d0712028c2be4035825600d413f8829012106c633b81b0836b126c78241a183424eb20cec2d7051206720d9c4790936066c9c68be7078e3c42036c49b0a4e066c036413f8ea6068409f41b1935a267c25e89b2822f126c8e04095812a473201dc1170075022e0458117088506b67bc828e8357126c88d8f111e12078a0d4c06501f5069e2d0842e834b0c6c29941a387b61d520cecd3502d104fe1ed8f10822f52b407e40e596861aa2065c2f30b5218644eb40c98372039203ed4611295007694d80fc802321fc9ce4009896a03f40428129019600242538545002200742af800c803b120c044807c8023157c008812909ae03bc019801d0f963cac861840c803b469c241401181fa40042a28085025228ac0d78089021a045a006c1d108f618cc00e4009819604f406580090002067409f84b50252135c07e80ef00662bac3e787cb0f9a1ed47958e030d96032405b8733299205c48ee8010801312d4000813f033a03f4a5680cb093a03bc09e80fd295a00cc09484d7006e02443e787cb0f6a3cac06480b7001a00220cec4b501fa52b406580890252135c0d7810d033a0f2405c80ef006603243f287cd006e02420cec4b5035e032c044810d01de00cc09484d701fa52b401b80910f9e1f2c3da8f2b2186032476a8404827f12d4065812700021b2c07e94ad0966127c82c8562819712d40d7854d048a03f201bc275093d003e9d4838e801351f4699400785fe04fc01b827d046203b400380cb03f21f94004931c800f03b4405880d0fca1f0ca57800704010006000800e831f0004618418b800235020c0c001054d05fe0008d3882f7000468e4179800230ba0bbc0011a3d05ce0008d1482d700046864165800232520b1c0011a5905660008d1a82a700046a1414f8002351a0a6c0011a4d051e0008d128287000469441418002348209dc0011a9104de0008d2480ff123c33d82aa80fb03f4a56803b093e12ac03f807c826b367c2b14129800204a407e8545007a014400784a7089e1094214846312be01ec30c91e2825300f423d9106823f059436d4117895612c4257903b08190456148837e821f1c9c12093e5034d043608680f509f9043609480f509d504162cc80ef006e136414040fd80020a2a070c737091e164ca5340dd81ae031433b84c7000219ec2da8d4881af52c406ac0011a5d034625e8ae0818b31ec060c0011a8200f42278a85090502a60548472816b19ec52d40a9905e15cc051c52512b9027e25988430905023601d843280ab0a6c20d401180aa10f2007c28b000b120c002800f022a00447e180818ac60bec2584011800a003c0088005001e0454a5680610ba612d420684b10966012406b4011835e1aa2007c005002215340078061010200b48b887cb0142093c258400f89420174002808d295a027c0a280ef014610cc26c8033001e4e4422140a3813e03bc0a28599094201748b887cd1c0609b204fc4a100ba023400894ad0a0a0d3401684d9029603c4007939108c90236008808d00c2020404f855105f60eca040d4ad0101027e01691710f9645b4051408d80223264a56808d09fa140c07784eb0b3213640178280811b52b4046834d07ae136407780330b320a02046c08d0b3245c407987cd1c0623d2046c9671a99020621982fb078501863c48504808f119421e823f0789006e07980a8802352b4008801b24da054c44784b5011a158a00dc3ff0582018ca56801b094a4e140c9926129d20ab403085510a0613ac1d98517008e1d62030c4b50296158c206802d0eb201843f2826f23f1006ea56801b0a0613ac2c488a708dd006ea5684b50296006c25784d9236a180443d891507a9006e016814b1d8205c400d84d901e2003c2b14011802249b400b859d295a0204281846f224a0eca040c55504f652ec257406189b2145c3ac87df0fca3cac3f48e890f9a21ec17a8f2917b614d41c7835704f21c5482583b506060ee2023c7e905e9006e2cd80810d3e100200bd38517a60ab400f8284802316742aa94ad02da0044281804709d50046a568011270a064c0cf8297131601842bf85b3005a09ec09b83e70e32027a008c017111a09ec00894bb0879004613d80112976100200bd4ad24c2464414b8061005a005c00d406180c20f5a00bc02d002e1364078800e811b12bc2c784b0803704dc2024017826e1002002c483093e006c0028017011a02d40ab8efe816b006c046807f0955023600b8245095601f62cc840d0ad6153200bc005095603bc2cc80fb096a00bc0a0808d00fa1ef43e087e11c061d645c18f951d3a103405b83df02e2055c00b8b270b7d01f6017807c811b0e7c03fc07f0a99014e2528ba0800b014c255854d048a155407784b5005e001403ec24f04be12c2029c5550af2127c2aa82750956166447c401b8906006c029806680d346bc23740679b2e1532029c01b007612d424f8563009e47448d38275095e1f3c4bb87b5206d)) (q (ReplayFast.packedGroup 6 0x3c42e480fc809f013c019808f02fe46bc0a9404f82fe023c07e856f09da053c245808f009e059406d8153223e1634272805fa77e05aa027c035011e054c272804f0b1a05ea027c0fd089a01940a78035011e14bc02781591ef203340a3817301ba105403f8176809f03f4226918d0ade00d4077804f0a82151c50584c715f63de406680d70c2a18648fb80a1057e294c5588a97046a0b1c2c38a80809f04f449b4035829e013c07280fd006a3de40a04035820203f42db81af011e11dc0398495087e00cc25f91871ef23c8c08a80350212050a027c0e501fa16dc23b817f092a10fc25f9187020203940bf808f01fa16dc23b843f092a12fc039803300be058c0278693022a0426078858b0e6e22947668a1680bf01cc01981af01b603c40398033046209fc26d80fd0b6e11dc21f8495097e022408a8ecd09de0424307805e822b10fc24a8437086a00540e24109835a274a072c0fd0896023c0a980e5029e06bc06d842d020203f4047856f09da03f42db837d1dfa02842728089021209d47bc92c1052a06140e141098b6e05842f382bd15fa070a080c0fd0d2e046407e40e5a35e00ca06bc0fd08a216d434984c68143035c07e408f81fa125c2d4847700d63bdc0384087a09e1562038c0fd000e43040c5404f8d26072a01ac137002e051a003c007006a0532003c007009e054c8e88164809f00cc0038165005a005c0bd916f0f960284027824f02fd013e07e804f01aa11d424b843f023a04ec00b817b0066001c0b2802d22de1f347018145009e035407e84751f2a03cc34b859f103a14bc26c810501f614dc0b58777010e0294503404f829e00d40a680070a46059201acf7901f9001e806814f000e05440b5801702a600cc01a833f00e2013c06a407181fa49f4a3c814c800f00cc01a817b067e03f42978033000e035493e81091eb605340a9817f298e01c2003c4d9000e3de40a64035824e05740ab816b02f603b407e852f09b21d643f58f2b02a603943ff80d511da2e7409d4033831e00cc0bc8193006a31fca5d8c7a809b09040ad92df1a1202f487f87328067023c25a847702f2064c0428035027e01340ca8033038231242db81b525fe040497f85b709363c4485381ab0aa62ea40b08114838305e40c994d1187100ce0ca81790066064c25a813f259a312407d813d18ba024476b858d01de249c0e689110b6a075a0cac03518fd023e25a808f1dc63122047c08f032a05e40198193035e04f404880fb0f9a380c0e094d1187216340778251039a075e0ad8c3e838300d47a88c82832b12d424d8f98832704fc13a8c5c82f30134612416d8d465242081c5a921c20ec423440b3863a0ca419686451d0d00d60c780171892002424b813f08ea040c26180350336149c0598ba0827f063c9b884b48233112c9854103802e31242258008810f021c17840f98e061b3a062c08523dd0266167819907a63c42026c04d011f12d462e9371031d013625a8f790d820314624800908f203ec0478099078205a4081804d18f205e424d80ef0232033c07c8c68823305e41608658809b3124004808f018a11e404c83c102d20134081c1b3031d013663f80c5011e136462480ef001211e404c83c1080e03ec160818f067e126c1f18659067e033c63584e5140627d4081869d26fa013450789ed06f227ca04cc099011f31240048479011e4b4462940c5989200240c7844b0189023e16081f50842023a080cc7f096a126c2228f990d1231ac0678c870dce2bf464240f989ca2492062c47f1d92099462491bd0011023e062808f189203e48068157020a30e207cc1f501330b0499c408f83ea1b0200bcf27002d013e0b58591067d008628d849711f619a42658b92802f03f4027819f0b62498400b80210326129419784610aba023c2ba404fa4c20084000804f118e005c01084a5033e023e7ff813e809f00843268000802f005c03182c10642013a00bc08f002e129401080010a36115c027c021032612948538118802f16cc0c984a50042023c0008bcd0e8634c428d804f002e500c04292610816070419b87f7033e49c46b1855506d24b143598637052611cc2a48372811f16cc34984751195005e0c985b328061294042804f011e49843c18bd32236067c9c2801f002a2c4420481e31b36411422b822901323b1408086992852005c0b64099a70a064c88d80210571023e027808f032616cca0184a5008602645e68fbb0e864984265808501c63bec192805903e102660108000811f064c2d980210086129404280010a362f3491691990e863352027c08f009e2f4a047c5b3032612942ba846122fe00845688000809f16cc0c985770e92008496593848043064c8a58bd300ba0164027847d0c061a0477d81ff011e013c0fd8bd300ba11f48a586030d0211246aa86a500b23bec9c28193094a02140108ec5070a196c0ca86d50db248ca047c04f08fa07f429e4021809e40340eb81d917a6016402e801508fa452c30186811df607ec224919f270a0264010801f032612946aa890d040617ac047835528160c1407c404f83f62f4c02e801f2296427c1008205096a013c8cf8284809f00dc02781f383e61212102c475065d08065e9805900ba064c4558d9b03ff16cc8aa41fd915e0cba0fdc8c70b5a146c5e9805900ba064c23d8d631df61a9c0fd88c10a95) (q (ReplayFast.packedGroup 6 0x184338863508c619b42fa82c100c61b1c3088f170e5a02f40ad8aed069e1e5417040618f32142c0114057883639b4273909706c90136003868b05620034012801f00a617d42e28007003a129c29082c100c63cc2011d3b1000d007e012800700a60014003801f0046014c00685850b860b0403184a705621a2c2fa8081037e013433686710bfa118c02b831907fa0d0c3978555059e0d2202bc00d0582018c19983f502de103a026c0070582018c158868b0bea0034651804d07fa001c158868b0bea1ac42628292803f001c00e8023001a0b04029806300ae129c158868b0bea3fa418a80b101020c040df801f002a0a24941932f0aaa01843cc87550126048a030c007094e16142e1867108c6025c0f3834880af001c0298004802300b4008404d800e1c241608063094e3eb43a685fd00fd00fe02980728047001c029800d0b0a170c1608063295a000431c84a705621a2c2fa8081009a420c01f80572342008a02bc00700a652b401980f30955008e50889e913ee27bc0118a14807f001c25381f90e0200fa011c3bf07061ddc011404d800e0b04029806300021a2c15885f5094e020400685850b8652b4026845906ee02748c4870109de48dc39586d109f50136029800d095900fe31a8670804712e444e88a3104221340c083130595003600382c100a6018c00680010d1e0ac42fa84a701023fa47ed8083033239ca006c0072206014ca56804d01de00fc23d800d00460094019854d095e04f40398057297a3b0426b8171116a3d5202bc061000e15fc2aa94ad0066474c2bd87cd1c06071c0b8805700e501861378ec70b06153202bcec1000d013601f80530955003601f80530956007400384a70a424664319847b295a00fc02980fb0582018c34782b10bea00340408909004615fc012803301de015c03084f303da013468482930aaa15ec2c18f1723a61c943e689e31c0607341ef838305c24a4c4ec4061800e01747e8820902e2043c2aa857b0b06071c76b91d280af001c02989090a99008e0038085007e009402994ad0046056c07d807100c2128402b8007295a03ec03084a100ba1ee4074919127520b04031808e80c3001ca56803300c2011c079858d124d01c600382c100c6129c158868f0162015c2fa8f1107f206640384023800e0b040318023032e066404382b10d1e3fa42fa8e730105021e00380230332065c01282c100c6021c25093a9232203a4047c3f90d2a01b2043c00700a600fc01294ad0066018402380f30b1a22c2011c0070a4200fc01280531d821ccc090801f00463fa40438046807f001c029818708163f6c0028155007d021604d82068107001c02d94588103001c18e8329032e18fa03fc0071f2618fa03ac007001e0bec2e584d280e70204003407185ce0b9411e829280db0724a178f6680bf1cdc27280d115f9015e0038059032e02ba02ac01d08c611b42e7812500ea18da01ac017006a059a009c0070026005c01a80550066015c2528f11015e005474191c502d206740788a9b07520ebc1d0812701f600cc02f8dc51bbe354c2cc81cf123a246c48f835b07d21c6a02fc05f1c0e04146af405f800e00cc11881168027001c00b803500aa00cc02b8ec1094a02bc00a91c502d22a6c0228d4d005e02e46d98da31b1e1d6420b81eb0025015e003805508f24cc4003805508f2159c06280572802029202ac01700da017c078805480db012c07d405f802e00d41cf4055809600ca029d371000d012ea588006806b00ac0128053000d00ae0158475000e00ac01a805500960ad48ea806d004a1294293819b002e031432a81b701c65324092807103ce0b3c1d080fb00be245c496891f042a24aa02fc0f3006501561b380068097001c01a82b50056475401285270336129400b8475018a06dc07194c9024a0b3c1d08785089603ec01980f113b500d6003819b094a3c42015c007094a00ac23d938d111e056c04c402b800e005c293819b094a012c02a847d00823b7c07194c9024a055c1678fc706520ad40158efb0b8e495c343803480ab001c012801703363f6401b852700961294480896b1dbe038ca64812500be01cc2e383cf0c3e1dfc094803303e625642cb805480e7001c37a819f21e9017e003801703363f64293804b1dbe038ca64812500e2017c1e785c70d0e1e846b7816e80e30e94838405f800e007400b85270096009476f80e32992066c0928fd9006e0acc2b4861f0cba2124332805f0c4218a420e841f0bd648fc1a8846880bf113c20c80fb08d100d6338866d08c618242154025800e00d40128005094a066c7f04025800e00d40128059003e1294293819b120225ac00b81a103661a5c7399494806b001c9c6888f0236001ca64815b0336149c09284a501323f1c2a1855c804b4e4c003401d810a001e07e8007004a007401a80c0803b03f40038b9d00be059400e800701fa01cc24b80171ef24da40a6817b02760354123853080bf007407e8451000e125c8e08083006a495c0de8e7a804b5004038401d800e00740384007806a062c003801da80203f2003c153029e123c2c080fd000e2b0c03f8165003a05fc2728f790192180c146817b004a017a03fc0070b02144c04a80fc80e703f4093814b24b6059201ac03501fa112c9a4404f817200bc20b80490e8d00d607e808f009e2b0c019803501f6) (ReplayFast.packedGroup 6 0xfc01081ef1c1a1cdc0708d5f02b603ec4e34021800a0074003844b002a3de46e28475001a3344001804b006603b4063833f0936178c2f48bc1178a3e4423981af05e616a401180fb0c2a181401080b30206205477d403f800a00347bc875e8033001470340118c72000c2cf801909b200740038005002a2f14001804b006600b48b787cd103a1f2c79581451782126c0088e291c1a357c0dc819b1ea602dc02a4019800a3344006c007003a40342258015093611d48de85e924ae1504a0081d4800700640018f790089000ea00801d000e126c23a8019002e112c8de85bb007e00547598615036a012c01980031ef217a430c860503062054067800d008e338a006c0050cee01240268231199e38540068cd2809b3314660805f198d01260028ee11991011e5268a51149e292c3ae84e51cd90066003801d08ea112c8de849b280200542f485e30032495c13281068033012c0198cb300070074003801508ea126c00c8047002e112c7bc85e9031246f475981b50c2a00fc0c1857f0cee181440a80cf000601f44c8899b0d5a08c427c8e6d0586374a023c0070032112c7bc8d8f008e4a3c8338da2808f005400c8f791b1e08c413a802d0bb21dcc6dd4019a80200640028d988033001c002801508ea126c00b80190896062426181b51c1a38543028e07102a144c17b8df6803300147094015800e126c23a844b167a130c3498647002a1324a008047000e00143dc821f0031011e0038005034a22ea022c0050c0500fe00e80070dce068c78840198032189a012c005051d00663dc88e0801b1cdc02f864a800b014c0038019000a003420680250ac600fc00b84af1d8214642478171008a12b42c587370aca220c3f6810a808b001c0128563003200fc3178ec102e201742508ebf052e00342068017095e14640008005295a00cc07a80b902161fbc795821309ae153c19f8583138900fe003800d081a52b40198005005a12ac09580b9007e135c8548f52807f001c00e94ad01f60064012800108f612ac01f84af025e00cc079800d081a001409582c100c64ea42508045095a16943c38441096648e440a842302da13a42fc86050c0e09e435c80f90a0e25f4051876d1e6d011628d8005011200342d5811e807f001c006840d000a04aca568033005a14647ab81750a3d009600392b70033001ca568033000a00b4160803f0032014c031855f096212bc0248017095601cc09592731de6120c3de81ed1efe4c0c2594023800e007424d85a90a3602a200cc007007e146400294ad0066006402984b1262a214c3f6906f1fb50066003801926e2158a00cc007007e14642ab94ad00660064258931505ee214c42c84ad102e1f1434a8007003a000403985b9081652b401984b10092157c160806300464594173826f052e0ab4154806d0c5e4364133818d096607a40f2804301b1008e00394ad0066001401680248033001c00e8557007e0014a5680330936011423a80471b46006401187551c96162c39b81b1232a38f409c88a6808f00fc0be8004808b001ca568033262a214c01f85191b9100fe003800d26e21032013c59b08e214641f94023800e16ec5684019800e126c16f400580a60014069854d0032008c04d85550d1600fa011c00d0d5100662a680d31d92008c0338554800b001c2a680190582018c020890710060012011c007002e0034a568033081a12bc259848304ee147200cc007001a006401385d3000e011400c80750582018c0068073081a12ac25984a71fb63fa405881eb0046016419993b507b209bc144862d0aaa0d6494c8110808b001c00c80750582018c0068045008e0ac47ed8fe90162008c02c833328260f74173866d0c16184c73d4045800e0034013d2b7009a001c02080e68033001c013804500321552022c007004e0114026d41100090116013803f800e0034a5680330ac61034255812d0965009e00384a501d201d416080630342067c199800d05623fa495b82e3008a1fe42aa840d09620cc42594025845e0954121806f108e3cfa011c31d21b9007e0f680068033026c002400d800e0b040298063003e200c0008007003e061c110938f274e4fe4056815508be006401380bb055a0034011824b28521a042f58131062218741ce81dc8047001c00f80531f861534003800d003e02b4156829724da4fe405d80b7274e0d5c0c382210582014c0318803295a00cc011826f2746157c1994023805a12c420b80490ac612cc31781eb215609a2006c007003e014c7e1854d000e007c05693f90032061c0aa82db03ba02ec0f194ad01fe0c7c1608063017a4e3c22f93a70046001c05682d705b24fe40138019030e055416d81dd017652b407f834704160d4c075800d002e4e9c3cc8053275e160c19a40238a7e1c1c7d8842a803f008c01f8007171e001c00f800d00a600942e28ec1032e13bc82486a70d5e0134396815b03a501360068053004a171423d88d88047001c00682b10d16008c02e85fb1fa2057c75e866c8047001c00e82c100a6018c158868b0bea129c040801f1212148400694ad0066009402680610cda19c42fe846300e201fc0118f9309e6171402b80fb07fa243c27d407f800e01c434582b1001a007c2908025009a01844848053295a00cca0d80578b8a0ddc02b4071800e1a2c15884a7001a007c2908025009a)))) (q (q (ReplayFast.packedGroup 5 0x3cac040875900f20052014c003006e00fc25981eb001200bc0068029096244fc127804f095e1ef42068817005604d201fc00901da00bc23e800d0f0e1a0425884d7049e46bc3de84af0fc2205c861840d005600fc2b18001206e4ef2032c6130c16109a00ac077002900de8058003006d014e18d831900a500ce03280fe805b00b40194019803200ca00ac015006501e607b803280ef09340194071889e00ca01ec03d006500e601c8032808f011c019405d80ba01fa014c0290109015e03885d68097037c006402d808e01e200cc04700f5005602380768023005c045400f801212aa006c0570007004400a8f790006012c01985d900320034016814522de1f3470180f324922c246f38b9d23a2378a003c00f000d001600281a6806f001401b408d800a0232044c0050185021e0028f08805300a4003401d803a1c2a042c25f000d020e3cf80068017001400540819aaa001a03fc01d03a101f600e947280eb20540034073a472001a038d3a9000d01be9fc800680db0014893406ba322001a033d28f000d018e00e88da80c30074112405f911e001a02dc05b000d016602c800680bb129c0034057800a127a02ac0050d35014e00282b880a302ac003404d800a0a42024c0050529011e0288006807f066c0034031830e001a011c191000d0086250800680270174003400d800e012c00c852f002a112c00181af08ea126c011800d102a181425f80130b81003600c852f0096004c003801d08ea00542f4849b003214bc011818300061664008804b006600841188031001a112c0d785c10b4e28dc03586150c3207bc3784023800e112c0108023102a2e74001804b006600342718ce280470054305844b009600cc00882310006012c01980f3035e03ec4ea4021801a3de46614019801a3de400c8cc30022012c0198231000e007400c8011001a00542258003035e012c019849b19e63c8c07980fb1a0216940658cf9235e338c76f881519fe07bc3058605016900660258033005a004400680151ef2000c0d785d908ba00848ff8ddf027a024411880188043001c0258003035e1174019802d00223de4225849b1e4600846f383e90b4a04f405340218096005400181af08ba00cc01680110bb208c413f890300331f3c99087ca8023001c00280111c2a2e7424d844b1e4600346688e0723a23832008c005000e00342258003009600cc008801919a2381c709802d22de4a3c3e5916d1bed00660088007000a00342258003009600cc6688e130d124a3c1798df7212e3832008c007003a00143ad800d1ef2112c00181af009600cc23a849b0c72004400c8cd11b8a04f407680c7067e) (ReplayFast.packedGroup 4 0x1c01080190086136c005854102aa014c0368033017e2c34030400b8006004c00b804b0042007c2dc853f00aa002c1f6805311761c7200fc4db003a00440018013000e008400c804300a601b4019801f017e018403e802303c1007e01881de803b11ec00c86810042014402d8059002600440438053006607942a081dc8027000c00c80170022009c009801d003d009e00c804300060044031801f800e007a010c06b002e000c0088021235e12ba010c0030961001e00b8006803b14248d7878e80333b240018011001a005c257854d096608c413f91af096200bc2aa80190882000c00b84af002246bc258853d08f6019c02b83f700a90066001801108f63b242a684b3001a08c413f802f0aaa058400b84af235e12c4010800b0eb6110403380730ac6012c00e87d30e6e01bc3064011807a11ec0238063007e009c00b852f000600340388011084a109c4218019005a136c2f180650c3206ec73a80750abe027c258854d00ba09fc272804b007e005c0058011011a1cdc2c5875b004e2bdc5418aff079a14fc0ed80490e1a0eda01fc003001d001e00391af09a100e603483b2805f0524479402988de09641d940278072241200ac0290006003429e855f0956010400b8d97112e3b2402280270aaa1034241835901724fbc08987ef0ac6)) (q (ReplayFast.packedGroup 3 0x14003800b002e0034000808923a239b2006c007000a005c24080890001002e00184aa800f000c0028483002a00342a68007001e04cc2554007802a153400b91d1095d00160018007002206a40788005006e245a002c011002a001c07881a90a5e001401281f5009a0dbc1d883a907420ebc496891f123a246c36186fd08d61edc45b871e800b005401280070022005407881a904de0014488810d00be12ac09e8ee5005100160038011035203c400a8911000a002c27e94d31dca1dea005c011000e00540d480f112220014086805f027a3b9401c4005801a08c416e813d0009001e00c847b0d02007400880030026) (q (ReplayFast.packedGroup 1 0x3cc0d4800b006a00ac0fb89108017001400381af000600240d4801a800f000c005800d000a001c00b8001011200ec24084e71cda0abc0418364801b) (ReplayFast.packedGroup 0 0xa8005000e000c00481af0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31940 : (runProg 6 (evenMask 217) (s31940,get4 s31940 0) p31940).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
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
  have Z1043 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1047 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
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
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3895 := (m.poolC true [7] [4, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6097 := (m.poolC false [5, 63] [24] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [58] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 63] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 53] [58] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 53] [24] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 53] [58] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h21 h36 h38 h44 h54 h72 h74 h85 h98 h108 h116 h118
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s31940 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3472,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z909,(R Z5019 u36 36),Z909,Z909⟩,⟨Z1647,Z6654,Z1647,Z1647⟩,⟨Z2639,Z7665,Z2639,Z2639⟩⟩,⟨⟨(R Z193 u72 72),Z3750,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1109,Z5481,Z1109,Z1109⟩,⟨(R u37 Z1959 37),Z6876,(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R (R Z2881 u52 52) u54 54)⟩,⟨⟨(R Z616 u108 108),Z4526,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1329,Z5847,Z1329,Z1329⟩,⟨(R u44 Z2233 44),(R (R Z7035 u54 54) u118 118),(R u44 Z2233 44),(R u44 Z2233 44)⟩,(R u121 Z3132 121)⟩,⟨⟨Z739,(R (R (R Z4849 u8 8) u36 36) u72 72),Z739,Z739⟩,⟨Z1512,Z6258,Z1512,Z1512⟩,⟨(R u44 Z2436 44),(R (R Z7389 u54 54) u118 118),(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3288⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3536,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z970 91),Z5091,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u98 Z1758 98),Z6722,(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨(R u116 Z2694 116),(R (R Z7709 u54 54) u118 118),(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨Z320,Z3830,Z320,Z320⟩,⟨(R u21 Z1162 21),Z5587,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u101 Z1997 101),Z6924,(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R u121 Z2930 121)⟩,⟨⟨Z668,(R (R (R Z4741 u8 8) u36 36) u72 72),Z668,Z668⟩,⟨(R u91 Z1383 91),Z5984,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u101 Z2311 101),Z7086,(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3187⟩,⟨⟨Z770,(R (R Z4876 u8 8) u72 72),Z770,Z770⟩,⟨Z1534,(R (R Z6338 u54 54) u118 118),Z1534,Z1534⟩,⟨(R u44 Z2452 44),Z7453,(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3312⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3596,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1021,(R Z5274 u36 36),Z1021,Z1021⟩,⟨(R u116 (R u98 Z1847 98) 116),Z6782,(R u116 (R u98 Z1847 98) 116),(R u116 (R u98 Z1847 98) 116)⟩,⟨Z2811,Z7786,Z2811,Z2811⟩⟩,⟨⟨(R u10 Z460 10),Z3891,(R u10 Z460 10),(R u10 Z460 10)⟩,⟨Z1201,(R Z5710 u36 36),Z1201,Z1201⟩,⟨(R Z2059 u72 72),Z6954,(R Z2059 u72 72),(R Z2059 u72 72)⟩,(R u57 Z2950 57)⟩,⟨⟨(R u10 Z684 10),(R (R Z4777 u8 8) u72 72),(R u10 Z684 10),(R u10 Z684 10)⟩,⟨(R u27 Z1402 27),Z6056,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2368,(R (R Z7160 u54 54) u118 118),Z2368,Z2368⟩,Z3239⟩,⟨⟨Z793,Z4910,Z793,Z793⟩,⟨(R u27 Z1559 27),(R (R Z6482 u54 54) u118 118),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R Z2484 u108 108),Z7506,(R Z2484 u108 108),(R Z2484 u108 108)⟩,Z3355⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3666,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u21 Z1047 21),Z5431,(R u21 Z1047 21),(R u21 Z1047 21)⟩,⟨(R u101 Z1891 101),Z6833,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2845,Z7835,Z2845,Z2845⟩⟩,⟨⟨(R u91 Z550 91),(R (R Z4038 u8 8) u72 72),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1249,(R Z5767 u36 36),Z1249,Z1249⟩,⟨Z2170,Z7004,Z2170,Z2170⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z713,(R (R Z4814 u8 8) u72 72),Z713,Z713⟩,⟨Z1477,Z6106,Z1477,Z1477⟩,⟨Z2403,Z7341,Z2403,Z2403⟩,Z3267⟩,⟨⟨Z826,Z4963,Z826,Z826⟩,⟨Z1614,Z6570,Z1614,Z1614⟩,⟨(R (R (R Z2567 u34 34) u52 52) u54 54),Z7555,(R (R (R Z2567 u34 34) u52 52) u54 54),(R (R (R Z2567 u34 34) u52 52) u54 54)⟩,Z3413⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3491,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z925,Z5026,Z925,Z925⟩,⟨Z1651,(R (R Z6678 u54 54) u118 118),Z1651,Z1651⟩,⟨(R u116 Z2676 116),Z7676,(R u116 Z2676 116),(R u116 Z2676 116)⟩⟩,⟨⟨Z247,Z3756,Z247,Z247⟩,⟨Z1135,Z5493,Z1135,Z1135⟩,⟨(R u37 Z1969 37),Z6883,(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u116 Z2891 116)⟩,⟨⟨Z630,Z4666,Z630,Z630⟩,⟨Z1355,Z5851,Z1355,Z1355⟩,⟨(R u44 Z2242 44),Z7057,(R u44 Z2242 44),(R u44 Z2242 44)⟩,(R u121 Z3142 121)⟩,⟨⟨Z753,(R (R Z4856 u8 8) u72 72),Z753,Z753⟩,⟨Z1516,Z6276,Z1516,Z1516⟩,⟨(R u44 Z2440 44),(R (R Z7396 u54 54) u118 118),(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3295⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3550,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨(R u91 Z979 91),(R Z5117 u36 36),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u98 (R Z1762 u97 97) 98),Z6733,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨(R u116 Z2698 116),Z7722,(R u116 Z2698 116),(R u116 Z2698 116)⟩⟩,⟨⟨(R Z326 u5 5),Z3859,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨Z1180,Z5606,Z1180,Z1180⟩,⟨Z2009,Z6932,Z2009,Z2009⟩,(R u121 Z2934 121)⟩,⟨⟨(R u10 Z672 10),(R (R Z4745 u8 8) u72 72),(R u10 Z672 10),(R u10 Z672 10)⟩,⟨(R u91 Z1388 91),Z6008,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u101 Z2320 101),Z7094,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3203⟩,⟨⟨Z774,(R (R Z4886 u8 8) u72 72),Z774,Z774⟩,⟨Z1540,Z6358,Z1540,Z1540⟩,⟨Z2463,Z7463,Z2463,Z2463⟩,Z3316⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3615,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1027,Z5323,Z1027,Z1027⟩,⟨(R u116 Z1854 116),(R (R Z6790 u54 54) u118 118),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2824,(R (R Z7794 u54 54) u118 118),Z2824,Z2824⟩⟩,⟨⟨(R u10 Z481 10),(R (R Z3982 u8 8) u72 72),(R u10 Z481 10),(R u10 Z481 10)⟩,⟨Z1208,Z5735,Z1208,Z1208⟩,⟨(R Z2063 u72 72),Z6973,(R Z2063 u72 72),(R Z2063 u72 72)⟩,(R u121 Z2974 121)⟩,⟨⟨(R u10 Z688 10),(R (R Z4788 u8 8) u72 72),(R u10 Z688 10),(R u10 Z688 10)⟩,⟨(R u91 Z1424 91),Z6078,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2375,(R (R Z7171 u54 54) u118 118),Z2375,Z2375⟩,Z3247⟩,⟨⟨(R Z801 u8 8),Z4922,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u27 Z1572 27),Z6488,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u57 Z2490 57),(R (R Z7519 u54 54) u118 118),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3373⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3690,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z5439,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u101 Z1896 101),Z6850,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2852,Z7842,Z2852,Z2852⟩⟩,⟨⟨(R u91 Z558 91),(R Z4082 u36 36),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R Z1253 u72 72),(R Z5773 u36 36),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2207,Z7010,Z2207,Z2207⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R Z720 u74 74),(R (R Z4822 u8 8) u72 72),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1496,Z6116,Z1496,Z1496⟩,⟨Z2414,Z7351,Z2414,Z2414⟩,Z3271⟩,⟨⟨Z830,Z4972,Z830,Z830⟩,⟨Z1626,(R (R Z6589 u54 54) u118 118),Z1626,Z1626⟩,⟨(R u116 (R u98 Z2581 98) 116),Z7566,(R u116 (R u98 Z2581 98) 116),(R u116 (R u98 Z2581 98) 116)⟩,Z3420⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3510,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z933,Z5038,Z933,Z933⟩,⟨Z1656,(R (R Z6702 u54 54) u118 118),Z1656,Z1656⟩,⟨(R u116 Z2682 116),Z7681,(R u116 Z2682 116),(R u116 Z2682 116)⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z3786,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R (R Z1145 u85 85) u118 118),(R Z5543 u36 36),(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R u37 Z1973 37),Z6893,(R u37 Z1973 37),(R u37 Z1973 37)⟩,Z2895⟩,⟨⟨(R Z642 u5 5),(R (R Z4733 u8 8) u72 72),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u27 Z1363 27),Z5871,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2276,Z7067,Z2276,Z2276⟩,(R u121 Z3150 121)⟩,⟨⟨Z758,(R (R (R Z4860 u8 8) u36 36) u72 72),Z758,Z758⟩,⟨Z1520,Z6288,Z1520,Z1520⟩,⟨Z2444,Z7410,Z2444,Z2444⟩,Z3300⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3570,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1001,Z5189,Z1001,Z1001⟩,⟨(R Z1787 u36 36),(R (R Z6745 u54 54) u118 118),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u37 (R u21 Z2720 21) 37),Z7770,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨(R Z349 u72 72),Z3873,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1184,Z5625,Z1184,Z1184⟩,⟨(R (R (R Z2034 u8 8) u36 36) u38 38),Z6940,(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R (R Z2034 u8 8) u36 36) u38 38)⟩,(R u121 Z2941 121)⟩,⟨⟨(R u10 Z676 10),(R (R Z4751 u8 8) u72 72),(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u91 Z1392 91),(R (R Z6018 u54 54) u118 118),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2351 u38 38),Z7117,(R Z2351 u38 38),(R Z2351 u38 38)⟩,(R Z3209 u118 118)⟩,⟨⟨Z778,(R (R Z4899 u8 8) u72 72),Z778,Z778⟩,⟨Z1546,(R (R Z6390 u54 54) u118 118),Z1546,Z1546⟩,⟨Z2470,Z7474,Z2470,Z2470⟩,Z3323⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3642,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u116 Z1031 116),(R Z5381 u36 36),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u116 Z1863 116),Z6801,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨Z2833,Z7806,Z2833,Z2833⟩⟩,⟨⟨(R u10 Z485 10),(R (R Z4002 u8 8) u72 72),(R u10 Z485 10),(R u10 Z485 10)⟩,⟨Z1219,Z5748,Z1219,Z1219⟩,⟨(R u121 Z2102 121),(R (R Z6979 u54 54) u118 118),(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u121 Z2978 121)⟩,⟨⟨Z699,(R (R Z4799 u8 8) u72 72),Z699,Z699⟩,⟨(R u91 Z1428 91),(R (R Z6090 u54 54) u118 118),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2379,Z7314,Z2379,Z2379⟩,Z3258⟩,⟨⟨Z807,Z4930,Z807,Z807⟩,⟨(R u91 Z1586 91),Z6498,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u121 Z2523 121),(R (R Z7536 u54 54) u118 118),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3380⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3696,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u21 Z1096 21),Z5461,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R u101 Z1903 101),Z6858,(R u101 Z1903 101),(R u101 Z1903 101)⟩,Z2856⟩,⟨⟨(R u44 (R u10 Z580 10) 44),Z4182,(R u44 (R u10 Z580 10) 44),(R u44 (R u10 Z580 10) 44)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5793,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R Z2220 u108 108),Z7015,(R Z2220 u108 108),(R Z2220 u108 108)⟩,(R Z3074 u52 52)⟩,⟨⟨Z724,(R (R Z4826 u8 8) u72 72),Z724,Z724⟩,⟨Z1501,Z6150,Z1501,Z1501⟩,⟨Z2427,Z7371,Z2427,Z2427⟩,Z3275⟩,⟨⟨(R u65 Z866 65),(R Z4992 u36 36),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1631,Z6594,Z1631,Z1631⟩,⟨Z2606,Z7652,Z2606,Z2606⟩,Z3446⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3521,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u27 Z941 27),Z5051,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u98 Z1749 98),Z6712,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u116 Z2686 116),Z7699,(R u116 Z2686 116),(R u116 Z2686 116)⟩⟩,⟨⟨(R Z296 u72 72),Z3824,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u21 Z1151 21),Z5568,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u101 Z1987 101),Z6917,(R u101 Z1987 101),(R u101 Z1987 101)⟩,Z2905⟩,⟨⟨Z648,(R (R Z4737 u8 8) u72 72),Z648,Z648⟩,⟨(R u91 Z1379 91),Z5966,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u37 Z2291 37),Z7073,(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3174⟩,⟨⟨Z764,(R (R (R Z4864 u8 8) u36 36) u72 72),Z764,Z764⟩,⟨Z1529,Z6326,Z1529,Z1529⟩,⟨(R u44 Z2448 44),(R (R Z7431 u54 54) u118 118),(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3306⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3579,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1014 u52 52),Z5239,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R Z1814 u97 97),(R (R Z6776 u54 54) u118 118),(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨Z2806,Z7775,Z2806,Z2806⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z3880,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨(R Z1196 u85 85),Z5661,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2042,Z6948,Z2042,Z2042⟩,(R u121 Z2945 121)⟩,⟨⟨Z680,(R (R Z4770 u8 8) u72 72),Z680,Z680⟩,⟨(R u27 Z1398 27),Z6026,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2356,(R (R Z7142 u54 54) u118 118),Z2356,Z2356⟩,Z3232⟩,⟨⟨Z784,Z4904,Z784,Z784⟩,⟨Z1550,Z6460,Z1550,Z1550⟩,⟨Z2477,Z7482,Z2477,Z2477⟩,Z3341⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3651,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u116 Z1035 116),Z5402,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u37 Z1883 37),Z6823,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2839,Z7811,Z2839,Z2839⟩⟩,⟨⟨(R u91 Z541 91),(R (R Z4014 u8 8) u72 72),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1234,(R Z5757 u36 36),Z1234,Z1234⟩,⟨(R u44 (R u10 Z2130 10) 44),(R (R Z6989 u54 54) u118 118),(R u44 (R u10 Z2130 10) 44),(R u44 (R u10 Z2130 10) 44)⟩,(R u121 Z2982 121)⟩,⟨⟨Z706,(R (R Z4806 u8 8) u72 72),Z706,Z706⟩,⟨(R u21 Z1455 21),Z6094,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2388,Z7335,Z2388,Z2388⟩,Z3263⟩,⟨⟨Z819,Z4953,Z819,Z819⟩,⟨(R u91 Z1596 91),(R (R Z6522 u54 54) u118 118),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2541,(R (R Z7543 u54 54) u118 118),Z2541,Z2541⟩,Z3386⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3743,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u21 Z1101 21),(R Z5466 u36 36),(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u101 Z1935 101),Z6869,(R u101 Z1935 101),(R u101 Z1935 101)⟩,Z2867⟩,⟨⟨(R Z612 u74 74),Z4246,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5820,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u44 Z2226 44),(R (R Z7028 u54 54) u118 118),(R u44 Z2226 44),(R u44 Z2226 44)⟩,Z3105⟩,⟨⟨Z732,(R (R Z4836 u8 8) u72 72),Z732,Z732⟩,⟨Z1507,Z6166,Z1507,Z1507⟩,⟨Z2432,Z7376,Z2432,Z2432⟩,Z3281⟩,⟨⟨Z904,(R Z5013 u36 36),Z904,Z904⟩,⟨Z1641,(R (R Z6618 u54 54) u118 118),Z1641,Z1641⟩,⟨(R u116 Z2623 116),Z7658,(R u116 Z2623 116),(R u116 Z2623 116)⟩,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3475,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z910,Z5021,Z910,Z910⟩,⟨Z1648,(R (R Z6662 u54 54) u118 118),Z1648,Z1648⟩,⟨Z2646,Z7666,Z2646,Z2646⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3752,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1112,Z5484,Z1112,Z1112⟩,⟨(R u37 Z1960 37),Z6877,(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R (R Z2882 u52 52) u54 54)⟩,⟨⟨(R (R Z617 u74 74) u108 108),Z4538,(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨Z1344,Z5848,Z1344,Z1344⟩,⟨(R u44 Z2235 44),Z7036,(R u44 Z2235 44),(R u44 Z2235 44)⟩,(R u121 Z3136 121)⟩,⟨⟨Z747,(R (R Z4850 u8 8) u72 72),Z747,Z747⟩,⟨Z1513,Z6260,Z1513,Z1513⟩,⟨Z2437,Z7390,Z2437,Z2437⟩,Z3292⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3545,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u91 Z971 91),(R Z5092 u36 36),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u98 (R Z1759 u97 97) 98),Z6723,(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,⟨(R u116 Z2695 116),Z7718,(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3832,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u21 Z1164 21),Z5591,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u101 Z1998 101),Z6926,(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u121 Z2931 121)⟩,⟨⟨Z669,(R (R Z4742 u8 8) u72 72),Z669,Z669⟩,⟨(R u91 Z1384 91),Z5986,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u101 Z2313 101),Z7089,(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3194⟩,⟨⟨Z771,(R (R Z4879 u8 8) u72 72),Z771,Z771⟩,⟨Z1535,(R (R Z6339 u54 54) u118 118),Z1535,Z1535⟩,⟨(R u44 Z2453 44),(R (R Z7458 u54 54) u118 118),(R u44 Z2453 44),(R u44 Z2453 44)⟩,Z3313⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3602,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R u116 Z1022 116),Z5287,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u98 Z1848 98),Z6784,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2813,(R (R Z7788 u54 54) u118 118),Z2813,Z2813⟩⟩,⟨⟨(R u10 Z462 10),(R (R Z3895 u8 8) u72 72),(R u10 Z462 10),(R u10 Z462 10)⟩,⟨Z1202,(R Z5714 u36 36),Z1202,Z1202⟩,⟨(R Z2060 u72 72),(R (R Z6956 u54 54) u118 118),(R Z2060 u72 72),(R Z2060 u72 72)⟩,(R u57 Z2953 57)⟩,⟨⟨Z685,(R (R Z4783 u8 8) u72 72),Z685,Z685⟩,⟨(R u91 Z1421 91),Z6066,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2370,(R (R Z7164 u54 54) u118 118),Z2370,Z2370⟩,Z3240⟩,⟨⟨Z796,(R Z4911 u36 36),Z796,Z796⟩,⟨(R u27 Z1560 27),(R (R Z6483 u54 54) u118 118),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2485,Z7507,Z2485,Z2485⟩,Z3357⟩⟩,⟨⟨⟨Z139,Z3668,Z139,Z139⟩,⟨(R u21 Z1057 21),Z5432,(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R u101 Z1892 101),(R (R Z6836 u54 54) u118 118),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2847,Z7836,Z2847,Z2847⟩⟩,⟨⟨(R u91 Z554 91),(R (R Z4042 u8 8) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R Z1250 u72 72),(R Z5770 u36 36),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u44 Z2172 44),(R (R Z7006 u54 54) u118 118),(R u44 Z2172 44),(R u44 Z2172 44)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z717,(R (R Z4815 u8 8) u72 72),Z717,Z717⟩,⟨Z1483,Z6108,Z1483,Z1483⟩,⟨Z2404,Z7342,Z2404,Z2404⟩,Z3268⟩,⟨⟨(R Z827 u72 72),Z4964,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1620,Z6572,Z1620,Z1620⟩,⟨(R u116 (R u98 Z2570 98) 116),(R (R Z7558 u54 54) u118 118),(R u116 (R u98 Z2570 98) 116),(R u116 (R u98 Z2570 98) 116)⟩,Z3415⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3493,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z930,Z5029,Z930,Z930⟩,⟨Z1652,(R (R Z6680 u54 54) u118 118),Z1652,Z1652⟩,⟨(R u116 Z2677 116),Z7677,(R u116 Z2677 116),(R u116 Z2677 116)⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3757,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z1138,Z5506,Z1138,Z1138⟩,⟨(R u37 Z1970 37),Z6887,(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u116 Z2892 116)⟩,⟨⟨Z634,Z4710,Z634,Z634⟩,⟨(R Z1356 u74 74),Z5852,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u44 (R Z2245 u36 36) 44),Z7059,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,(R u121 Z3143 121)⟩,⟨⟨Z754,(R (R Z4857 u8 8) u72 72),Z754,Z754⟩,⟨Z1517,(R (R Z6282 u54 54) u118 118),Z1517,Z1517⟩,⟨(R u44 Z2441 44),Z7402,(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3296⟩⟩,⟨⟨⟨Z35,Z3563,Z35,Z35⟩,⟨(R u91 Z980 91),Z5141,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u98 (R Z1763 u97 97) 98),Z6734,(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,⟨(R u116 Z2699 116),(R (R Z7724 u54 54) u118 118),(R u116 Z2699 116),(R u116 Z2699 116)⟩⟩,⟨⟨Z343,Z3861,Z343,Z343⟩,⟨Z1181,(R Z5609 u36 36),Z1181,Z1181⟩,⟨Z2011,Z6934,Z2011,Z2011⟩,(R u121 Z2936 121)⟩,⟨⟨Z673,(R (R Z4747 u8 8) u72 72),Z673,Z673⟩,⟨(R u91 Z1389 91),Z6010,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u101 Z2322 101),Z7110,(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R Z3205 u118 118)⟩,⟨⟨Z775,(R (R Z4887 u8 8) u72 72),Z775,Z775⟩,⟨Z1541,Z6366,Z1541,Z1541⟩,⟨Z2464,(R (R Z7465 u54 54) u118 118),Z2464,Z2464⟩,Z3317⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3616,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u116 Z1028 116),(R Z5374 u36 36),(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u116 (R u98 Z1856 98) 116),Z6791,(R u116 (R u98 Z1856 98) 116),(R u116 (R u98 Z1856 98) 116)⟩,⟨Z2830,(R (R Z7795 u54 54) u118 118),Z2830,Z2830⟩⟩,⟨⟨(R u10 Z482 10),(R (R Z3990 u8 8) u72 72),(R u10 Z482 10),(R u10 Z482 10)⟩,⟨Z1210,Z5736,Z1210,Z1210⟩,⟨(R u121 Z2093 121),Z6974,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z2975 121)⟩,⟨⟨(R u10 Z689 10),(R (R (R Z4789 u8 8) u36 36) u72 72),(R u10 Z689 10),(R u10 Z689 10)⟩,⟨(R u91 Z1425 91),Z6082,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2376,Z7301,Z2376,Z2376⟩,Z3251⟩,⟨⟨(R Z802 u8 8),Z4924,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u91 Z1580 91),Z6489,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u57 Z2499 57),Z7520,(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3375⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3691,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z5441,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u101 Z1897 101),(R (R Z6853 u54 54) u118 118),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2853,(R (R Z7846 u54 54) u118 118),Z2853,Z2853⟩⟩,⟨⟨Z565,Z4114,Z565,Z565⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5783 u36 36),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2214,Z7011,Z2214,Z2214⟩,Z3052⟩,⟨⟨Z721,(R (R Z4823 u8 8) u72 72),Z721,Z721⟩,⟨(R Z1498 u85 85),Z6122,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2415,Z7362,Z2415,Z2415⟩,Z3272⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R Z4981 u36 36),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1628,(R (R Z6590 u54 54) u118 118),Z1628,Z1628⟩,⟨(R u116 (R u98 Z2583 98) 116),Z7634,(R u116 (R u98 Z2583 98) 116),(R u116 (R u98 Z2583 98) 116)⟩,Z3441⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3512,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z934,Z5039,Z934,Z934⟩,⟨Z1657,(R (R Z6704 u54 54) u118 118),Z1657,Z1657⟩,⟨(R u116 Z2683 116),(R (R Z7685 u54 54) u118 118),(R u116 Z2683 116),(R u116 Z2683 116)⟩⟩,⟨⟨Z293,Z3792,Z293,Z293⟩,⟨(R (R Z1146 u85 85) u118 118),(R Z5544 u36 36),(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨(R u37 Z1974 37),Z6896,(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u116 Z2902 116)⟩,⟨⟨(R Z643 u5 5),(R (R Z4734 u8 8) u72 72),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u27 Z1364 27),Z5872,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u37 Z2278 37),Z7068,(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3155⟩,⟨⟨Z759,(R (R (R Z4861 u8 8) u36 36) u72 72),Z759,Z759⟩,⟨Z1521,Z6292,Z1521,Z1521⟩,⟨Z2445,Z7426,Z2445,Z2445⟩,Z3301⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3572,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨Z1003,Z5214,Z1003,Z1003⟩,⟨(R Z1788 u36 36),Z6765,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u101 Z2738 101),Z7771,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R Z350 u72 72),Z3874,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨Z1193,Z5630,Z1193,Z1193⟩,⟨(R (R Z2035 u8 8) u38 38),(R (R Z6943 u54 54) u118 118),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,(R u121 Z2942 121)⟩,⟨⟨(R u10 Z677 10),(R (R Z4755 u8 8) u72 72),(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R u91 Z1393 91),(R (R Z6019 u54 54) u118 118),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2353 u38 38),Z7119,(R Z2353 u38 38),(R Z2353 u38 38)⟩,(R Z3210 u118 118)⟩,⟨⟨Z780,(R (R Z4900 u8 8) u72 72),Z780,Z780⟩,⟨Z1547,(R (R Z6391 u54 54) u118 118),Z1547,Z1547⟩,⟨Z2471,(R (R Z7476 u54 54) u118 118),Z2471,Z2471⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3644,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1032,Z5390,Z1032,Z1032⟩,⟨(R u37 Z1879 37),(R (R Z6803 u54 54) u118 118),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2834,Z7807,Z2834,Z2834⟩⟩,⟨⟨(R u27 Z518 27),(R (R Z4003 u8 8) u72 72),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R Z1224 u8 8),Z5749,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u121 Z2106 121),Z6980,(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 Z2979 121)⟩,⟨⟨Z700,(R (R Z4800 u8 8) u72 72),Z700,Z700⟩,⟨(R u91 Z1430 91),(R (R Z6091 u54 54) u118 118),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2380,(R (R Z7317 u54 54) u118 118),Z2380,Z2380⟩,Z3259⟩,⟨⟨Z810,Z4937,Z810,Z810⟩,⟨(R u91 Z1590 91),Z6514,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u121 Z2529 121),Z7538,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3382⟩⟩,⟨⟨⟨Z175,Z3727,Z175,Z175⟩,⟨(R u21 Z1097 21),Z5462,(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R u101 (R Z1904 u97 97) 101),(R (R Z6860 u54 54) u118 118),(R u101 (R Z1904 u97 97) 101),(R u101 (R Z1904 u97 97) 101)⟩,Z2857⟩,⟨⟨(R u44 Z583 44),Z4210,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5795,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2221 u108 108),(R (R Z7024 u54 54) u118 118),(R Z2221 u108 108),(R Z2221 u108 108)⟩,(R u116 Z3089 116)⟩,⟨⟨Z726,(R (R Z4827 u8 8) u72 72),Z726,Z726⟩,⟨Z1502,(R (R Z6158 u54 54) u118 118),Z1502,Z1502⟩,⟨Z2429,Z7372,Z2429,Z2429⟩,Z3277⟩,⟨⟨(R Z878 u85 85),Z4994,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1632,Z6600,Z1632,Z1632⟩,⟨(R Z2615 u52 52),Z7654,(R Z2615 u52 52),(R Z2615 u52 52)⟩,Z3447⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3522,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u27 Z954 27),Z5062,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u98 Z1752 98),Z6713,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R u116 Z2688 116),Z7700,(R u116 Z2688 116),(R u116 Z2688 116)⟩⟩,⟨⟨(R Z297 u72 72),Z3825,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u21 Z1152 21),Z5569,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u101 Z1988 101),Z6918,(R u101 Z1988 101),(R u101 Z1988 101)⟩,(R Z2909 u118 118)⟩,⟨⟨Z650,(R (R Z4738 u8 8) u72 72),Z650,Z650⟩,⟨(R u91 Z1380 91),Z5970,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u101 Z2304 101),Z7077,(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R Z3180 u54 54)⟩,⟨⟨Z765,(R (R (R Z4865 u8 8) u36 36) u72 72),Z765,Z765⟩,⟨Z1530,Z6328,Z1530,Z1530⟩,⟨Z2449,Z7433,Z2449,Z2449⟩,Z3307⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3589,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1015 u52 52),Z5261,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R Z1815 u97 97),Z6777,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2807,Z7782,Z2807,Z2807⟩⟩,⟨⟨(R u65 Z443 65),Z3881,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1197 u85 85),(R Z5670 u36 36),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2045,Z6950,Z2045,Z2045⟩,Z2946⟩,⟨⟨Z681,(R (R Z4772 u8 8) u72 72),Z681,Z681⟩,⟨(R u27 Z1399 27),Z6030,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2362,Z7146,Z2362,Z2362⟩,Z3233⟩,⟨⟨Z787,Z4906,Z787,Z787⟩,⟨Z1552,Z6464,Z1552,Z1552⟩,⟨Z2481,(R (R Z7486 u54 54) u118 118),Z2481,Z2481⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3661,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1036,Z5414,Z1036,Z1036⟩,⟨(R u37 Z1885 37),Z6824,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2840,(R (R Z7815 u54 54) u118 118),Z2840,Z2840⟩⟩,⟨⟨(R u91 Z544 91),(R (R Z4018 u8 8) u72 72),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1236,(R Z5761 u36 36),Z1236,Z1236⟩,⟨(R u98 Z2148 98),Z6990,(R u98 Z2148 98),(R u98 Z2148 98)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z707,(R (R Z4810 u8 8) u72 72),Z707,Z707⟩,⟨(R u21 Z1467 21),Z6095,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2389,Z7337,Z2389,Z2389⟩,Z3264⟩,⟨⟨Z822,(R Z4956 u36 36),Z822,Z822⟩,⟨(R u91 Z1597 91),(R (R Z6523 u54 54) u118 118),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R (R (R Z2562 u34 34) u52 52) u54 54),Z7544,(R (R (R Z2562 u34 34) u52 52) u54 54),(R (R (R Z2562 u34 34) u52 52) u54 54)⟩,Z3388⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3745,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u21 Z1103 21),(R Z5470 u36 36),(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u101 (R u98 Z1936 98) 101),(R (R Z6871 u54 54) u118 118),(R u101 (R u98 Z1936 98) 101),(R u101 (R u98 Z1936 98) 101)⟩,Z2868⟩,⟨⟨(R (R Z613 u74 74) u108 108),Z4250,(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨Z1307,Z5821,Z1307,Z1307⟩,⟨(R u44 Z2227 44),Z7029,(R u44 Z2227 44),(R u44 Z2227 44)⟩,(R u57 Z3106 57)⟩,⟨⟨Z733,(R (R Z4838 u8 8) u72 72),Z733,Z733⟩,⟨Z1509,Z6234,Z1509,Z1509⟩,⟨Z2433,(R (R Z7385 u54 54) u118 118),Z2433,Z2433⟩,Z3282⟩,⟨⟨Z905,(R Z5014 u36 36),Z905,Z905⟩,⟨Z1642,(R (R Z6619 u54 54) u118 118),Z1642,Z1642⟩,⟨(R u116 Z2626 116),Z7661,(R u116 Z2626 116),(R u116 Z2626 116)⟩,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3488,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z913,Z5022,Z913,Z913⟩,⟨Z1649,(R (R Z6664 u54 54) u118 118),Z1649,Z1649⟩,⟨(R u116 Z2674 116),Z7673,(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3754,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1132,Z5487,Z1132,Z1132⟩,⟨(R u37 Z1961 37),(R (R Z6881 u54 54) u118 118),(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R Z2884 u52 52)⟩,⟨⟨Z618,Z4542,Z618,Z618⟩,⟨Z1348,Z5849,Z1348,Z1348⟩,⟨(R u44 Z2236 44),Z7054,(R u44 Z2236 44),(R u44 Z2236 44)⟩,(R u121 Z3137 121)⟩,⟨⟨Z751,(R (R Z4852 u8 8) u72 72),Z751,Z751⟩,⟨Z1514,Z6270,Z1514,Z1514⟩,⟨Z2438,Z7391,Z2438,Z2438⟩,Z3293⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3546,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u91 Z973 91),Z5100,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u98 (R Z1760 u97 97) 98),(R (R Z6728 u54 54) u118 118),(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,⟨(R u116 Z2696 116),(R (R Z7720 u54 54) u118 118),(R u116 Z2696 116),(R u116 Z2696 116)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3841,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨Z1167,Z5596,Z1167,Z1167⟩,⟨(R u101 Z1999 101),(R (R Z6929 u54 54) u118 118),(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u121 Z2932 121)⟩,⟨⟨Z670,(R (R Z4743 u8 8) u72 72),Z670,Z670⟩,⟨(R u91 Z1385 91),Z5994,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u101 Z2316 101),Z7090,(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3196⟩,⟨⟨Z772,(R (R Z4882 u8 8) u72 72),Z772,Z772⟩,⟨Z1536,(R (R Z6340 u54 54) u118 118),Z1536,Z1536⟩,⟨(R u44 Z2454 44),Z7459,(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3314⟩⟩,⟨⟨⟨Z88,Z3613,Z88,Z88⟩,⟨(R u116 Z1025 116),Z5288,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u116 Z1850 116),Z6785,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2815,Z7789,Z2815,Z2815⟩⟩,⟨⟨(R u10 Z475 10),(R (R Z3974 u8 8) u72 72),(R u10 Z475 10),(R u10 Z475 10)⟩,⟨Z1205,(R Z5715 u36 36),Z1205,Z1205⟩,⟨(R Z2061 u72 72),Z6957,(R Z2061 u72 72),(R Z2061 u72 72)⟩,(R u57 Z2955 57)⟩,⟨⟨Z686,(R (R Z4785 u8 8) u72 72),Z686,Z686⟩,⟨(R u91 Z1422 91),Z6070,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2371,Z7165,Z2371,Z2371⟩,Z3245⟩,⟨⟨(R Z798 u8 8),Z4914,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u27 Z1566 27),(R (R Z6484 u54 54) u118 118),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2486 u108 108),(R (R Z7509 u54 54) u118 118),(R Z2486 u108 108),(R Z2486 u108 108)⟩,Z3359⟩⟩,⟨⟨⟨Z141,Z3670,Z141,Z141⟩,⟨(R u21 (R Z1063 u5 5) 21),(R Z5433 u36 36),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u101 Z1893 101),Z6837,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2850,(R (R Z7840 u54 54) u118 118),Z2850,Z2850⟩⟩,⟨⟨(R u91 Z555 91),(R (R Z4046 u8 8) u72 72),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R Z1251 u72 72),(R Z5771 u36 36),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u44 Z2175 44),Z7007,(R u44 Z2175 44),(R u44 Z2175 44)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R Z718 u74 74),(R (R (R Z4816 u8 8) u36 36) u72 72),(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R Z1494 u85 85),Z6110,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2406,Z7344,Z2406,Z2406⟩,Z3269⟩,⟨⟨(R Z828 u72 72),Z4965,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1621,Z6578,Z1621,Z1621⟩,⟨(R u116 Z2571 116),(R (R Z7564 u54 54) u118 118),(R u116 Z2571 116),(R u116 Z2571 116)⟩,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3495,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z931,Z5033,Z931,Z931⟩,⟨Z1653,Z6682,Z1653,Z1653⟩,⟨(R u116 Z2679 116),(R (R Z7679 u54 54) u118 118),(R u116 Z2679 116),(R u116 Z2679 116)⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z3776,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R (R Z1143 u85 85) u118 118),Z5507,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨(R u37 Z1971 37),Z6889,(R u37 Z1971 37),(R u37 Z1971 37)⟩,Z2893⟩,⟨⟨(R Z639 u5 5),Z4714,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R Z1357 u74 74),Z5869,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u44 (R Z2248 u36 36) 44),(R (R Z7065 u54 54) u118 118),(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,(R u121 Z3144 121)⟩,⟨⟨Z755,(R (R Z4858 u8 8) u72 72),Z755,Z755⟩,⟨Z1518,(R (R Z6284 u54 54) u118 118),Z1518,Z1518⟩,⟨(R u44 Z2442 44),Z7403,(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3298⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3564,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z985,(R Z5149 u36 36),Z985,Z985⟩,⟨Z1765,Z6737,Z1765,Z1765⟩,⟨Z2700,(R (R Z7730 u54 54) u118 118),Z2700,Z2700⟩⟩,⟨⟨(R Z347 u72 72),Z3866,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1182,(R Z5610 u36 36),Z1182,Z1182⟩,⟨(R (R Z2032 u36 36) u38 38),Z6935,(R (R Z2032 u36 36) u38 38),(R (R Z2032 u36 36) u38 38)⟩,(R u121 Z2937 121)⟩,⟨⟨Z674,(R (R Z4749 u8 8) u72 72),Z674,Z674⟩,⟨(R u91 Z1390 91),Z6012,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2325,Z7113,Z2325,Z2325⟩,(R Z3206 u118 118)⟩,⟨⟨Z776,(R (R Z4888 u8 8) u72 72),Z776,Z776⟩,⟨Z1542,Z6382,Z1542,Z1542⟩,⟨Z2465,Z7466,Z2465,Z2465⟩,Z3319⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3619,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1029,(R Z5379 u36 36),Z1029,Z1029⟩,⟨(R u98 Z1857 98),Z6798,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨Z2831,Z7803,Z2831,Z2831⟩⟩,⟨⟨(R u10 Z483 10),(R (R Z3994 u8 8) u72 72),(R u10 Z483 10),(R u10 Z483 10)⟩,⟨Z1214,Z5737,Z1214,Z1214⟩,⟨(R u121 Z2096 121),Z6976,(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u121 Z2976 121)⟩,⟨⟨(R u10 Z690 10),(R (R Z4792 u8 8) u72 72),(R u10 Z690 10),(R u10 Z690 10)⟩,⟨(R u91 Z1426 91),Z6084,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2377,(R (R Z7304 u54 54) u118 118),Z2377,Z2377⟩,Z3252⟩,⟨⟨(R Z803 u8 8),Z4926,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u91 Z1584 91),Z6491,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u121 Z2516 121),Z7531,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3376⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3692,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z5443,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u101 Z1901 101),Z6854,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2854,(R (R Z7847 u54 54) u118 118),Z2854,Z2854⟩⟩,⟨⟨(R u10 Z576 10),Z4134,(R u10 Z576 10),(R u10 Z576 10)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5785 u36 36),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2217 u108 108),(R (R Z7013 u54 54) u118 118),(R Z2217 u108 108),(R Z2217 u108 108)⟩,(R u44 Z3064 44)⟩,⟨⟨(R Z722 u74 74),(R (R Z4824 u8 8) u72 72),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R Z1499 u85 85),Z6134,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2418,(R (R Z7367 u54 54) u118 118),Z2418,Z2418⟩,Z3273⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4983,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1629,(R (R Z6591 u54 54) u118 118),Z1629,Z1629⟩,⟨(R u98 Z2587 98),(R (R Z7640 u54 54) u118 118),(R u98 Z2587 98),(R u98 Z2587 98)⟩,Z3443⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3517,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z935,Z5040,Z935,Z935⟩,⟨Z1658,(R (R Z6706 u54 54) u118 118),Z1658,Z1658⟩,⟨(R u116 Z2684 116),(R (R Z7686 u54 54) u118 118),(R u116 Z2684 116),(R u116 Z2684 116)⟩⟩,⟨⟨(R Z294 u72 72),Z3822,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R Z1147 u118 118),(R Z5547 u36 36),(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R u101 Z1985 101),(R (R Z6898 u54 54) u118 118),(R u101 Z1985 101),(R u101 Z1985 101)⟩,(R u116 Z2903 116)⟩,⟨⟨Z645,(R (R Z4735 u8 8) u72 72),Z645,Z645⟩,⟨(R u27 Z1377 27),Z5954,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u37 Z2284 37),Z7070,(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3158⟩,⟨⟨Z760,(R (R (R Z4862 u8 8) u36 36) u72 72),Z760,Z760⟩,⟨Z1527,Z6294,Z1527,Z1527⟩,⟨(R u44 Z2446 44),Z7428,(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3302⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3574,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1011 u52 52),Z5215,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R Z1812 u97 97),Z6771,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u101 Z2740 101),(R (R Z7773 u54 54) u118 118),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z352,Z3875,Z352,Z352⟩,⟨Z1194,Z5636,Z1194,Z1194⟩,⟨(R (R Z2036 u8 8) u36 36),Z6944,(R (R Z2036 u8 8) u36 36),(R (R Z2036 u8 8) u36 36)⟩,(R u121 Z2943 121)⟩,⟨⟨(R u10 Z678 10),(R (R Z4757 u8 8) u72 72),(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u27 Z1395 27),(R (R Z6020 u54 54) u118 118),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2354 u38 38),(R (R Z7125 u54 54) u118 118),(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3211⟩,⟨⟨Z781,(R (R Z4902 u8 8) u72 72),Z781,Z781⟩,⟨Z1548,(R (R Z6392 u54 54) u118 118),Z1548,Z1548⟩,⟨Z2475,Z7478,Z2475,Z2475⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3645,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u116 Z1033 116),Z5400,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R u37 Z1880 37),Z6804,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2836,(R (R Z7809 u54 54) u118 118),Z2836,Z2836⟩⟩,⟨⟨(R u27 Z522 27),(R (R Z4006 u8 8) u72 72),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R Z1225 u8 8),Z5750,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R Z2112 u97 97),Z6981,(R Z2112 u97 97),(R Z2112 u97 97)⟩,(R u121 Z2980 121)⟩,⟨⟨Z701,(R (R (R Z4803 u8 8) u36 36) u72 72),Z701,Z701⟩,⟨Z1446,(R (R Z6092 u54 54) u118 118),Z1446,Z1446⟩,⟨Z2381,Z7332,Z2381,Z2381⟩,Z3260⟩,⟨⟨Z815,(R Z4942 u36 36),Z815,Z815⟩,⟨(R u91 Z1591 91),Z6516,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u121 Z2532 121),Z7540,(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3384⟩⟩,⟨⟨⟨Z181,Z3729,Z181,Z181⟩,⟨(R u21 Z1098 21),Z5463,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u101 (R u98 Z1932 98) 101),Z6861,(R u101 (R u98 Z1932 98) 101),(R u101 (R u98 Z1932 98) 101)⟩,Z2858⟩,⟨⟨Z596,Z4226,Z596,Z596⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5799,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2222,Z7025,Z2222,Z2222⟩,(R u116 Z3096 116)⟩,⟨⟨Z728,(R (R (R Z4828 u8 8) u36 36) u72 72),Z728,Z728⟩,⟨Z1504,(R (R Z6160 u54 54) u118 118),Z1504,Z1504⟩,⟨Z2430,(R (R Z7374 u54 54) u118 118),Z2430,Z2430⟩,Z3278⟩,⟨⟨Z883,Z5004,Z883,Z883⟩,⟨Z1634,Z6610,Z1634,Z1634⟩,⟨(R Z2616 u52 52),Z7655,(R Z2616 u52 52),(R Z2616 u52 52)⟩,Z3449⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3524,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u91 Z964 91),Z5066,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u98 Z1755 98),Z6717,(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨(R u116 Z2690 116),(R (R Z7702 u54 54) u118 118),(R u116 Z2690 116),(R u116 Z2690 116)⟩⟩,⟨⟨Z298,Z3826,Z298,Z298⟩,⟨Z1158,Z5570,Z1158,Z1158⟩,⟨(R u101 Z1995 101),Z6920,(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u57 Z2916 57)⟩,⟨⟨Z665,(R (R Z4739 u8 8) u72 72),Z665,Z665⟩,⟨(R u91 Z1381 91),Z5974,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u101 Z2307 101),(R (R Z7079 u54 54) u118 118),(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3181⟩,⟨⟨Z766,(R (R (R Z4866 u8 8) u36 36) u72 72),Z766,Z766⟩,⟨Z1531,Z6330,Z1531,Z1531⟩,⟨Z2450,Z7435,Z2450,Z2450⟩,Z3309⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3591,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z1016,(R Z5269 u36 36),Z1016,Z1016⟩,⟨(R Z1817 u97 97),Z6779,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨Z2808,(R (R Z7784 u54 54) u118 118),Z2808,Z2808⟩⟩,⟨⟨(R u65 Z450 65),Z3882,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1198 u85 85),Z5691,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2054,Z6951,Z2054,Z2054⟩,(R u57 Z2947 57)⟩,⟨⟨(R u10 Z682 10),(R (R Z4773 u8 8) u72 72),(R u10 Z682 10),(R u10 Z682 10)⟩,⟨(R u27 Z1400 27),Z6038,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2366,Z7147,Z2366,Z2366⟩,Z3234⟩,⟨⟨Z789,Z4907,Z789,Z789⟩,⟨(R u27 Z1554 27),Z6476,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2482 u108 108),(R (R Z7487 u54 54) u118 118),(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3663,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u21 Z1043 21),Z5415,(R u21 Z1043 21),(R u21 Z1043 21)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R Z6826 u54 54) u118 118),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2841,(R (R Z7816 u54 54) u118 118),Z2841,Z2841⟩⟩,⟨⟨(R u91 Z546 91),(R (R Z4022 u8 8) u72 72),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1240,(R Z5765 u36 36),Z1240,Z1240⟩,⟨(R u98 Z2160 98),Z7001,(R u98 Z2160 98),(R u98 Z2160 98)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z711,(R (R Z4812 u8 8) u72 72),Z711,Z711⟩,⟨Z1470,Z6097,Z1470,Z1470⟩,⟨Z2392,Z7338,Z2392,Z2392⟩,Z3265⟩,⟨⟨(R Z824 u72 72),Z4957,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u91 Z1598 91),(R (R Z6524 u54 54) u118 118),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R (R (R Z2564 u34 34) u52 52) u54 54),Z7552,(R (R (R Z2564 u34 34) u52 52) u54 54),(R (R (R Z2564 u34 34) u52 52) u54 54)⟩,Z3390⟩⟩,⟨⟨⟨Z191,Z3746,Z191,Z191⟩,⟨Z1106,Z5474,Z1106,Z1106⟩,⟨(R u101 (R u98 Z1938 98) 101),Z6872,(R u101 (R u98 Z1938 98) 101),(R u101 (R u98 Z1938 98) 101)⟩,Z2869⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z4314,(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨(R u10 Z1321 10),Z5822,(R u10 Z1321 10),(R u10 Z1321 10)⟩,⟨(R u44 Z2229 44),Z7030,(R u44 Z2229 44),(R u44 Z2229 44)⟩,(R u57 Z3112 57)⟩,⟨⟨Z735,(R (R Z4842 u8 8) u72 72),Z735,Z735⟩,⟨Z1510,Z6238,Z1510,Z1510⟩,⟨Z2434,Z7386,Z2434,Z2434⟩,Z3283⟩,⟨⟨Z906,(R Z5017 u36 36),Z906,Z906⟩,⟨Z1643,(R (R Z6620 u54 54) u118 118),Z1643,Z1643⟩,⟨(R u116 Z2627 116),Z7662,(R u116 Z2627 116),(R u116 Z2627 116)⟩,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3489,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z921,Z5025,Z921,Z921⟩,⟨Z1650,Z6666,Z1650,Z1650⟩,⟨(R u116 Z2675 116),(R (R Z7675 u54 54) u118 118),(R u116 Z2675 116),(R u116 Z2675 116)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3755,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1133,Z5491,Z1133,Z1133⟩,⟨(R u37 Z1962 37),(R (R Z6882 u54 54) u118 118),(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u116 Z2890 116)⟩,⟨⟨Z621,Z4546,Z621,Z621⟩,⟨(R Z1354 u74 74),Z5850,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R u44 Z2239 44),Z7056,(R u44 Z2239 44),(R u44 Z2239 44)⟩,(R u121 Z3138 121)⟩,⟨⟨Z752,(R (R Z4855 u8 8) u72 72),Z752,Z752⟩,⟨Z1515,Z6274,Z1515,Z1515⟩,⟨Z2439,(R (R Z7395 u54 54) u118 118),Z2439,Z2439⟩,Z3294⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3548,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z977 91),Z5111,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u98 (R Z1761 u97 97) 98),Z6729,(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨(R u116 Z2697 116),Z7721,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3854,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨Z1173,Z5601,Z1173,Z1173⟩,⟨(R u101 Z2000 101),Z6930,(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u121 Z2933 121)⟩,⟨⟨Z671,(R (R Z4744 u8 8) u72 72),Z671,Z671⟩,⟨(R u91 Z1387 91),Z6006,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u101 Z2317 101),(R (R Z7092 u54 54) u118 118),(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3200⟩,⟨⟨Z773,(R (R Z4885 u8 8) u72 72),Z773,Z773⟩,⟨Z1538,Z6342,Z1538,Z1538⟩,⟨Z2455,Z7462,Z2455,Z2455⟩,Z3315⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3614,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1026,Z5291,Z1026,Z1026⟩,⟨Z1851,Z6788,Z1851,Z1851⟩,⟨Z2817,Z7790,Z2817,Z2817⟩⟩,⟨⟨(R u10 Z480 10),(R (R Z3978 u8 8) u72 72),(R u10 Z480 10),(R u10 Z480 10)⟩,⟨Z1206,Z5734,Z1206,Z1206⟩,⟨(R Z2062 u72 72),Z6958,(R Z2062 u72 72),(R Z2062 u72 72)⟩,(R u121 Z2973 121)⟩,⟨⟨Z687,(R (R Z4786 u8 8) u72 72),Z687,Z687⟩,⟨(R u91 Z1423 91),Z6072,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2374,(R (R Z7170 u54 54) u118 118),Z2374,Z2374⟩,Z3246⟩,⟨⟨(R Z799 u8 8),Z4920,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u27 Z1570 27),Z6486,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R Z2487 u108 108),Z7516,(R Z2487 u108 108),(R Z2487 u108 108)⟩,Z3372⟩⟩,⟨⟨⟨Z149,Z3689,Z149,Z149⟩,⟨(R u21 (R Z1065 u5 5) 21),Z5435,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u101 Z1895 101),Z6848,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2851,(R (R Z7841 u54 54) u118 118),Z2851,Z2851⟩⟩,⟨⟨(R u91 Z557 91),Z4067,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1252 u72 72),(R Z5772 u36 36),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u44 Z2179 44),Z7008,(R u44 Z2179 44),(R u44 Z2179 44)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R Z719 u74 74),(R (R Z4819 u8 8) u72 72),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R Z1495 u85 85),Z6114,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2412,(R (R Z7350 u54 54) u118 118),Z2412,Z2412⟩,Z3270⟩,⟨⟨(R Z829 u72 72),Z4968,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1622,Z6582,Z1622,Z1622⟩,⟨(R u98 Z2577 98),(R (R Z7565 u54 54) u118 118),(R u98 Z2577 98),(R u98 Z2577 98)⟩,Z3418⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3508,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z932,Z5034,Z932,Z932⟩,⟨Z1655,Z6684,Z1655,Z1655⟩,⟨(R u116 Z2680 116),Z7680,(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3778,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R (R Z1144 u85 85) u118 118),Z5508,(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨(R u37 Z1972 37),Z6892,(R u37 Z1972 37),(R u37 Z1972 37)⟩,Z2894⟩,⟨⟨(R Z640 u5 5),Z4722,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R Z1358 u74 74),Z5870,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u44 (R Z2249 u36 36) 44),Z7066,(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,(R u121 Z3149 121)⟩,⟨⟨Z757,(R (R (R Z4859 u8 8) u36 36) u72 72),Z757,Z757⟩,⟨Z1519,Z6286,Z1519,Z1519⟩,⟨Z2443,(R (R Z7408 u54 54) u118 118),Z2443,Z2443⟩,Z3299⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3568,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨Z989,(R Z5150 u36 36),Z989,Z989⟩,⟨(R Z1786 u36 36),Z6742,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u37 (R u21 Z2716 21) 37),(R (R Z7731 u54 54) u118 118),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨(R Z348 u72 72),Z3868,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1183,(R Z5615 u36 36),Z1183,Z1183⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z6938,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,(R u121 Z2940 121)⟩,⟨⟨Z675,(R (R Z4750 u8 8) u72 72),Z675,Z675⟩,⟨(R u91 Z1391 91),(R (R Z6017 u54 54) u118 118),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2329,(R (R Z7115 u54 54) u118 118),Z2329,Z2329⟩,(R Z3208 u118 118)⟩,⟨⟨Z777,(R (R Z4898 u8 8) u72 72),Z777,Z777⟩,⟨Z1543,(R (R Z6389 u54 54) u118 118),Z1543,Z1543⟩,⟨Z2469,Z7467,Z2469,Z2469⟩,Z3321⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3620,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u116 Z1030 116),(R Z5380 u36 36),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u116 (R u98 Z1860 98) 116),Z6800,(R u116 (R u98 Z1860 98) 116),(R u116 (R u98 Z1860 98) 116)⟩,⟨Z2832,(R (R Z7805 u54 54) u118 118),Z2832,Z2832⟩⟩,⟨⟨(R u10 Z484 10),(R (R Z3998 u8 8) u72 72),(R u10 Z484 10),(R u10 Z484 10)⟩,⟨Z1216,Z5747,Z1216,Z1216⟩,⟨(R u121 Z2100 121),Z6977,(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u121 Z2977 121)⟩,⟨⟨Z691,(R (R Z4795 u8 8) u72 72),Z691,Z691⟩,⟨(R u91 Z1427 91),(R (R Z6089 u54 54) u118 118),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2378,Z7311,Z2378,Z2378⟩,Z3257⟩,⟨⟨Z804,(R Z4927 u36 36),Z804,Z804⟩,⟨(R u91 Z1585 91),Z6492,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u121 Z2519 121),Z7533,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3378⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3694,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1095,Z5452,Z1095,Z1095⟩,⟨(R u101 Z1902 101),Z6857,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2855,(R (R Z7852 u54 54) u118 118),Z2855,Z2855⟩⟩,⟨⟨(R u44 (R u10 Z578 10) 44),Z4146,(R u44 (R u10 Z578 10) 44),(R u44 (R u10 Z578 10) 44)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5789,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R Z2219 u108 108),Z7014,(R Z2219 u108 108),(R Z2219 u108 108)⟩,(R u44 Z3071 44)⟩,⟨⟨(R Z723 u74 74),(R (R Z4825 u8 8) u72 72),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1500,Z6146,Z1500,Z1500⟩,⟨Z2421,Z7369,Z2421,Z2421⟩,Z3274⟩,⟨⟨(R u65 Z859 65),Z4984,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1630,(R (R Z6592 u54 54) u118 118),Z1630,Z1630⟩,⟨Z2594,Z7642,Z2594,Z2594⟩,Z3445⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3519,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z936,Z5041,Z936,Z936⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z6708 u54 54) u118 118),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u116 Z2685 116),Z7687,(R u116 Z2685 116),(R u116 Z2685 116)⟩⟩,⟨⟨(R Z295 u72 72),Z3823,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1148,Z5559,Z1148,Z1148⟩,⟨(R u101 Z1986 101),Z6900,(R u101 Z1986 101),(R u101 Z1986 101)⟩,(R u116 Z2904 116)⟩,⟨⟨Z647,(R (R Z4736 u8 8) u72 72),Z647,Z647⟩,⟨(R u91 Z1378 91),Z5958,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u37 Z2285 37),Z7071,(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3168⟩,⟨⟨Z761,(R (R (R Z4863 u8 8) u36 36) u72 72),Z761,Z761⟩,⟨Z1528,Z6314,Z1528,Z1528⟩,⟨(R u44 Z2447 44),Z7429,(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3303⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3575,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨(R Z1012 u52 52),Z5221,(R Z1012 u52 52),(R Z1012 u52 52)⟩,⟨(R Z1813 u97 97),Z6773,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R (R Z2748 u85 85) u118 118),Z7774,(R (R Z2748 u85 85) u118 118),(R (R Z2748 u85 85) u118 118)⟩⟩,⟨⟨Z406,Z3879,Z406,Z406⟩,⟨(R Z1195 u85 85),Z5656,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R (R (R Z2037 u8 8) u36 36) u38 38),Z6947,(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R (R Z2037 u8 8) u36 36) u38 38)⟩,(R u121 Z2944 121)⟩,⟨⟨Z679,(R (R Z4760 u8 8) u72 72),Z679,Z679⟩,⟨(R u27 Z1396 27),Z6022,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2355 u38 38),Z7140,(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3219⟩,⟨⟨Z783,(R (R Z4903 u8 8) u72 72),Z783,Z783⟩,⟨Z1549,Z6396,Z1549,Z1549⟩,⟨Z2476,(R (R Z7480 u54 54) u118 118),Z2476,Z2476⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3647,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u116 Z1034 116),Z5401,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R u37 Z1882 37),Z6821,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2837,Z7810,Z2837,Z2837⟩⟩,⟨⟨(R u27 Z531 27),(R (R (R Z4010 u8 8) u36 36) u72 72),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1231,Z5751,Z1231,Z1231⟩,⟨Z2117,Z6986,Z2117,Z2117⟩,(R u121 Z2981 121)⟩,⟨⟨Z705,(R (R Z4805 u8 8) u72 72),Z705,Z705⟩,⟨Z1447,Z6093,Z1447,Z1447⟩,⟨Z2382,Z7334,Z2382,Z2382⟩,Z3262⟩,⟨⟨Z816,Z4945,Z816,Z816⟩,⟨(R u91 Z1592 91),(R (R Z6521 u54 54) u118 118),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2537 u97 97),Z7541,(R Z2537 u97 97),(R Z2537 u97 97)⟩,Z3385⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3742,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u21 Z1100 21),(R Z5465 u36 36),(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u101 Z1933 101),Z6862,(R u101 Z1933 101),(R u101 Z1933 101)⟩,Z2859⟩,⟨⟨Z608,Z4242,Z608,Z608⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5819,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u44 Z2224 44),Z7026,(R u44 Z2224 44),(R u44 Z2224 44)⟩,(R Z3101 u108 108)⟩,⟨⟨Z729,(R (R Z4831 u8 8) u72 72),Z729,Z729⟩,⟨Z1505,Z6162,Z1505,Z1505⟩,⟨Z2431,Z7375,Z2431,Z2431⟩,Z3279⟩,⟨⟨Z894,Z5005,Z894,Z894⟩,⟨Z1640,Z6612,Z1640,Z1640⟩,⟨(R u116 Z2621 116),(R (R Z7657 u54 54) u118 118),(R u116 Z2621 116),(R u116 Z2621 116)⟩,Z3460⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3525,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z967 91),Z5089,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u98 Z1757 98),Z6719,(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨(R u116 Z2693 116),Z7703,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨Z300,Z3828,Z300,Z300⟩,⟨(R u21 Z1160 21),Z5571,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u101 Z1996 101),Z6921,(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u57 Z2929 57)⟩,⟨⟨Z666,(R (R Z4740 u8 8) u72 72),Z666,Z666⟩,⟨(R u91 Z1382 91),Z5976,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u101 Z2310 101),Z7081,(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R Z3183 u54 54)⟩,⟨⟨Z768,(R (R (R Z4867 u8 8) u36 36) u72 72),Z768,Z768⟩,⟨Z1533,(R (R Z6337 u54 54) u118 118),Z1533,Z1533⟩,⟨Z2451,(R (R Z7441 u54 54) u118 118),Z2451,Z2451⟩,Z3311⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3593,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u116 Z1019 116),(R Z5270 u36 36),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u98 Z1845 98),Z6781,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨Z2810,Z7785,Z2810,Z2810⟩⟩,⟨⟨(R Z455 u74 74),Z3886,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1199,(R Z5709 u36 36),Z1199,Z1199⟩,⟨Z2058,Z6953,Z2058,Z2058⟩,(R u57 Z2948 57)⟩,⟨⟨(R u10 Z683 10),(R (R Z4776 u8 8) u72 72),(R u10 Z683 10),(R u10 Z683 10)⟩,⟨(R u27 Z1401 27),Z6042,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2367,(R (R Z7149 u54 54) u118 118),Z2367,Z2367⟩,Z3236⟩,⟨⟨Z790,Z4908,Z790,Z790⟩,⟨(R u27 Z1558 27),(R (R Z6481 u54 54) u118 118),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R Z2483 u108 108),Z7504,(R Z2483 u108 108),(R Z2483 u108 108)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3665,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u21 Z1044 21),Z5417,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u101 Z1889 101),Z6827,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2842,(R (R Z7834 u54 54) u118 118),Z2842,Z2842⟩⟩,⟨⟨(R u91 Z548 91),(R (R Z4034 u8 8) u72 72),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R Z1248 u72 72),(R Z5766 u36 36),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R (R Z2166 u74 74) u108 108),Z7003,(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z712,(R (R Z4813 u8 8) u72 72),Z712,Z712⟩,⟨Z1476,Z6099,Z1476,Z1476⟩,⟨Z2401,(R (R Z7340 u54 54) u118 118),Z2401,Z2401⟩,Z3266⟩,⟨⟨(R Z825 u72 72),Z4959,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1606,Z6526,Z1606,Z1606⟩,⟨(R (R Z2565 u34 34) u52 52),(R (R Z7554 u54 54) u118 118),(R (R Z2565 u34 34) u52 52),(R (R Z2565 u34 34) u52 52)⟩,Z3412⟩⟩,⟨⟨⟨(R Z192 u72 72),Z3749,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1107,Z5478,Z1107,Z1107⟩,⟨(R u101 Z1940 101),(R (R Z6875 u54 54) u118 118),(R u101 Z1940 101),(R u101 Z1940 101)⟩,Z2879⟩,⟨⟨(R (R Z615 u74 74) u108 108),(R Z4330 u36 36),(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨(R u10 Z1324 10),Z5834,(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R u44 Z2230 44),(R (R Z7034 u54 54) u118 118),(R u44 Z2230 44),(R u44 Z2230 44)⟩,(R u57 Z3118 57)⟩,⟨⟨Z738,(R (R Z4847 u8 8) u72 72),Z738,Z738⟩,⟨Z1511,Z6252,Z1511,Z1511⟩,⟨Z2435,Z7387,Z2435,Z2435⟩,Z3284⟩,⟨⟨Z908,(R Z5018 u36 36),Z908,Z908⟩,⟨Z1646,Z6624,Z1646,Z1646⟩,⟨(R u116 Z2630 116),(R (R Z7664 u54 54) u118 118),(R u116 Z2630 116),(R u116 Z2630 116)⟩,Z3471⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31940 ok31940)
