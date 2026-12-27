import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1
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
private def s31664 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 11543863340) (lf 57349) (lf 57349)) (node (lf 401453) (lf 98967589650476) (lf 401453) (lf 401453)) (node (lf 15906480325) (lf 9530433550) (lf 15906480325) (lf 15906480325)) (node (lf 2007157) (lf 8191147083631627206676) (lf 2007157) (lf 2007157))) (node (node (lf 1171595) (lf 1116999920441557020) (lf 1171595) (lf 1171595)) (node (lf 12685090997) (lf 9371657643955939688476) (lf 12685090997) (lf 12685090997)) (node (lf 16711868629) (lf 1112511165563125808) (lf 16711868629) (lf 16711868629)) (node (lf 141304224653501) (lf 8707709976285125509168) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1261038683667218452) (lf 954870335466537012) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 68723570860085) (lf 9371810775139363586092) (lf 68723570860085) (lf 68723570860085)) (node (lf 1144036915530088606) (lf 1153042462899437660) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 3178765) (lf 129757271130206) (lf 3178765) (lf 3178765))) (node (node (lf 14966579343) (lf 1035945571368353878) (lf 14966579343) (lf 14966579343)) (node (lf 12953575613) (lf 1117002666804510792) (lf 12953575613) (lf 12953575613)) (node (lf 1639378441399517228) (lf 8707854069482969071624) (lf 1639378441399517228) (lf 1639378441399517228)) (lf 3260747))) (node (node (node (lf 1138823) (lf 15302418532) (lf 1138823) (lf 1138823)) (node (lf 3288719375) (lf 139649654702126) (lf 3288719375) (lf 3288719375)) (node (lf 1071978771065200782) (lf 882803943187972116) (lf 1071978771065200782) (lf 1071978771065200782)) (node (lf 16443547861) (lf 129752305074196) (lf 16443547861) (lf 16443547861))) (node (node (lf 927837190347636870) (lf 1134993976845107230) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 2023609) (lf 9298023790048298139676) (lf 2023609) (lf 2023609)) (node (lf 6241869851) (lf 1062952874139287612) (lf 6241869851) (lf 6241869851)) (node (lf 115457138711704186634616894) (lf 8191345257408394657840) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1269787) (lf 102263910301754) (lf 1269787) (lf 1269787)) (node (lf 95509714830349899919622172) (lf 8412526041208705155118) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 8634112179769926238370) (lf 6936642379230459625480) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3408153) (lf 9445804944504986124382) (lf 3408153) (lf 3408153))) (node (node (lf 1335331) (lf 139651063988320) (lf 1335331) (lf 1335331)) (node (lf 1613893) (lf 135800021213210) (lf 1613893) (lf 1613893)) (node (lf 13503584176538450182222) (lf 8781316789903305113614) (lf 13503584176538450182222) (lf 13503584176538450182222)) (lf 3277149))) (node (node (node (lf 565253) (lf 864774700667502616) (lf 565253) (lf 565253)) (node (lf 8781505959783715618958) (lf 109964048269376) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14698602707) (lf 846761396367941658) (lf 14698602707) (lf 14698602707)) (node (lf 2056315) (lf 8781442897289941483546) (lf 2056315) (lf 2056315))) (node (node (lf 29139004497941) (lf 837764098019508268) (lf 29139004497941) (lf 29139004497941)) (node (lf 8120705081) (lf 8412499016312405999656) (lf 8120705081) (lf 8120705081)) (node (lf 51133398294557) (lf 13960110160) (lf 51133398294557) (lf 51133398294557)) (node (lf 70927023841345) (lf 130854501072956) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 1946378261) (lf 1035933476740448320) (lf 1946378261) (lf 1946378261)) (node (lf 139100905906333) (lf 1026916379263762478) (lf 139100905906333) (lf 139100905906333)) (node (lf 135255904018658) (lf 8707556831907562078216) (lf 135255904018658) (lf 135255904018658)) (lf 3178801)) (node (node (lf 15503532199) (lf 1144050657881211000) (lf 15503532199) (lf 15503532199)) (node (lf 1477224663142137864) (lf 1112485874110955528) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 17248936113) (lf 107761669537806) (lf 17248936113) (lf 17248936113)) (lf 3309933))) (node (node (node (lf 11208351879) (lf 1144021517937393688) (lf 11208351879) (lf 11208351879)) (node (lf 12953460909) (lf 15301640288) (lf 12953460909) (lf 12953460909)) (node (lf 16443416773) (lf 1062947928685772826) (lf 16443416773) (lf 16443416773)) (node (lf 70926889492573) (lf 122056126218266) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 1677910035) (lf 1144021519279570988) (lf 1677910035) (lf 1677910035)) (node (lf 4228341787) (lf 9372080988917983051816) (lf 4228341787) (lf 4228341787)) (node (lf 1135028616763703452) (lf 17181335680) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 17249018049) (lf 8191345268403510935620) (lf 17249018049) (lf 17249018049))) (node (node (lf 12684861589) (lf 1135017066589290568) (lf 12684861589) (lf 12684861589)) (node (lf 12953575599) (lf 8486367063997741006900) (lf 12953575599) (lf 12953575599)) (node (lf 1925227) (lf 7674728314962298044424) (lf 1925227) (lf 1925227)) (lf 3350935)) (node (node (lf 11879653513) (lf 10603986974) (lf 11879653513) (lf 11879653513)) (node (lf 1925325) (lf 1112519958971924488) (lf 1925325) (lf 1925325)) (node (lf 111830139851395718072385586) (lf 8781641049076476379150) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 3187075)))) (node (node (node (node (lf 155655) (lf 13087703092) (lf 155655) (lf 155655)) (node (lf 892973) (lf 117659287601196) (lf 892973) (lf 892973)) (node (lf 6376005711) (lf 990869989521514510) (lf 6376005711) (lf 6376005711)) (node (lf 8389566565) (lf 8117414150532183326740) (lf 8389566565) (lf 8389566565))) (node (node (lf 17985536028) (lf 774706006654812190) (lf 17985536028) (lf 17985536028)) (node (lf 12685058197) (lf 7084324429206577840156) (lf 12685058197) (lf 12685058197)) (node (lf 16711868569) (lf 1112518862144634928) (lf 16711868569) (lf 16711868569)) (node (lf 139104664395965) (lf 8707746005082144538672) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 10268893321) (lf 107214464090164) (lf 10268893321) (lf 10268893321)) (node (lf 35738221977645) (lf 9371846803936382615596) (lf 35738221977645) (lf 35738221977645)) (node (lf 53332690051153) (lf 5460875831733246869512) (lf 53332690051153) (lf 53332690051153)) (node (lf 3293453) (lf 140753327095916) (lf 3293453) (lf 3293453))) (node (node (lf 122606218076303) (lf 1135024766928781398) (lf 122606218076303) (lf 122606218076303)) (node (lf 12953559217) (lf 9150611991234194735176) (lf 12953559217) (lf 12953559217)) (node (lf 16980484331) (lf 8781650052977196253192) (lf 16980484331) (lf 16980484331)) (lf 3211601))) (node (node (node (lf 1204363) (lf 16644595832) (lf 1204363) (lf 1204363)) (node (lf 61027123601455) (lf 12080382004) (lf 61027123601455) (lf 61027123601455)) (node (lf 1513262256791076936) (lf 936830091722645524) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 974951) (lf 8191291198819703324692) (lf 974951) (lf 974951))) (node (node (lf 1812111379) (lf 810740301231980584) (lf 1812111379) (lf 1812111379)) (node (lf 1564839) (lf 9371909845535072895004) (lf 1564839) (lf 1564839)) (node (lf 8255135771) (lf 13154803780) (lf 8255135771) (lf 8255135771)) (node (lf 141304358756543) (lf 8781650074967428808752) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 10404224882845128286226) (lf 1144016569262653498) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 106115557187757) (lf 9297996778346138517550) (lf 106115557187757) (lf 106115557187757)) (node (lf 7852564549) (lf 8117233999950018412552) (lf 7852564549) (lf 7852564549)) (lf 3162395)) (node (node (lf 12148121769) (lf 1135032459752079460) (lf 12148121769) (lf 12148121769)) (node (lf 11953940559313576148996) (lf 135803645329459) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16040943791) (lf 84671925010446) (lf 16040943791) (lf 16040943791)) (lf 3318163))) (node (node (node (lf 13221568645) (lf 954870333587488792) (lf 13221568645) (lf 13221568645)) (node (lf 35737416622125) (lf 139650862661696) (lf 35737416622125) (lf 35737416622125)) (node (lf 46734814781461) (lf 1112496870435356698) (lf 46734814781461) (lf 46734814781461)) (node (lf 17114833147) (lf 8191201130125690634266) (lf 17114833147) (lf 17114833147))) (node (node (lf 83418980732527781374738436) (lf 963877534184423468) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12416622761) (lf 9371729708147047514152) (lf 12416622761) (lf 12416622761)) (node (lf 68725987057693) (lf 16577691740) (lf 68725987057693) (lf 68725987057693)) (node (lf 70926889590881) (lf 8707863105269526151228) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 6241361947) (lf 1135012668542779456) (lf 6241361947) (lf 6241361947)) (node (lf 9298023808194401632412) (lf 9298185929530488422446) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 8121016421) (lf 96766150443016) (lf 8121016421) (lf 8121016421)) (lf 3326257)) (node (node (lf 15503581351) (lf 92369446043676) (lf 15503581351) (lf 15503581351)) (node (lf 14027399305) (lf 9127223304) (lf 14027399305) (lf 14027399305)) (node (lf 15906513073) (lf 8781532962685419290638) (lf 15906513073) (lf 15906513073)) (lf 3309935))) (node (node (node (lf 9740205143286557491204) (lf 878296495806578716) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 434227) (lf 17046683744) (lf 434227) (lf 434227)) (node (lf 121510330671253) (lf 1153006175592538138) (lf 121510330671253) (lf 121510330671253)) (node (lf 68726792364093) (lf 8117504225823265783834) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 5838725143) (lf 954870335063883822) (lf 5838725143) (lf 5838725143)) (node (lf 855787295844221082) (lf 9150368781461153497132) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1826911) (lf 990906275217506384) (lf 1826911) (lf 1826911)) (node (lf 3227907) (lf 8707863109667572662340) (lf 3227907) (lf 3227907))) (node (node (lf 990895282651873428) (lf 963886877818667092) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12819325087) (lf 8486367067296275890234) (lf 12819325087) (lf 12819325087)) (node (lf 909419) (lf 9445615746041636225032) (lf 909419) (lf 909419)) (lf 3522881)) (node (node (lf 3154485283) (lf 95668786282536) (lf 3154485283) (lf 3154485283)) (node (lf 1925327) (lf 806225706689396750) (lf 1925327) (lf 1925327)) (node (lf 2007251) (lf 9445795893325266255886) (lf 2007251) (lf 2007251)) (lf 3441021)))) (node (node (node (node (lf 548883) (lf 13422911560) (lf 548883) (lf 548883)) (node (lf 7315365933) (lf 136350985551916) (lf 7315365933) (lf 7315365933)) (node (lf 6375989263) (lf 1071955127135223822) (lf 6375989263) (lf 6375989263)) (node (lf 7852433461) (lf 8117450179329202356244) (lf 7852433461) (lf 7852433461))) (node (node (lf 1215997190170861574) (lf 878304192522305566) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 516147) (lf 7084360458003596869660) (lf 516147) (lf 516147)) (node (lf 16711753881) (lf 12616958003) (lf 16711753881) (lf 16711753881)) (node (lf 9445872513900345000124) (lf 122057602613296) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1253525) (lf 1135006071473012788) (lf 1253525) (lf 1253525)) (node (lf 68723839311917) (lf 8486529189186280128556) (lf 68723839311917) (lf 68723839311917)) (node (lf 1585320401457348688) (lf 78074452492296) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3244303) (lf 8781641085360360095824) (lf 3244303) (lf 3244303))) (node (node (lf 12953313433) (lf 125357412614240) (lf 12953313433) (lf 12953313433)) (node (lf 17248559281) (lf 9150621006130030886998) (lf 17248559281) (lf 17248559281)) (node (lf 16980484301) (lf 9445804897225986129928) (lf 16980484301) (lf 16980484301)) (lf 3391829))) (node (node (node (lf 1597587) (lf 17047249022) (lf 1597587) (lf 1597587)) (node (lf 105015240155279) (lf 105565599039546) (lf 105015240155279) (lf 105015240155279)) (node (lf 14027432137) (lf 1062930883168067604) (lf 14027432137) (lf 14027432137)) (node (lf 2023655) (lf 8191345242015231868948) (lf 2023655) (lf 2023655))) (node (node (lf 14161191059) (lf 954855489308098600) (lf 14161191059) (lf 14161191059)) (node (lf 2023591) (lf 9297933719155262193694) (lf 2023591) (lf 2023591)) (node (lf 14832853147) (lf 1112503470323793988) (lf 14832853147) (lf 14832853147)) (node (lf 9445881521099734106334) (lf 8191237177614407335996) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 10404369013426501148690) (lf 954868683447631936) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 139100906021021) (lf 8486367060699206123566) (lf 139100906021021) (lf 139100906021021)) (node (lf 15369789637) (lf 9445399573259522048008) (lf 15369789637) (lf 15369789637)) (lf 3326235)) (node (node (lf 1026919682631073954) (lf 1117019164512288870) (lf 1026919682631073954) (lf 1026919682631073954)) (node (lf 8412634141899923931268) (lf 666607515064238088) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 17114718383) (lf 96766553096206) (lf 17114718383) (lf 17114718383)) (lf 3490145))) (node (node (node (lf 1105927) (lf 107212585041944) (lf 1105927) (lf 1105927)) (node (lf 1369129474381430828) (lf 126457259802696) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 14295916741) (lf 936833390257528858) (lf 14295916741) (lf 14295916741)) (node (lf 17114816747) (lf 7674728324857902694426) (lf 17114816747) (lf 17114816747))) (node (node (lf 117110136316053) (lf 1026927928967725100) (lf 117110136316053) (lf 117110136316053)) (node (lf 12953526425) (lf 9150485872852442087464) (lf 12953526425) (lf 12953526425)) (node (lf 12839492374438441861148) (lf 15838576691) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 17249067261) (lf 122058944790596) (lf 17249067261) (lf 17249067261))) (node (node (lf 51131384569877) (lf 954873081494143048) (lf 51131384569877) (lf 51131384569877)) (node (lf 4362592303) (lf 9371981913024715604014) (lf 4362592303) (lf 4362592303)) (node (lf 8121016361) (lf 8707655911099364409352) (lf 8121016361) (lf 8121016361)) (lf 3506485)) (node (node (lf 26940786663433) (lf 105563585773596) (lf 26940786663433) (lf 26940786663433)) (node (lf 876623) (lf 936847137911209992) (lf 876623) (lf 876623)) (node (lf 130857723101360) (lf 122055320911886) (lf 130857723101360) (lf 130857723101360)) (lf 3506547))) (node (node (node (lf 110512261111943) (lf 837755301926486044) (lf 110512261111943) (lf 110512261111943)) (node (lf 1482931) (lf 139654620758136) (lf 1482931) (lf 1482931)) (node (lf 12618104422856248672278) (lf 12013928496) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 141304224768221) (lf 9445669799132769419290) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 14429642899) (lf 1035923581135798318) (lf 14429642899) (lf 14429642899)) (node (lf 1126004372998078618) (lf 9297969755648862617644) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 69825364451359) (lf 1062963873282097232) (lf 69825364451359) (lf 69825364451359)) (node (lf 3449251) (lf 122059750096976) (lf 3449251) (lf 3449251))) (node (node (lf 10551960982613777367054) (lf 1117009268907638868) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 17114325151) (lf 9298122885732774887482) (lf 17114325151) (lf 17114325151)) (node (lf 16040943843) (lf 129751499767816) (lf 16040943843) (lf 16040943843)) (lf 3227973)) (node (node (lf 7181033507) (lf 117659019165736) (lf 7181033507) (lf 7181033507)) (node (lf 1925339) (lf 792711603165724686) (lf 1925339) (lf 1925339)) (node (lf 2023635) (lf 7674539170375017906196) (lf 2023635) (lf 2023635)) (lf 3441023)))) (node (node (node (node (lf 1138821) (lf 14362894422) (lf 1138821) (lf 1138821)) (node (lf 15906349229) (lf 105564793733166) (lf 15906349229) (lf 15906349229)) (node (lf 14027448463) (lf 792714901700608020) (lf 14027448463) (lf 14027448463)) (node (lf 16712114357) (lf 9445615752638705991700) (lf 16712114357) (lf 16712114357))) (node (node (lf 9961593105864873598982) (lf 86870747512862) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 1515699) (lf 9297996768450533867548) (lf 1515699) (lf 1515699)) (node (lf 136353804779672) (lf 936852081955274803) (lf 136353804779672) (lf 136353804779672)) (node (lf 2089087) (lf 8117504237917893689392) (lf 2089087) (lf 2089087))) (node (node (lf 12416393353) (lf 864793392365174842) (lf 12416393353) (lf 12416393353)) (node (lf 68723570810909) (lf 9372062976718496792620) (lf 68723570810909) (lf 68723570810909)) (node (lf 6913040483) (lf 8781289765007005958152) (lf 6913040483) (lf 6913040483)) (node (lf 3358995) (lf 9445804936808404729936) (lf 3358995) (lf 3358995))) (node (node (lf 105563720745112) (lf 136352529055840) (lf 105563720745112) (lf 105563720745112)) (node (lf 811075) (lf 1144052852273938528) (lf 811075) (lf 811075)) (node (lf 139104127393965) (lf 7231790287708884205582) (lf 139104127393965) (lf 139104127393965)) (lf 3424599))) (node (node (node (lf 73733) (lf 878297595049787416) (lf 73733) (lf 73733)) (node (lf 855780697969049742) (lf 126456320278586) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 5704933395) (lf 1071938083161489428) (lf 5704933395) (lf 5704933395)) (node (lf 17249018101) (lf 7231916395095520575514) (lf 17249018101) (lf 17249018101))) (node (node (lf 7748434236364146507923) (lf 1134999474403246120) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3825639465) (lf 7084333443002902364200) (lf 3825639465) (lf 3825639465)) (node (lf 14698569883) (lf 1071964470836232243) (lf 14698569883) (lf 14698569883)) (node (lf 9408965512754617893054) (lf 114361826410556) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 8043618172539944263818) (lf 105562445185088) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 106115557073053) (lf 8486403089496225153070) (lf 106115557073053) (lf 106115557073053)) (node (lf 16443547845) (lf 84671522357256) (lf 16443547845) (lf 16443547845)) (lf 3195179)) (node (node (lf 1026919682631073924) (lf 1144040762276560998) (lf 1026919682631073924) (lf 1026919682631073924)) (node (lf 5436416069) (lf 693629112828510216) (lf 5436416069) (lf 5436416069)) (node (lf 17248936173) (lf 8707655914397899292686) (lf 17248936173) (lf 17248936173)) (lf 3178861))) (node (node (node (lf 9597689991) (lf 1116999920173121560) (lf 9597689991) (lf 9597689991)) (node (lf 11879702697) (lf 14227865684) (lf 11879702697) (lf 11879702697)) (node (lf 117112149942421) (lf 990890334647713818) (lf 117112149942421) (lf 117112149942421)) (node (lf 16846119099) (lf 8781532969282489057306) (lf 16846119099) (lf 16846119099))) (node (node (lf 7822230220957885309074) (lf 1116999921515298860) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 16711622809) (lf 9150611973642008690728) (lf 16711622809) (lf 16711622809)) (node (lf 139103053766813) (lf 15972810803) (lf 139103053766813) (lf 139103053766813)) (node (lf 17249067201) (lf 8117504248913009967172) (lf 17249067201) (lf 17249067201))) (node (node (lf 14832345243) (lf 1026930679290298440) (lf 14832345243) (lf 14832345243)) (node (lf 4228243487) (lf 9297996781644673400884) (lf 4228243487) (lf 4228243487)) (node (lf 6778593321) (lf 8117414143935113560072) (lf 6778593321) (lf 6778593321)) (lf 3522871)) (node (node (lf 11879653543) (lf 138548935098396) (lf 11879653543) (lf 11879653543)) (node (lf 1486246157188972610) (lf 999873890375589896) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 958547) (lf 8117504219226196017166) (lf 958547) (lf 958547)) (lf 3408249))) (node (node (node (lf 900812293645844612) (lf 963877533110681628) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1482805) (lf 6862999526919656341528) (lf 1482805) (lf 1482805)) (node (lf 14967038103) (lf 1112503468981616688) (lf 14967038103) (lf 14967038103)) (node (lf 139105067049149) (lf 8781650062872800903194) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 7895918115861830975622) (lf 837768496066019380) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 35738222026781) (lf 7379562415175108132908) (lf 35738222026781) (lf 35738222026781)) (node (lf 140202699612319) (lf 1153035865829670992) (lf 140202699612319) (lf 140202699612319)) (node (lf 3178761) (lf 122060555403356) (lf 3178761) (lf 3178761))) (node (node (lf 14966579355) (lf 1144030866671910996) (lf 14966579355) (lf 14966579355)) (node (lf 35738222010417) (lf 1116998268757999680) (lf 35738222010417) (lf 35738222010417)) (node (lf 59930565189677) (lf 8191291192222633558024) (lf 59930565189677) (lf 59930565189677)) (lf 3457353)) (node (node (lf 1342130966965354530) (lf 136350717116456) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 14027432133) (lf 882783596854009870) (lf 14027432133) (lf 14027432133)) (node (lf 2056371) (lf 7231916391796985692180) (lf 2056371) (lf 2056371)) (lf 13087506460))))) (node (node (node (node (node (lf 155653) (lf 13087637548) (lf 155653) (lf 155653)) (node (lf 7315267629) (lf 102266124582956) (lf 7315267629) (lf 7315267629)) (node (lf 15906611405) (lf 16577052686) (lf 15906611405) (lf 15906611405)) (node (lf 8389599349) (lf 8707655917696434176020) (lf 8389599349) (lf 8389599349))) (node (node (lf 1269899) (lf 1135014318951071772) (lf 1269899) (lf 1269899)) (node (lf 103916265447573) (lf 6420241642551826022428) (lf 103916265447573) (lf 103916265447573)) (node (lf 14430150809) (lf 1062946276330856496) (lf 14430150809) (lf 14430150809)) (node (lf 141304224522429) (lf 107763951239216) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 10330428896601853558792) (lf 963869285632622644) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 33539064438813) (lf 8412616112101741101100) (lf 33539064438813) (lf 33539064438813)) (node (lf 1144036915530023070) (lf 1071986465699643500) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3195149) (lf 130856782774366) (lf 3195149) (lf 3195149))) (node (node (lf 14966841503) (lf 1035945575126450262) (lf 14966841503) (lf 14966841503)) (node (lf 12953575601) (lf 1135017065582428232) (lf 12953575601) (lf 12953575601)) (node (lf 13429788191944845590572) (lf 8781641045777941495816) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3293515))) (node (node (node (lf 1204359) (lf 15436177510) (lf 1204359) (lf 1204359)) (node (lf 7449485359) (lf 102266661453876) (lf 7449485359) (lf 7449485359)) (node (lf 1712209) (lf 1112496870032703508) (lf 1712209) (lf 1712209)) (node (lf 16443416757) (lf 130851816718356) (lf 16443416757) (lf 16443416757))) (node (node (lf 927837191354310794) (lf 1144021518340046878) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 1564851) (lf 9371810766343270563868) (lf 1564851) (lf 1564851)) (node (lf 8255168603) (lf 1071960072789655603) (lf 8255168603) (lf 8255168603)) (node (lf 141304358985951) (lf 8707854091473201627184) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 32437673631771) (lf 1035930178205564986) (lf 32437673631771) (lf 32437673631771)) (node (lf 95509714816837451367415836) (lf 8486313017503677579310) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1876069) (lf 7231790284410349322248) (lf 1876069) (lf 1876069)) (lf 3424537)) (node (node (lf 1368227) (lf 1035953267949748324) (lf 1368227) (lf 1368227)) (node (lf 55531042054213) (lf 135801497608240) (lf 55531042054213) (lf 55531042054213)) (node (lf 13503516619794991923246) (lf 6493947546356924235790) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3293533))) (node (node (node (lf 4630683653) (lf 878307490654584856) (lf 4630683653) (lf 4630683653)) (node (lf 1071961176664227982) (lf 12885688384) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14430134419) (lf 846775146571595802) (lf 14430134419) (lf 14430134419)) (node (lf 8523849851) (lf 7231970438291049119770) (lf 8523849851) (lf 8523849851))) (node (node (lf 46731190542357) (lf 878304193461829676) (lf 46731190542357) (lf 46731190542357)) (node (lf 3825541145) (lf 8486285992607378423848) (lf 3825541145) (lf 3825541145)) (node (lf 68725718605853) (lf 16577593424) (lf 68725718605853) (lf 68725718605853)) (node (lf 70927023808609) (lf 140750105870396) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 33537051025429) (lf 1035935129564659776) (lf 33537051025429) (lf 33537051025429)) (node (lf 7084401006900703232156) (lf 1035923578652721198) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1108016365720846502) (lf 8781343808202534502408) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3211569)) (node (node (lf 11745419427) (lf 1144052853146370172) (lf 11745419427) (lf 11745419427)) (node (lf 14027399365) (lf 846751500763291656) (lf 14027399365) (lf 14027399365)) (node (lf 16040730801) (lf 7674728318260832927758) (lf 16040730801) (lf 16040730801)) (lf 3342701))) (node (node (node (lf 1122313) (lf 878288799225069596) (lf 1122313) (lf 1122313)) (node (lf 12953460905) (lf 15435874400) (lf 12953460905) (lf 12953460905)) (node (lf 14295802005) (lf 1112518860668239898) (lf 14295802005) (lf 14295802005)) (node (lf 70926889492541) (lf 129752707727386) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 2080579607) (lf 810743599766863918) (lf 2080579607) (lf 2080579607)) (node (lf 67624193450011) (lf 7084333445201925619756) (lf 67624193450011) (lf 67624193450011)) (node (lf 1135028616763637916) (lf 17181892736) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 1157564759124410560) (lf 8707854102468317904964) (lf 1157564759124410560) (lf 1157564759124410560))) (node (node (lf 14832345237) (lf 1135017070347386952) (lf 14832345237) (lf 14832345237)) (node (lf 12953575583) (lf 9298023803242437673012) (lf 12953575583) (lf 12953575583)) (node (lf 7449976939) (lf 8117450172732132589576) (lf 7449976939) (lf 7449976939)) (lf 3375425)) (node (node (lf 12416524425) (lf 138549069316126) (lf 12416524425) (lf 12416524425)) (node (lf 1679499) (lf 1153019920025387016) (lf 1679499) (lf 1679499)) (node (lf 2023669) (lf 8707863079980758712334) (lf 2023669) (lf 2023669)) (lf 3219847)))) (node (node (node (node (lf 286727) (lf 13087752250) (lf 286727) (lf 286727)) (node (lf 4094042157) (lf 11543511084) (lf 4094042157) (lf 4094042157)) (node (lf 7449747535) (lf 990890333842407438) (lf 7449747535) (lf 7449747535)) (node (lf 8389566549) (lf 8707709960891962720276) (lf 8389566549) (lf 8389566549))) (node (node (lf 147337511141380) (lf 878297595452440606) (lf 147337511141380) (lf 147337511141380)) (node (lf 134702859460757) (lf 774704904257503260) (lf 134702859460757) (lf 134702859460757)) (node (lf 16711852233) (lf 1071955129416925232) (lf 16711852233) (lf 16711852233)) (node (lf 139104127525053) (lf 8781532981377116962864) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1253527) (lf 1026919680415924276) (lf 1253527) (lf 1253527)) (node (lf 35738221977629) (lf 9298113870836938735660) (lf 35738221977629) (lf 35738221977629)) (node (lf 70925010329693) (lf 6493893499862860808200) (lf 70925010329693) (lf 70925010329693)) (node (lf 3326221) (lf 140753461313646) (lf 3326221) (lf 3326221))) (node (node (lf 8191210140077751713934) (lf 1144031962425442390) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17248559293) (lf 9298185943824139583560) (lf 17248559293) (lf 17248559293)) (node (lf 16980484325) (lf 9445732839631948070920) (lf 16980484325) (lf 16980484325)) (lf 3244369))) (node (node (node (lf 1335435) (lf 16912572540) (lf 1335435) (lf 1335435)) (node (lf 61026184060943) (lf 126455917625396) (lf 61026184060943) (lf 61026184060943)) (node (lf 184723389923400) (lf 1112503467102568468) (lf 184723389923400) (lf 184723389923400)) (node (lf 974935) (lf 8707800032884510294036) (lf 974935) (lf 974935))) (node (node (lf 82814444134824463330082835) (lf 837761898996252712) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1564823) (lf 1116978477548699676) (lf 1564823) (lf 1564823)) (node (lf 14967087323) (lf 13154312260) (lf 14967087323) (lf 14967087323)) (node (lf 140204578824415) (lf 8781713125362212110384) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 10404368998033204142098) (lf 1144021520219095098) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 139101174472891) (lf 7379562416274619760686) (lf 139101174472891) (lf 139101174472891)) (node (lf 13134604257418382426180) (lf 8191020976244990836744) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3195163)) (node (node (lf 15369347241) (lf 1135032463510175844) (lf 15369347241) (lf 15369347241)) (node (lf 11953940565910645915652) (lf 135805658841139) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 17114718439) (lf 7674539167076483022862) (lf 17114718439) (lf 17114718439)) (lf 3375457))) (node (node (node (lf 1220741) (lf 963853892469833752) (lf 1220741) (lf 1220741)) (node (lf 35737416622121) (lf 116561655005256) (lf 35737416622121) (lf 35737416622121)) (node (lf 51132995510293) (lf 10335182874) (lf 51132995510293) (lf 51132995510293)) (node (lf 16980599019) (lf 8707709964190497603610) (lf 16980599019) (lf 16980599019))) (node (node (lf 83418980840616371454885892) (lf 94567328907308) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12416622745) (lf 864783493874843688) (lf 12416622745) (lf 12416622745)) (node (lf 68725718556701) (lf 14898937907) (lf 68725718556701) (lf 68725718556701)) (node (lf 70926889590849) (lf 8781713131959281877052) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 51131384569883) (lf 1135014321366990912) (lf 51131384569883) (lf 51131384569883)) (node (lf 9298010295745849426076) (lf 9371972905825460846638) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 6913040457) (lf 7674638242969750470664) (lf 6913040457) (lf 6913040457)) (lf 3375413)) (node (node (lf 15503515783) (lf 94568469331996) (lf 15503515783) (lf 15503515783)) (node (lf 114362699776136) (lf 12013600776) (lf 114362699776136) (lf 114362699776136)) (node (lf 17248690353) (lf 9445615749340171108366) (lf 17248690353) (lf 17248690353)) (lf 3342703))) (node (node (node (lf 9740205152082650513412) (lf 878297595318222876) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 483379) (lf 136354743648356) (lf 483379) (lf 483379)) (node (lf 134704470204565) (lf 846773490995847216) (lf 134704470204565) (lf 134704470204565)) (node (lf 114852675792889672658419804) (lf 8191291202118238208026) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10671562903) (lf 963865987097739310) (lf 10671562903) (lf 10671562903)) (node (lf 1126004373065261234) (lf 9371729710346070769708) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 69825498701911) (lf 1112510068198965328) (lf 69825498701911) (lf 69825498701911)) (node (lf 3252619) (lf 8781650085962545086532) (lf 3252619) (lf 3252619))) (node (node (lf 1302559) (lf 116557561462868) (lf 1302559) (lf 1302559)) (node (lf 17114325179) (lf 9298023806540972556346) (lf 17114325179) (lf 17114325179)) (node (lf 16040960235) (lf 114358336749576) (lf 16040960235) (lf 16040960235)) (lf 3547567)) (node (node (lf 3959808045) (lf 102265856147496) (lf 3959808045) (lf 3959808045)) (node (lf 1695883) (lf 693632411363393550) (lf 1695883) (lf 1695883)) (node (lf 2007219) (lf 6936669407425293664276) (lf 2007219) (lf 2007219)) (lf 3539325)))) (node (node (node (node (lf 548899) (lf 13422362691) (lf 548899) (lf 548899)) (node (lf 12685025453) (lf 138550008840236) (lf 12685025453) (lf 12685025453)) (node (lf 7449731087) (lf 1153019920428040206) (lf 7449731087) (lf 7449731087)) (node (lf 16980582645) (lf 8191237155624174780436) (lf 16980582645) (lf 16980582645))) (node (node (lf 1216014782356905990) (lf 878307491057238046) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 417815) (lf 9297969746852769595420) (lf 417815) (lf 417815)) (node (lf 117661972889752) (lf 12617932860) (lf 117661972889752) (lf 117661972889752)) (node (lf 9445872513899808129212) (lf 129754184122416) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 101715094446217) (lf 1135014320561684532) (lf 101715094446217) (lf 101715094446217)) (node (lf 68723839311901) (lf 9150611975841031946284) (lf 68723839311901) (lf 68723839311901)) (node (lf 1585337444088922204) (lf 8117206978352254140424) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 3260687) (lf 8707863116264642429008) (lf 3260687) (lf 3260687))) (node (node (lf 12953297049) (lf 126453166162016) (lf 12953297049) (lf 12953297049)) (node (lf 9445602264933595545776) (lf 1135032458745249888) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 16980484269) (lf 5682263785514463297550) (lf 16980484269) (lf 16980484269)) (lf 3490133))) (node (node (node (lf 1597603) (lf 878287699444989976) (lf 1597603) (lf 1597603)) (node (lf 131403519221903) (lf 109963645616186) (lf 131403519221903) (lf 131403519221903)) (node (lf 114912791199944) (lf 1112518860265586708) (lf 114912791199944) (lf 114912791199944)) (node (lf 2023639) (lf 8707854076080038838292) (lf 2023639) (lf 2023639))) (node (node (lf 10403111059) (lf 92368305651752) (lf 10403111059) (lf 10403111059)) (node (lf 9076653869361316282518) (lf 6420241649148895789096) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14967070931) (lf 999906881429028932) (lf 14967070931) (lf 14967070931)) (node (lf 9445881521099734106302) (lf 8707746011679214305340) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 102815008792731) (lf 954870336271843392) (lf 102815008792731) (lf 102815008792731)) (node (lf 106115557138605) (lf 9298023799943902789678) (lf 106115557138605) (lf 106115557138605)) (node (lf 134706081079493) (lf 6493947543058389352456) (lf 134706081079493) (lf 134706081079493)) (lf 3408159)) (node (node (lf 1026915284316078212) (lf 1135033559263707238) (lf 1026915284316078212) (lf 1026915284316078212)) (node (lf 8412670170696942895236) (lf 806225706286743560) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 140203773485231) (lf 7674638246268285353998) (lf 140203773485231) (lf 140203773485231)) (lf 3514795))) (node (node (node (lf 1006706695) (lf 1026927927625547800) (lf 1006706695) (lf 1006706695)) (node (lf 1369129474381414440) (lf 136352864600136) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 14295916693) (lf 936847139119169562) (lf 14295916693) (lf 14295916693)) (node (lf 17114816731) (lf 8117450182627737239578) (lf 17114816731) (lf 17114816731))) (node (node (lf 117110136348821) (lf 1035922481624170540) (lf 117110136348821) (lf 117110136348821)) (node (lf 16711688377) (lf 1134999473396383784) (lf 16711688377) (lf 16711688377)) (node (lf 12839492372788973043740) (lf 15839158380) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 141304359002305) (lf 129755526299716) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 6241624093) (lf 963880280748900424) (lf 6241624093) (lf 6241624093)) (node (lf 4362592287) (lf 7084387492795500675124) (lf 4362592287) (lf 4362592287)) (node (lf 6912811049) (lf 8781442887394336833544) (lf 6912811049) (lf 6912811049)) (lf 3522869)) (node (node (lf 2751782921) (lf 10469769244) (lf 2751782921) (lf 2751782921)) (node (lf 745539) (lf 1112503466297262088) (lf 745539) (lf 745539)) (node (lf 1153052362329948336) (lf 129751902421006) (lf 1153052362329948336) (lf 1153052362329948336)) (lf 3539315))) (node (node (node (lf 110512261243017) (lf 878304192388087836) (lf 110512261243017) (lf 110512261243017)) (node (lf 1532083) (lf 139654889193596) (lf 1532083) (lf 1532083)) (node (lf 1540295949585891350) (lf 16577331248) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 141304224768189) (lf 8781641055673546145818) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 10671546503) (lf 1116999921649516590) (lf 10671546503) (lf 10671546503)) (node (lf 1548349) (lf 7084387488397454164012) (lf 1548349) (lf 1548349)) (node (lf 69825364418591) (lf 1112518864292118608) (lf 69825364418591) (lf 69825364418591)) (node (lf 3514795) (lf 129756331606096) (lf 3514795) (lf 3514795))) (node (node (lf 10671579287) (lf 1135023663659057236) (lf 10671579287) (lf 10671579287)) (node (lf 9371810785588751483038) (lf 8412616123096857378880) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 16846282987) (lf 130851011411976) (lf 16846282987) (lf 16846282987)) (lf 3260741)) (node (node (lf 1342104577880981538) (lf 11275075624) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 1794187) (lf 806241099852414990) (lf 1794187) (lf 1794187)) (node (lf 2023603) (lf 8117261028144852451348) (lf 2023603) (lf 2023603)) (lf 3506559)))) (node (node (node (node (lf 1204357) (lf 1138784) (lf 1204357) (lf 1204357)) (node (lf 129754989985965) (lf 109962840309806) (lf 129754989985965) (lf 129754989985965)) (node (lf 16040845519) (lf 1112485874916261908) (lf 16040845519) (lf 16040845519)) (node (lf 16980549861) (lf 114359142055956) (lf 16980549861) (lf 16980549861))) (node (node (lf 113811198828687) (lf 1035914785042776094) (lf 113811198828687) (lf 113811198828687)) (node (lf 1564857) (lf 7379562406379015110684) (lf 1564857) (lf 1564857)) (node (lf 136353670561944) (lf 990895278289027123) (lf 136353670561944) (lf 136353670561944)) (node (lf 70927023726687) (lf 8191291214212866113584) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 1253513) (lf 900822189384204346) (lf 1253513) (lf 1253513)) (node (lf 68723570745373) (lf 9372080991117006307372) (lf 68723570745373) (lf 68723570745373)) (node (lf 15504023779) (lf 9445372551661757775880) (lf 15504023779) (lf 15504023779)) (node (lf 3227925) (lf 8781650099156684619868) (lf 3227925) (lf 3227925))) (node (node (lf 12886196380) (lf 138547794247776) (lf 12886196380) (lf 12886196380)) (node (lf 1614019) (lf 9150621013826612281444) (lf 1614019) (lf 1614019)) (node (lf 9298226494919463764140) (lf 81373390077966) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3490135))) (node (node (node (lf 1409359877) (lf 810731505138958360) (lf 1409359877) (lf 1409359877)) (node (lf 1071961176731410598) (lf 136351925076026) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14430150867) (lf 1153019920830693396) (lf 14430150867) (lf 14430150867)) (node (lf 16712114361) (lf 96767358402586) (lf 16712114361) (lf 16712114361))) (node (node (lf 1220629) (lf 1135014319756378152) (lf 1220629) (lf 1220629)) (node (lf 3825639449) (lf 7379481348182792060968) (lf 3825639449) (lf 3825639449)) (node (lf 16846119067) (lf 1071964471440556100) (lf 16846119067) (lf 16846119067)) (node (lf 2105473) (lf 120958896275516) (lf 2105473) (lf 2105473))) (node (node (lf 8043618171440365453450) (lf 107215269396544) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 139101174472877) (lf 9150485876150976970798) (lf 139101174472877) (lf 139101174472877)) (node (lf 1099008066820260036) (lf 7674539163777948139528) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3244331)) (node (node (lf 3154452519) (lf 1135043454868357240) (lf 3154452519) (lf 3154452519)) (node (lf 44535120437257) (lf 806229004821676040) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040960209) (lf 8781442890692871716878) (lf 16040960209) (lf 16040960209)) (lf 3195245))) (node (node (node (lf 10134560903) (lf 1134990678310223896) (lf 10134560903) (lf 10134560903)) (node (lf 12953460911) (lf 138552693194836) (lf 12953460911) (lf 12953460911)) (node (lf 14832804037) (lf 1112510064575086618) (lf 14832804037) (lf 14832804037)) (node (lf 9372081034554964132026) (lf 9445615755937240875034) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 7822230218758660702340) (lf 1135001673426501676) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9150449853405299277976) (lf 9150620980841263448104) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 139103053717661) (lf 15973376110) (lf 139103053717661) (lf 139103053717661)) (node (lf 17249050873) (lf 8191291225207982391364) (lf 17249050873) (lf 17249050873))) (node (node (lf 103914386186389) (lf 1035937874786959432) (lf 103914386186389) (lf 103914386186389)) (node (lf 8523341871) (lf 9371783757939645825076) (lf 8523341871) (lf 8523341871)) (node (lf 8120770601) (lf 8707709954294892953608) (lf 8120770601) (lf 8120770601)) (lf 3277117)) (node (node (lf 11342766217) (lf 139648446742556) (lf 11342766217) (lf 11342766217)) (node (lf 1695949) (lf 1062947927477813256) (lf 1695949) (lf 1695949)) (node (lf 958515) (lf 8191291195521168441358) (lf 958515) (lf 958515)) (lf 3424633))) (node (node (node (lf 7379454317793297612932) (lf 85771235885084) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 11363716799950966136882) (lf 9297996766251510611992) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 122609976631447) (lf 990888681219186736) (lf 122609976631447) (lf 122609976631447)) (node (lf 141304224719069) (lf 8781713113267584204826) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1253401) (lf 864790093830291508) (lf 1253401) (lf 1253401)) (node (lf 68723839311931) (lf 864785692898099244) (lf 68723839311931) (lf 68723839311931)) (node (lf 140202699579551) (lf 1153057308252569680) (lf 140202699579551) (lf 140202699579551)) (node (lf 3211529) (lf 129757136912476) (lf 3211529) (lf 3211529))) (node (node (lf 10671546511) (lf 117657073090646) (lf 10671546511) (lf 10671546511)) (node (lf 70922862567473) (lf 1144019866924875840) (lf 70922862567473) (lf 70922862567473)) (node (lf 68726792429613) (lf 8707800026287440527368) (lf 68726792429613) (lf 68726792429613)) (lf 3162443)) (node (node (lf 1342130966965370914) (lf 138549740404776) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 14832771277) (lf 882803942785318926) (lf 14832771277) (lf 14832771277)) (node (lf 1859795) (lf 96766955749396) (lf 1859795) (lf 1859795)) (lf 13087522846))))) (node (node (node (node (node (lf 286725) (lf 13087653934) (lf 286725) (lf 286725)) (node (lf 499757) (lf 105564659515436) (lf 499757) (lf 499757)) (node (lf 1062970472298815684) (lf 936826793187762190) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 8121131093) (lf 7231970434992514236436) (lf 8121131093) (lf 8121131093))) (node (node (lf 17985404932) (lf 1144021518205829148) (lf 17985404932) (lf 17985404932)) (node (lf 12416622741) (lf 6641602571436743295004) (lf 12416622741) (lf 12416622741)) (node (lf 16711868617) (lf 1062947930162167856) (lf 16711868617) (lf 16711868617)) (node (lf 139104664527069) (lf 8117450194722365145136) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1261038683667218440) (lf 963877534721294388) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 68723570860077) (lf 8486403088396713525292) (lf 68723570860077) (lf 68723570860077)) (node (lf 1144036915261587614) (lf 1112519965682810988) (lf 1144036915261587614) (lf 1144036915261587614)) (node (lf 3244301) (lf 140752387571806) (lf 3244301) (lf 3244301))) (node (node (lf 87421577519247) (lf 1117010368419266646) (lf 87421577519247) (lf 87421577519247)) (node (lf 17248559295) (lf 1144024264971386952) (lf 17248559295) (lf 17248559295)) (node (lf 1639378441399468076) (lf 9445723832432693313544) (lf 1639378441399468076) (lf 1639378441399468076)) (lf 3342667))) (node (node (node (lf 1335431) (lf 15436636262) (lf 1335431) (lf 1335431)) (node (lf 26941189316623) (lf 105565196386356) (lf 26941189316623) (lf 26941189316623)) (node (lf 53331750412361) (lf 9932529684) (lf 53331750412361) (lf 53331750412361)) (node (lf 991351) (lf 140747421515796) (lf 991351) (lf 991351))) (node (node (lf 7600842271574514024582) (lf 774711504212951080) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1466535) (lf 9298059818845317169180) (lf 1466535) (lf 1466535)) (node (lf 6376087579) (lf 1071960077420576828) (lf 6376087579) (lf 6376087579)) (node (lf 141304358887647) (lf 8781641067768174051376) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 50029859676187) (lf 1116994971498381370) (lf 50029859676187) (lf 50029859676187)) (node (lf 95509714830349899516968988) (lf 9297969756748374245422) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 6778806341) (lf 81372987424776) (lf 6778806341) (lf 6778806341)) (lf 3473689)) (node (node (lf 1859747) (lf 1035953271707844708) (lf 1859747) (lf 1859747)) (node (lf 11953940565910847266882) (lf 135802302988339) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 13503584176538449985582) (lf 6936669404126758780942) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3342685))) (node (node (node (lf 10000343173) (lf 900803497686532120) (lf 10000343173) (lf 10000343173)) (node (lf 1450033) (lf 136352327729216) (lf 1450033) (lf 1450033)) (node (lf 8043744303020015894674) (lf 1112492472388780058) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8389615675) (lf 103364428267546) (lf 8389615675) (lf 8389615675))) (node (node (lf 46732801155093) (lf 864785695783780396) (lf 46732801155093) (lf 46732801155093)) (node (lf 8120639513) (lf 9150368779262130241576) (lf 8120639513) (lf 8120639513)) (node (lf 68725987057749) (lf 14764703795) (lf 68725987057749) (lf 68725987057749)) (node (lf 70927023808577) (lf 8707854098070271393852) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 51129237069845) (lf 1116998270033264704) (lf 51129237069845) (lf 51129237069845)) (node (lf 9298023808194401697964) (lf 8486529190285791756334) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 135255434215590) (lf 9445426594857286320136) (lf 135255434215590) (lf 135255434215590)) (lf 3244337)) (node (node (lf 15503515811) (lf 1144052856904466556) (lf 15503515811) (lf 15503515811)) (node (lf 114912455598217) (lf 846775145363636232) (lf 114912455598217) (lf 114912455598217)) (node (lf 17248919761) (lf 8117450176030667472910) (lf 17248919761) (lf 17248919761)) (lf 3211631))) (node (node (node (lf 40134926082057) (lf 774704907143184412) (lf 40134926082057) (lf 40134926082057)) (node (lf 864788446912544936) (lf 16643981408) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 16443416725) (lf 1071941381091909658) (lf 16443416725) (lf 16443416725)) (node (lf 70926889361469) (lf 130852219371546) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 5838675991) (lf 900815592314437678) (lf 5838675991) (lf 5838675991)) (node (lf 105016045559963) (lf 7379481350381815316524) (lf 105016045559963) (lf 105016045559963)) (node (lf 9298154428528259072156) (lf 990906273405468723) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3162371) (lf 8781641078763290329156) (lf 3162371) (lf 3162371))) (node (node (lf 14832607389) (lf 1144024265844047944) (lf 14832607389) (lf 14832607389)) (node (lf 17114341567) (lf 7896071256936496496698) (lf 17114341567) (lf 17114341567)) (node (lf 893035) (lf 8707745983091911983112) (lf 893035) (lf 893035)) (lf 3408193)) (node (node (lf 101716705222793) (lf 139648580960286) (lf 101716705222793) (lf 101716705222793)) (node (lf 1695939) (lf 1153057303420731400) (lf 1695939) (lf 1695939)) (node (lf 2056437) (lf 8781650056275731136526) (lf 2056437) (lf 2056437)) (lf 3391869)))) (node (node (node (node (lf 548871) (lf 12886040640) (lf 548871) (lf 548871)) (node (lf 59927477755949) (lf 125355869110316) (lf 59927477755949) (lf 59927477755949)) (node (lf 5436465167) (lf 999877188910473230) (lf 5436465167) (lf 5436465167)) (node (lf 8389566517) (lf 107762072190996) (lf 8389566517) (lf 8389566517))) (node (node (lf 1171471) (lf 810734803673841694) (lf 1171471) (lf 1171471)) (node (lf 16443154581) (lf 7084333436405832597532) (lf 16443154581) (lf 16443154581)) (node (lf 14295834777) (lf 1112519961656279088) (lf 14295834777) (lf 14295834777)) (node (lf 9445872513900345131228) (lf 114361021104176) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10268876937) (lf 1035926879670681652) (lf 10268876937) (lf 10268876937)) (node (lf 68723839311925) (lf 1135001672419639340) (lf 68723839311925) (lf 68723839311925)) (node (lf 70925010329681) (lf 6936615357632695353352) (lf 70925010329681) (lf 70925010329681)) (node (lf 3162383) (lf 8191345275000580702288) (lf 3162383) (lf 3162383))) (node (node (lf 10671595673) (lf 1144031966183538774) (lf 10671595673) (lf 10671595673)) (node (lf 12953526449) (lf 9371972920119112007752) (lf 12953526449) (lf 12953526449)) (node (lf 15906676941) (lf 8781713103371979554824) (lf 15906676941) (lf 15906676941)) (lf 3293521))) (node (node (node (lf 1597579) (lf 16913031292) (lf 1597579) (lf 1597579)) (node (lf 7449468943) (lf 138550545711156) (lf 7449468943) (lf 7449468943)) (node (lf 184724396580942) (lf 990873288056397844) (lf 184724396580942) (lf 184724396580942)) (node (lf 2040055) (lf 8781587009179482718228) (lf 2040055) (lf 2040055))) (node (node (lf 10134659219) (lf 864783496760524840) (lf 10134659219) (lf 10134659219)) (node (lf 2023615) (lf 1144000075715575836) (lf 2023615) (lf 2023615)) (node (lf 14832853203) (lf 16577495108) (lf 14832853203) (lf 14832853203)) (node (lf 140204578824383) (lf 107764756545596) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 10404369013426501156891) (lf 900825487919087680) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 139100906021045) (lf 864786792409727022) (lf 139100906021045) (lf 139100906021045)) (node (lf 130307497681093) (lf 8707529810309797806088) (lf 130307497681093) (lf 130307497681093)) (lf 3277083)) (node (node (lf 15369412777) (lf 1144039659006836836) (lf 15369412777) (lf 15369412777)) (node (lf 8412670172896167502018) (lf 806222407751811080) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16040911023) (lf 8707556835206096961550) (lf 16040911023) (lf 16040911023)) (lf 3408225))) (node (node (node (lf 13221666949) (lf 963877532842246168) (lf 13221666949) (lf 13221666949)) (node (lf 35737416605737) (lf 13422559304) (lf 35737416605737) (lf 35737416605737)) (node (lf 12544308438262509879316) (lf 12013748250) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16980599003) (lf 8781496940485470027802) (lf 16980599003) (lf 16980599003))) (node (node (lf 99516339658901) (lf 94564442988588) (lf 99516339658901) (lf 99516339658901)) (node (lf 16711622837) (lf 8412616109902717845544) (lf 16711622837) (lf 16711622837)) (node (lf 12839492374438441861204) (lf 14899634270) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 70926889394241) (lf 114362363281476) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 4093878293) (lf 1144019867797536832) (lf 4093878293) (lf 4093878293)) (node (lf 9298023808193998979228) (lf 9150620984139798331438) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 6913040425) (lf 8117360100739585015816) (lf 6913040425) (lf 6913040425)) (lf 3391797)) (node (node (lf 8486285992611741450374) (lf 98966515908636) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 647235) (lf 16577003528) (lf 647235) (lf 647235)) (node (lf 140753462198480) (lf 114358739402766) (lf 140753462198480) (lf 140753462198480)) (lf 3482023))) (node (node (node (lf 9740205152083657170950) (lf 810733704162213916) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 417827) (lf 138553766936676) (lf 417827) (lf 417827)) (node (lf 9003002017000365523092) (lf 882803945067020336) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 114852675792889672658419772) (lf 8707800036183045177370) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 14429659287) (lf 95666840535086) (lf 14429659287) (lf 14429659287)) (node (lf 9224227824150620029082) (lf 6862999537914772619308) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332690001951) (lf 999913472794427443) (lf 53332690001951) (lf 53332690001951)) (node (lf 3318163) (lf 8781713136357328388164) (lf 3318163) (lf 3318163))) (node (node (lf 34636696870927) (lf 116561319559252) (lf 34636696870927) (lf 34636696870927)) (node (lf 12819226783) (lf 9371810782835944980538) (lf 12819226783) (lf 12819226783)) (node (lf 15906726115) (lf 120955406614536) (lf 15906726115) (lf 15906726115)) (lf 3178821)) (node (node (lf 7181033517) (lf 105564391079976) (lf 7181033517) (lf 7181033517)) (node (lf 1794243) (lf 806229005224329230) (lf 1794243) (lf 1794243)) (node (lf 2056439) (lf 7231817312605183361044) (lf 2056439) (lf 2056439)) (lf 3359103)))) (node (node (node (node (lf 9518817198302440767492) (lf 13423370312) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 15906250925) (lf 139649520484396) (lf 15906250925) (lf 15906250925)) (node (lf 14966989007) (lf 693635709898276884) (lf 14966989007) (lf 14966989007)) (node (lf 16712114405) (lf 8707745989688981749780) (lf 16712114405) (lf 16712114405))) (node (node (lf 1216014783430647814) (lf 900806796221415454) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 516119) (lf 7084387479601361141788) (lf 516119) (lf 516119)) (node (lf 136353804877976) (lf 12617441340) (lf 136353804877976) (lf 136353804877976)) (node (lf 9335178535360133824700) (lf 130853695766576) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10268876937) (lf 1144013270727770164) (lf 10268876937) (lf 10268876937)) (node (lf 33538661785629) (lf 9150620983040286703660) (lf 33538661785629) (lf 33538661785629)) (node (lf 1585337444088922192) (lf 8190993954647226564616) (lf 1585337444088922192) (lf 1585337444088922192)) (node (lf 3293455) (lf 8781650092559614853200) (lf 3293455) (lf 3293455))) (node (node (lf 105563720745112) (lf 126456924258400) (lf 105563720745112) (lf 105563720745112)) (node (lf 565315) (lf 1135043453861691488) (lf 565315) (lf 565315)) (node (lf 15906480301) (lf 6493920524759159963662) (lf 15906480301) (lf 15906480301)) (lf 3359063))) (node (node (node (lf 7158066364012550996100) (lf 878288798956634136) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 131403384938639) (lf 12483035194) (lf 131403384938639) (lf 131403384938639)) (node (lf 1728595) (lf 1071938082557026324) (lf 1728595) (lf 1728595)) (node (lf 2039929) (lf 8781713109969049321492) (lf 2039929) (lf 2039929))) (node (node (lf 14161207443) (lf 1026927928699289640) (lf 14161207443) (lf 14161207443)) (node (lf 1515577) (lf 6641611585233067819048) (lf 1515577) (lf 1515577)) (node (lf 16846151899) (lf 1112511166905303108) (lf 16846151899) (lf 16846151899)) (node (lf 9445881521099733975230) (lf 8781532987974186729532) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 6862900449933387776138) (lf 963875882702389312) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 106115557138589) (lf 900815589428756526) (lf 106115557138589) (lf 106115557138589)) (node (lf 16443613413) (lf 6936669400828223897608) (lf 16443613413) (lf 16443613413)) (lf 3440927)) (node (node (lf 1026919682362589316) (lf 1135033563021803622) (lf 1026919682362589316) (lf 1026919682362589316)) (node (lf 8412670172895966150788) (lf 666607519627640840) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 140203773255855) (lf 8117360104038119899150) (lf 140203773255855) (lf 140203773255855)) (lf 3539301))) (node (node (node (lf 1543577607) (lf 1035911486507892760) (lf 1543577607) (lf 1543577607)) (node (lf 11879702701) (lf 138551887888456) (lf 11879702701) (lf 11879702701)) (node (lf 121510330785989) (lf 1112503467505221658) (lf 121510330785989) (lf 121510330785989)) (node (lf 17114816699) (lf 8191237158922709663770) (lf 17114816699) (lf 17114816699))) (node (node (lf 6641530511650192507012) (lf 1035935128222482476) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12416524441) (lf 1144006672785342504) (lf 12416524441) (lf 12416524441)) (node (lf 12839492374438441811996) (lf 15838666860) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 17249067257) (lf 130855037943876) (lf 17249067257) (lf 17249067257))) (node (node (lf 10537361557) (lf 109960491696200) (lf 10537361557) (lf 10537361557)) (node (lf 8523358271) (lf 7896044232040197341236) (lf 8523358271) (lf 8523358271)) (node (lf 8121000009) (lf 7231970428395444469768) (lf 8121000009) (lf 8121000009)) (lf 3359031)) (node (node (lf 3288670217) (lf 125354795368476) (lf 3288670217) (lf 3288670217)) (node (lf 876611) (lf 990866690986631176) (lf 876611) (lf 876611)) (node (lf 140753461969072) (lf 130851414065166) (lf 140753461969072) (lf 140753461969072)) (lf 3252619))) (node (node (node (lf 756688309476966532) (lf 878307490923020316) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1466531) (lf 6420223625954293252120) (lf 1466531) (lf 1466531)) (node (lf 1540295950055694358) (lf 936845484885434416) (lf 1540295950055694358) (lf 1540295950055694358)) (node (lf 139105067180253) (lf 9445723842328297963546) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 14429708439) (lf 1135002772938129454) (lf 14429708439) (lf 14429708439)) (node (lf 35738222026805) (lf 7379535393577343860780) (lf 35738222026805) (lf 35738222026805)) (node (lf 105785658228184424664121374) (lf 1071971072536854608) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3547567) (lf 130855843250256) (lf 3547567) (lf 3547567))) (node (node (lf 10671579279) (lf 1135023667417153620) (lf 10671579279) (lf 10671579279)) (node (lf 1581121) (lf 9150485886046581620800) (lf 1581121) (lf 1581121)) (node (lf 1126030764565946594) (lf 140746616209416) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 3293509)) (node (node (lf 1342130966160048162) (lf 125355600674856) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 1925259) (lf 846754799298174990) (lf 1925259) (lf 1925259)) (node (lf 2056419) (lf 8707556838504631844884) (lf 2056419) (lf 2056419)) (lf 13087473688)))) (node (node (node (node (lf 1335429) (lf 1597536) (lf 1335429) (lf 1335429)) (node (lf 1433647) (lf 11677728814) (lf 1433647) (lf 1433647)) (node (lf 14966972559) (lf 846758097833058324) (lf 14966972559) (lf 14966972559)) (node (lf 16980549845) (lf 120956211920916) (lf 16980549845) (lf 16980549845))) (node (node (lf 783713206178758790) (lf 1116979578335592478) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1515687) (lf 864776896805077020) (lf 1515687) (lf 1515687)) (node (lf 1794139) (lf 990895284127760444) (lf 1794139) (lf 1794139)) (node (lf 115457138711704186634747998) (lf 8707800048277673082928) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 1515673) (lf 954865384912748602) (lf 1515673) (lf 1515673)) (node (lf 95507501207548606221221916) (lf 7084360467899201519662) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 15772459235) (lf 5682263782215928414216) (lf 15772459235) (lf 15772459235)) (node (lf 3277077) (lf 8781713149551467921500) (lf 3277077) (lf 3277077))) (node (node (lf 12886196376) (lf 138551552344160) (lf 12886196376) (lf 12886196376)) (node (lf 1728707) (lf 9298276031209849946212) (lf 1728707) (lf 1728707)) (node (lf 1957999) (lf 7674512145478718750734) (lf 1957999) (lf 1957999)) (lf 3178845))) (node (node (node (lf 4630585349) (lf 878300893584719896) (lf 4630585349) (lf 4630585349)) (node (lf 1071953480082833550) (lf 138550948364346) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14698586323) (lf 792718200235491354) (lf 14698586323) (lf 14698586323)) (node (lf 17249018041) (lf 7674638252865355120666) (lf 17249018041) (lf 17249018041))) (node (node (lf 15944596496403) (lf 1144021519011135528) (lf 15944596496403) (lf 15944596496403)) (node (lf 8120639541) (lf 7822203205952626606120) (lf 8120639541) (lf 8120639541)) (node (lf 9224371956933029675162) (lf 1112519962998456388) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 70927023841401) (lf 122058407919676) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 8043618172539877081226) (lf 1026926277485690944) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 139101174472861) (lf 9298059828740921819182) (lf 139101174472861) (lf 139101174472861)) (node (lf 1892455) (lf 8117261021547782684680) (lf 1892455) (lf 1892455)) (lf 3309867)) (node (node (lf 6912548903) (lf 1135043458626453624) (lf 6912548903) (lf 6912548903)) (node (lf 4899512329) (lf 1112473779482869768) (lf 4899512329) (lf 4899512329)) (node (lf 16040960177) (lf 7231970431693979353102) (lf 16040960177) (lf 16040960177)) (lf 3244397))) (node (node (node (lf 11208302727) (lf 1135014318682636312) (lf 11208302727) (lf 11208302727)) (node (lf 106114751766697) (lf 14362083414) (lf 106114751766697) (lf 106114751766697)) (node (lf 16443482325) (lf 999883785980239898) (lf 16443482325) (lf 16443482325)) (node (lf 2072701) (lf 114359544709146) (lf 2072701) (lf 2072701))) (node (node (lf 7822230220957683957892) (lf 1135014320024813612) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1531963) (lf 9298275998224501112872) (lf 1531963) (lf 1531963)) (node (lf 1135028616763703500) (lf 15972884590) (lf 1135028616763703500) (lf 1135028616763703500)) (node (lf 141304224751809) (lf 8781587035567761784900) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 121506572230805) (lf 1035937878545055816) (lf 121506572230805) (lf 121506572230805)) (node (lf 8523341855) (lf 7379562419573154644020) (lf 8523341855) (lf 8523341855)) (node (lf 1621361843396968520) (lf 8781496930589865377800) (lf 1621361843396968520) (lf 1621361843396968520)) (lf 3309885)) (node (node (lf 97318121824393) (lf 92369580261406) (lf 97318121824393) (lf 97318121824393)) (node (lf 1679555) (lf 1112518859460280328) (lf 1679555) (lf 1679555)) (node (lf 1007699) (lf 8781587005880947834894) (lf 1007699) (lf 1007699)) (lf 3449251))) (node (node (node (lf 900812294652502150) (lf 107212853477404) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 93091568025198314593337364) (lf 7895918118056491204636) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1108007568553951382) (lf 1112510066051481648) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 141304224719037) (lf 9445804907121590779930) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 13745439023113) (lf 878307492533633076) (lf 13745439023113) (lf 13745439023113)) (node (lf 33539064504365) (lf 9150449846254446313516) (lf 33539064504365) (lf 33539064504365)) (node (lf 1144036915530088654) (lf 1071977664975962163) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3227913) (lf 130856648556636) (lf 3227913) (lf 3227913))) (node (node (lf 14966579351) (lf 117660831187030) (lf 14966579351) (lf 14966579351)) (node (lf 11806208975238779568176) (lf 9298185939426093072448) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1639378441399517284) (lf 9445669789237164769288) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3195211)) (node (node (lf 1417261) (lf 139649252048936) (lf 1417261) (lf 1417261)) (node (lf 15906513101) (lf 9529876494) (lf 15906513101) (lf 15906513101)) (node (lf 1859763) (lf 7674638249566820237332) (lf 1859763) (lf 1859763)) (lf 11275427880))))) (node (node (node (node (node (lf 548869) (lf 12080734260) (lf 548869) (lf 548869)) (node (lf 7315365933) (lf 109962706092076) (lf 7315365933) (lf 7315365933)) (node (lf 1695823) (lf 936847138313863182) (lf 1695823) (lf 1695823)) (node (lf 8121131061) (lf 103364025614356) (lf 8121131061) (lf 8121131061))) (node (node (lf 17985536004) (lf 756691608145297438) (lf 17985536004) (lf 17985536004)) (node (lf 16443187381) (lf 6862963500321660567580) (lf 16443187381) (lf 16443187381)) (node (lf 14430052505) (lf 1062946277069520944) (lf 14430052505) (lf 14430052505)) (node (lf 139104664527037) (lf 8191237171017337569328) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10268893333) (lf 98965375418420) (lf 10268893333) (lf 10268893333)) (node (lf 68723570860061) (lf 9150485875051465343020) (lf 68723570860061) (lf 68723570860061)) (node (lf 9371950412022486253726) (lf 1153052358504087662) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3260685) (lf 130857722298476) (lf 3260685) (lf 3260685))) (node (node (lf 105014032031887) (lf 1135024763170685014) (lf 105014032031887) (lf 105014032031887)) (node (lf 12953559225) (lf 8486529204579442917448) (lf 12953559225) (lf 12953559225)) (node (lf 15906726117) (lf 8707863076682223829000) (lf 15906726117) (lf 15906726117)) (lf 3178833))) (node (node (node (lf 1597575) (lf 16644137080) (lf 1597575) (lf 1597575)) (node (lf 61026184060967) (lf 109963242962996) (lf 61026184060967) (lf 61026184060967)) (node (lf 1513262256791076936) (lf 12013699092) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 1040503) (lf 8117504222524730900500) (lf 1040503) (lf 1040503))) (node (node (lf 1204243) (lf 878296496611885096) (lf 1204243) (lf 1204243)) (node (lf 1466519) (lf 963856088607408156) (lf 1466519) (lf 1466519)) (node (lf 6107586587) (lf 13153894451) (lf 6107586587) (lf 6107586587)) (node (lf 141304358887615) (lf 8707863098672456384560) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 50031738724379) (lf 1135009370007896122) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115557187765) (lf 7084387489496965791790) (lf 106115557187765) (lf 106115557187765)) (node (lf 7315693637) (lf 7674512142180183867400) (lf 7315693637) (lf 7315693637)) (lf 3490073)) (node (node (lf 12148088995) (lf 1117018065000661092) (lf 12148088995) (lf 12148088995)) (node (lf 11953868501719538221060) (lf 2023475) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 17114718443) (lf 7231817309306648477710) (lf 17114718443) (lf 17114718443)) (lf 3277151))) (node (node (node (lf 1122437) (lf 954846693215076376) (lf 1122437) (lf 1122437)) (node (lf 26941189365801) (lf 138551351017536) (lf 26941189365801) (lf 26941189365801)) (node (lf 1744981) (lf 882803943590625306) (lf 1744981) (lf 1744981)) (node (lf 8523833403) (lf 8117414153830718210074) (lf 8523833403) (lf 8523833403))) (node (node (lf 46732801187861) (lf 954857688331354156) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953526453) (lf 9297942731852075089960) (lf 12953526453) (lf 12953526453)) (node (lf 53332555767837) (lf 14765416540) (lf 53332555767837) (lf 53332555767837)) (node (lf 70927023611969) (lf 8781641074365243818044) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 4093878299) (lf 1116999922857476160) (lf 4093878299) (lf 4093878299)) (node (lf 9298023808194401697948) (lf 9150611976940543574062) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 135255904018598) (lf 7231916385199915925512) (lf 135255904018598) (lf 135255904018598)) (lf 3309873)) (node (node (lf 11745419399) (lf 138548666662936) (lf 11745419399) (lf 11745419399)) (node (lf 13490495625) (lf 882803942382665736) (lf 13490495625) (lf 13490495625)) (node (lf 17248919729) (lf 8707745986390446866446) (lf 17248919729) (lf 17248919729)) (lf 3285391))) (node (node (node (lf 9740061028098481635332) (lf 774704902311346204) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1466419) (lf 16912449632) (lf 1466419) (lf 1466419)) (node (lf 134705007206597) (lf 1071955127940530202) (lf 134705007206597) (lf 134705007206597)) (node (lf 68727329366109) (lf 140747824168986) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 2080563219) (lf 954858787842981934) (lf 2080563219) (lf 2080563219)) (node (lf 138001394393243) (lf 8486285994806401679404) (lf 138001394393243) (lf 138001394393243)) (node (lf 1135028616360984732) (lf 990906279244038224) (lf 1135028616360984732) (lf 1135028616360984732)) (node (lf 3195139) (lf 9445723865418042146884) (lf 3195139) (lf 3195139))) (node (node (lf 121508719730837) (lf 1144024269602144328) (lf 121508719730837) (lf 121508719730837)) (node (lf 12819325103) (lf 864793389479493690) (lf 12819325103) (lf 12819325103)) (node (lf 8255299691) (lf 8781532959386884407304) (lf 8255299691) (lf 8255299691)) (lf 3440961)) (node (node (lf 828759099802173576) (lf 94569274638376) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1794255) (lf 666610813599121422) (lf 1794255) (lf 1794255)) (node (lf 2007267) (lf 9445732842930482954254) (lf 2007267) (lf 2007267)) (lf 3416479)))) (node (node (node (node (lf 286739) (lf 13087801408) (lf 286739) (lf 286739)) (node (lf 7315267629) (lf 126455380754476) (lf 7315267629) (lf 7315267629)) (node (lf 7449862223) (lf 1062947927880466446) (lf 7449862223) (lf 7449862223)) (node (lf 7852564533) (lf 7674728321559367811092) (lf 7852564533) (lf 7852564533))) (node (node (lf 43433863667727) (lf 878300893987373086) (lf 43433863667727) (lf 43433863667727)) (node (lf 9002857885867424759956) (lf 6862999529118679597084) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16711852185) (lf 1112496872717058108) (lf 16711852185) (lf 16711852185)) (node (lf 9445872513900345131196) (lf 120958090969136) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 12416393365) (lf 1116991672963498036) (lf 12416393365) (lf 12416393365)) (node (lf 35738221912093) (lf 1144008871808598060) (lf 35738221912093) (lf 35738221912093)) (node (lf 70925010313297) (lf 7231763262812585050120) (lf 70925010313297) (lf 70925010313297)) (node (lf 3211535) (lf 8707854109065387671632) (lf 3211535) (lf 3211535))) (node (node (lf 12953313437) (lf 125353654517856) (lf 12953313437) (lf 12953313437)) (node (lf 17248559289) (lf 9150620998433449492552) (lf 17248559289) (lf 17248559289)) (node (lf 15906676909) (lf 9445795890026731372552) (lf 15906676909) (lf 15906676909)) (lf 3342673))) (node (node (node (lf 1335443) (lf 17046790270) (lf 1335443) (lf 1335443)) (node (lf 97318524477583) (lf 139650057355316) (lf 97318524477583) (lf 97318524477583)) (node (lf 184724396580936) (lf 990890334245060628) (lf 184724396580936) (lf 184724396580936)) (node (lf 2089207) (lf 9445669795834234535956) (lf 2089207) (lf 2089207))) (node (node (lf 10403094675) (lf 878307491728326696) (lf 10403094675) (lf 10403094675)) (node (lf 1368215) (lf 9372062967922403770396) (lf 1368215) (lf 1368215)) (node (lf 16846135515) (lf 936856486645727300) (lf 16846135515) (lf 16846135515)) (node (lf 140203773386943) (lf 8117450201319434911804) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10404369013426366930962) (lf 900827140743299136) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 139100906021037) (lf 8412580084404233699374) (lf 139100906021037) (lf 139100906021037)) (node (lf 15906676963) (lf 8781316786604770230280) (lf 15906676963) (lf 15906676963)) (lf 3293467)) (node (node (lf 810742502202294404) (lf 1144039662764933220) (lf 810742502202294404) (lf 810742502202294404)) (node (lf 7822338331541218279556) (lf 1112467182413004808) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 17114718415) (lf 7231916388498450808846) (lf 17114718415) (lf 17114718415)) (lf 3440993))) (node (node (node (lf 1613957) (lf 83572212629528) (lf 1613957) (lf 1613957)) (node (lf 1369121227842879528) (lf 125357748158536) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 14832804051) (lf 16577151002) (lf 14832804051) (lf 14832804051)) (node (lf 16980598971) (lf 107762474844186) (lf 16980598971) (lf 16980598971))) (node (node (lf 117108525703317) (lf 107213927219244) (lf 117108525703317) (lf 117108525703317)) (node (lf 12953526441) (lf 8486403086197690269736) (lf 12953526441) (lf 12953526441)) (node (lf 12839366271999406669852) (lf 16577708126) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 70926620958785) (lf 120959433146436) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 6241361941) (lf 1144021520621748288) (lf 6241361941) (lf 6241361941)) (node (lf 4362592315) (lf 9298194936729743179822) (lf 4362592315) (lf 4362592315)) (node (lf 8121016393) (lf 8191147077034557440008) (lf 8121016393) (lf 8121016393)) (lf 3424565)) (node (node (lf 1384489) (lf 102265050841116) (lf 1384489) (lf 1384489)) (node (lf 745551) (lf 936823494652878856) (lf 745551) (lf 745551)) (node (lf 140753462198448) (lf 120955809267726) (lf 140753462198448) (lf 140753462198448)) (lf 3359091))) (node (node (node (lf 9740205152083657170948) (lf 878300893853155356) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 417811) (lf 138555109113976) (lf 417811) (lf 417811)) (node (lf 1761367) (lf 11811577904) (lf 1761367) (lf 1761367)) (node (lf 114852675792889672658288700) (lf 8781587012478017601562) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10671546515) (lf 107214061436974) (lf 10671546515) (lf 10671546515)) (node (lf 1126003273486450842) (lf 7084360466799689891884) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 69825498701855) (lf 1112511167710609488) (lf 69825498701855) (lf 69825498701855)) (node (lf 3416479) (lf 120960238452816) (lf 3416479) (lf 3416479))) (node (node (lf 52228882915343) (lf 1035944471856726100) (lf 52228882915343) (lf 52228882915343)) (node (lf 17114325167) (lf 9298059835337991585850) (lf 17114325167) (lf 17114325167)) (node (lf 16846266603) (lf 122054918258696) (lf 16846266603) (lf 16846266603)) (lf 3195205)) (node (node (lf 7181131821) (lf 109962437656616) (lf 7181131821) (lf 7181131821)) (node (lf 1925315) (lf 1112473779885522958) (lf 1925315) (lf 1925315)) (node (lf 2023651) (lf 84672327663636) (lf 2023651) (lf 2023651)) (lf 3383707)))) (node (node (node (node (lf 1106053) (lf 14228676692) (lf 1106053) (lf 1106053)) (node (lf 130304812916909) (lf 98967723868206) (lf 130304812916909) (lf 130304812916909)) (node (lf 16040730831) (lf 806229005626982420) (lf 16040730831) (lf 16040730831)) (node (lf 16712114389) (lf 8781532965983954173972) (lf 16712114389) (lf 16712114389))) (node (node (lf 1216014783430770703) (lf 954849991749959710) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 93696104730989123072213014) (lf 7379535384781250838556) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1117010369560772760) (lf 16577429564) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 9445872510601273245884) (lf 140749300564016) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 12416393365) (lf 1144021519816441908) (lf 12416393365) (lf 12416393365)) (node (lf 68723570810925) (lf 9298276000423524368428) (lf 68723570810925) (lf 68723570810925)) (node (lf 1585337444088905808) (lf 8707502788712033533960) (lf 1585337444088905808) (lf 1585337444088905808)) (node (lf 3326223) (lf 9445732879214366670928) (lf 3326223) (lf 3326223))) (node (node (lf 10604478616) (lf 136348770959456) (lf 10604478616) (lf 10604478616)) (node (lf 680003) (lf 1144050653250650208) (lf 680003) (lf 680003)) (node (lf 139104127590573) (lf 6936642382528994508814) (lf 139104127590573) (lf 139104127590573)) (lf 3408215))) (node (node (node (lf 1089541) (lf 878296495538143256) (lf 1089541) (lf 1089541)) (node (lf 131404458745999) (lf 125356808634426) (lf 131404458745999) (lf 131404458745999)) (node (lf 5839167571) (lf 1071955127537877012) (lf 5839167571) (lf 5839167571)) (node (lf 13872528070710259515448) (lf 6936768489915630878746) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 14161240211) (lf 1116999921246863400) (lf 14161240211) (lf 14161240211)) (node (lf 4362543157) (lf 6862972514117985091624) (lf 4362543157) (lf 4362543157)) (node (lf 14967070875) (lf 1062957276212330564) (lf 14967070875) (lf 14967070875)) (node (lf 9445881518900173848766) (lf 9445615774628938547260) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 8043492070650799079562) (lf 963877535526600768) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 139101174472885) (lf 8412616113201252728878) (lf 139101174472885) (lf 139101174472885)) (node (lf 15906676933) (lf 7231817306008113594376) (lf 15906676933) (lf 15906676933)) (lf 3162411)) (node (node (lf 1026919682631024772) (lf 1144040758518464614) (lf 1026919682631024772) (lf 1026919682631024772)) (node (lf 1646665) (lf 1112470480947937288) (lf 1646665) (lf 1646665)) (node (lf 9372022478413690945710) (lf 8191147080333092323342) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 3309929))) (node (node (node (lf 2617319431) (lf 1035935126880305176) (lf 2617319431) (lf 2617319431)) (node (lf 106114751783081) (lf 139651399532616) (lf 106114751783081) (lf 106114751783081)) (node (lf 121510330785941) (lf 990876586591281178) (lf 121510330785941) (lf 121510330785941)) (node (lf 16846250171) (lf 8707745992987516633114) (lf 16846250171) (lf 16846250171))) (node (node (lf 7822122132367603810436) (lf 1116987274916986924) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16711622825) (lf 8486529186987256873000) (lf 16711622825) (lf 16711622825)) (node (lf 121510733455517) (lf 16577822828) (lf 121510733455517) (lf 121510733455517)) (node (lf 141304358969537) (lf 140750642741316) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 12684861595) (lf 109964249792584) (lf 12684861595) (lf 12684861595)) (node (lf 8523341883) (lf 837768493180338228) (lf 8523341883) (lf 8523341883)) (node (lf 8120999977) (lf 103363220307976) (lf 8120999977) (lf 8120999977)) (lf 3424567)) (node (node (lf 3825541129) (lf 136349911810076) (lf 3825541129) (lf 3825541129)) (node (lf 876635) (lf 990890333439754248) (lf 876635) (lf 876635)) (node (lf 140753327751344) (lf 140747018862606) (lf 140753327751344) (lf 140753327751344)) (lf 3375481))) (node (node (node (lf 900803497552822404) (lf 954870333855924252) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1466515) (lf 9297933715856727310360) (lf 1466515) (lf 1466515)) (node (lf 14967038163) (lf 936847140595564592) (lf 14967038163) (lf 14967038163)) (node (lf 139105067180221) (lf 8707863086577828479002) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 14429642887) (lf 1144009972192886830) (lf 14429642887) (lf 14429642887)) (node (lf 35738222026797) (lf 9297996777246626889772) (lf 35738222026797) (lf 35738222026797)) (node (lf 140202699612375) (lf 1112519963803762768) (lf 140202699612375) (lf 140202699612375)) (node (lf 3383707) (lf 140751448047696) (lf 3383707) (lf 3383707))) (node (node (lf 12819095707) (lf 1144030862913814612) (lf 12819095707) (lf 12819095707)) (node (lf 35738356260913) (lf 9298059838636526469184) (lf 35738356260913) (lf 35738356260913)) (node (lf 1941613) (lf 8117504215927661133832) (lf 1941613) (lf 1941613)) (lf 3342661)) (node (node (lf 1342130966965370924) (lf 126455112319016) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 8634058124478226382986) (lf 846775145766289422) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 2056403) (lf 6936768486617095995412) (lf 2056403) (lf 2056403)) (lf 10470121500)))) (node (node (node (node (lf 1597573) (lf 15301959780) (lf 1597573) (lf 1597573)) (node (lf 4228259887) (lf 136351119769646) (lf 4228259887) (lf 4228259887)) (node (lf 16040714383) (lf 846775146168942612) (lf 16040714383) (lf 16040714383)) (node (lf 16980549813) (lf 122055723565076) (lf 16980549813) (lf 16980549813))) (node (node (lf 927828394254614662) (lf 1116999920575774750) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1515671) (lf 9150449837458353291292) (lf 1515671) (lf 1515671)) (node (lf 6376104027) (lf 999902477677985843) (lf 6376104027) (lf 6376104027)) (node (lf 115457138711704186634747966) (lf 8781587024572645507120) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 12416393353) (lf 963872584167505978) (lf 12416393353) (lf 12416393353)) (node (lf 95509714830349899919687724) (lf 7379508373079091216430) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 15504007331) (lf 6493920521460625080328) (lf 15504007331) (lf 15504007331)) (node (lf 3375385) (lf 8781713150650979549278) (lf 3375385) (lf 3375385))) (node (node (lf 12886179992) (lf 139647305891936) (lf 12886179992) (lf 12886179992)) (node (lf 1859779) (lf 135799215906830) (lf 1859779) (lf 1859779)) (node (lf 69826438291503) (lf 8191020979543525720078) (lf 69826438291503) (lf 69826438291503)) (lf 3195229))) (node (node (node (lf 172037) (lf 878304192119652376) (lf 172037) (lf 172037)) (node (lf 1071961176731410574) (lf 139650460008506) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14295916691) (lf 1112485875318915098) (lf 14295916691) (lf 14295916691)) (node (lf 1153058410315284664) (lf 8707655920994969059354) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 46731190509587) (lf 810742500255236140) (lf 46731190509587) (lf 46731190509587)) (node (lf 4362543129) (lf 783718700582027304) (lf 4362543129) (lf 4362543129)) (node (lf 1810525) (lf 13959299123) (lf 1810525) (lf 1810525)) (node (lf 70927023841377) (lf 129754989428796) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 1286173) (lf 1026927930309902400) (lf 1286173) (lf 1286173)) (node (lf 139100905971869) (lf 9371846805035894243374) (lf 139100905971869) (lf 139100905971869)) (node (lf 131407143526567) (lf 8191047997842755108872) (lf 131407143526567) (lf 131407143526567)) (lf 3326251)) (node (node (lf 11745435815) (lf 1144050654123114616) (lf 11745435815) (lf 11745435815)) (node (lf 5436416009) (lf 806241099449761800) (lf 5436416009) (lf 5436416009)) (node (lf 17248936145) (lf 103363622961166) (lf 17248936145) (lf 17248936145)) (lf 3260781))) (node (node (node (lf 10134610055) (lf 1143997877564981272) (lf 10134610055) (lf 10134610055)) (node (lf 11879686313) (lf 139652339056726) (lf 11879686313) (lf 11879686313)) (node (lf 14832803989) (lf 1112511164086730778) (lf 14832803989) (lf 14832803989)) (node (lf 68727732019293) (lf 120956614574106) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 7822230220957885309060) (lf 1144008872681259052) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 4094124059) (lf 9372062974519473537064) (lf 4094124059) (lf 4094124059)) (node (lf 995415378645057692) (lf 16577839214) (lf 995415378645057692) (lf 995415378645057692)) (node (lf 17249050817) (lf 9445669822222513602628) (lf 17249050817) (lf 17249050817))) (node (node (lf 121508719730843) (lf 1117002671837872200) (lf 121508719730843) (lf 121508719730843)) (node (lf 12953575611) (lf 8412580087702768582708) (lf 12953575611) (lf 12953575611)) (node (lf 1621361843396739112) (lf 107761266884616) (lf 1621361843396739112) (lf 1621361843396739112)) (lf 3326269)) (node (node (lf 12416589993) (lf 117658348077086) (lf 12416589993) (lf 12416589993)) (node (lf 1794253) (lf 1071955126732570632) (lf 1794253) (lf 1794253)) (node (lf 1007667) (lf 8191345238716696985614) (lf 1007667) (lf 1007667)) (lf 3506553))) (node (node (node (lf 900812294652502148) (lf 1116978478823964700) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 11363716797751741530132) (lf 711654509474201628) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 14430150857) (lf 999895880608145456) (lf 14430150857) (lf 14430150857)) (node (lf 141304224653533) (lf 103365904662576) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 31337759285257) (lf 900818890849321012) (lf 31337759285257) (lf 31337759285257)) (node (lf 33539064504349) (lf 9298023798844391161900) (lf 33539064504349) (lf 33539064504349)) (node (lf 1004422578034032798) (lf 1071977669606621276) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3326217) (lf 140752253354076) (lf 3326217) (lf 3326217))) (node (node (lf 12819095695) (lf 1026938375871692886) (lf 12819095695) (lf 12819095695)) (node (lf 11806492703664705601592) (lf 9298194946625347829824) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1639370194860933164) (lf 8191345235418162102280) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 3244363)) (node (node (lf 4094042157) (lf 95669054717996) (lf 4094042157) (lf 4094042157)) (node (lf 14832738501) (lf 12013649934) (lf 14832738501) (lf 14832738501)) (node (lf 9224480056518695862450) (lf 8117360107336654782484) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 13087604776))))))
set_option maxRecDepth 524288 in
private def p31664 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x314081871f0e421bdc37787950e9a1e44794827d089a0bcc17a850b05d2248244ac62b126224e442084370c22031407281030e3e1c8437b86ef0f2a1e44794850b0899215614e82790c5a00ac00c889703692116446872084970a7414d86b30bea150a032c2d905a60a7414d82990de218ac31687fd108a0394125855300ca250444b855912790196032829d10aa225444b89930d8e26da44bc51b0a8922562ac89ad0d8e263a42ac29d05360a6415c8269010621544c986cd020a26cc38f86490dee0bc43598755124616c41a788f103760a5a42ac5ab0a8d092e15c8269010624b44aa86cd0d8e25844b2864905e21acc48d85ab0b620d3c17a895b11ca06f412582971eee0df2422c84110b6213c42286c710be192435985ab0aa62152446c7e70e99212e32a86b4908f06f40dd896f1f36239a41dc2b904d2074c7a1827e8e471bdc3aa82968de318b4471863f0de20a5414982cd05b20b4c15a829b0ffa1c8c245848512d2240c49a884b12f61844062891f0d9a1b1c17a8987131609f4324874d0d661bbc2d88765108d1c8e31688e30c7e1bc416c82d305361ff4010801900f61c8c240893512f6254c36686c7130e262c32486b30b56154c4c047238c5a18fc16682d90052006406d8723120e25ac427889712a91c8e316863f05b2124c16682d3053e0a6c04180810e46225447d883b0d8e038c48a8f8b1119225600c80290c5a18fc16682d901b60b4c44a8931108224b444bc0c51f45225600c80290c5a18fc16682d901b60a7c14d808301021b1c44d80e3112a225c7c5897691370b647d285531089225607180c5112a3e8c4b248958c921acc35a84fb112a154c2d5889a8e4700a400c80db07e60f8c041808110b6137407188eb12520314391894911421b1c0c584fb13851c8e36684c50e4624b2494c9730d9a24c2475c9110d9a23ea471c02b0c3200643a5c61503691c8e0328d288de700ac01086b30d6a16c42d584791f1d1bc631687fd05360ad416982d90e961bcc245848112a624d4425891f12f601941a782f50d9a1b1c4c3898b020a192439186b30de216c43b3884791c623aa379c7fd0e960b6416982b505360a6431680830de6211c4b48931090a25444b580650d9a1b1c4b98977020a192439182f10d661bc448e85b10ece0d3c17a88e711c7092c1be474b859a0b6416982b505360a643168083107623ec481848511fe241c03286cd0d8e244448a81050c921c7c17886b30dee23e42d885ab0eaa09ac1a788e3121a06ec31482968de700a400c82cd05b2036c16987fd004218443a586291f4a0314379848500f63e1c5da46f384d20ad449a86f3123d1d463a686ef0e4204023a5c2d3053a0a6c3fe80811f2224a449a891f0e9606ec3a888ea92531ff47c88019059a18ec16983e3005a00ac24283af125224b42ac893d0a363ea629d8fa78b1e06ba494c7fd1f220a7431689291f4317d42a24f9d8d9a1b1c393864f13853e467ce802900320b3416c80db053e0a6c04180811f42062c7c8492985360a6404182f10ffa3e747d280c50c220ad414e80811f4e1c9c490874b037623b43a8c5ad04851c9e13486c712521bce08082f50e4e09f437987509f4f0a6c14c8019059a18ec316802b0d6a11dc2ff851b03693e9616c82d3053618b442088551f3f213c42d86c710be19242d586b29f3b06f47ce874b1f3e247e14d82990106247c17886550c9e262c36089869f23008400c88551302226c062848500f6256c0328f909f4300a400c82cd05b2036c0108fa110aa2604062848500f6256c7d1c0651a493e860de8f9d0e963e7c14d829907e60fac041891f05e2195427e4f9f85360a6404184850aa6255448d86c705e219544b24f9d85a624d4242855312591d2e3088269056a0d3c17a82970eaa1bdc3a5827a9e83040414b8f410e3d3e6e0e485ad0a8d3e66309863e9f2f0d943248f930d6923de47b88df03d624a27cac5f905653e4e1f983eb032213fa7c8c08301023424695816f1a393e3e0e682b29f1b1bcc3934f8b89f6062a7c4c2730c5e19542ff485b909e216c366884093771b344dd4f8780ca20427c2c2090aca16027c1c7ef0f2908fe32486b2847b08f4154823e9f0304447bfc163033d1c763e3871c9efb12c409b46978d2e17943494f7b84e6193c17742e984e60ba27bcc2971eef3d043b14f758c62071428f85429ee7058c23484de9ee304fc0a781491b3636a40bc87b7815e04da310c6210a751bb637687b68f7b1ef43b8c7d50ee13dbe16781e71edb0aa41c944758c5611d23abc7dd0ead3dae4df89970d8e25127b4c2cf05aa06727b3c1c10a8d234e04080a0914b234c2a888a49ecb021c7b1c24f1ec31c0c3f187429ebf1f8439b4f5d83aa093a7adc3950a4e00f41d446eb810e1c14375877107513d66293857e9eaf02242688f558e0e3d4e3e387a09ea31bb439e4f4f8ad60fda7a6c4b30bfd1ce63f187389e9708ac04a4f319e621ce27a4c4b707ed3d1e2b4822303e93d162b2857e9e870a5c3a58f418fde1d5279fc1e100f13cf639b87e10e013cee1e881f49e731c0479bc7e10e19042608482b29e6b1f843944f338e563cc63f1870e9e5f1f043d487089e5b10640504f2b87c20fa421947b18f661ec2794c43708e13c9e31881c105653c9620f80a49e470adc134830904f52e46314862b1721) (ReplayFast.packedGroup 6 0x194478883b06ca239c317802b0042073445086b30bea15023a9c3650c5e0b4408587531f261ad435b85f911420aca3a9c3e3005a00642418487075d1bce31783f307d617942f586b50de613fa349c36b0d251bd637a875284fb09a413e48898c5e192435848658ab620423c8c7e70f21217e1388337058e187c14748558c62225a3fec7ef0fad1a4e04182730caa0bc216cc81b10aa0194361869305b21ff447688df0676236a2cbc5930d2d0b6603286c910561a4c1b2862f0c921acc42a859700ca18d42d582d9092a1874348833b11490b6634983650c5e192435985ab10aa165c03282d910ca217c30e869106762002432c3650c5e09c416386f290bf00a400c80db10be1a5c2c988a490bf020c42f832b0676231c43288c1111222fc456c0c7098e048c6f9469380ca1b3c36188550b2e18d441d88c5129a164c32486930d1a0d0430e849505b2066242ac06510aa23fc45688b9929a1b3c4cf48ad80ca215445688f511651d9e3b387db8fba1f6a456c065107619243678895915a18bc2a88557128224f442dc5ab0a36150c15486b290ab165c0328855112a23c442d8327117123d631785510aae264c4c785ab0a36150244cc0e501c625ec16c889891e323b44cf86bd133523b636486c3138522e645c86c9124e239c0f588f491cf020412d88e691730204490838903d6239c47648a1805600842d585b103992256032859710aa07f40158019066e06ba42ac1fd0056006440d86c9112a215445c489590361b24361889506ca20ac31786970c92162c35985ab0aa2155c4d1489583fa00ac00c89c310ab228434b484783d623b22cbc3f307c6215426f81630b2d1ff6361826111bd165e032863510aa12541f183f309ba137c423885f0ffa2004130821b0d0a226c2cb47fd91fe1ff44cf82d903391ff601580190ffa187c30d81b490bf0cf41a08894908f019442a88470d86206a423c3e307e61374423881b03fa00ac00c86cf10be179432488f11299217e0fe802b0032217c450c58b0365217e347861f10b707f40158019035d2156032845f08b61174450816510aa19e447d819911fe217c36788ad129a18bc1b886b30b56216a42fc06511fe22cc4cf862f06e21acc2d5885e91ff1b0c362893891f700ac00c8337067606ba473c5b1047922860158019114207f447388f1913606ba475c6490d1d239e041883b09b63dec0cc88eb1272239c362899f0c5e19241b8868f0b7a1aca475c6c30d9e253445686490d1e162c2ab893c91cf020c459893910f6248412682f71bee050471b48a190360fcc1f186c90d861ff444d88a1027e138c47382611001239e015801911b6192434781af0b2f00ac00c85970369236e47288de9143228446d489b84e20b1c14747fd91361ff246dc8db09b62194472c5930435236e015801911b6086c471c58f0369228645084db04c2236a450c26110c9226e36186cf129a231432485930d1d225646286cf1195217e2a8899290b715444a0485587e60f8c271883b10820cd43a5484191661b2445c483b8ffa266c36589388ffb1b2436789488e9715442ab87fd0d92263c3a589928ffb26a44d9874b8a361d2a3aac62f1f2d1d2e01580191f511c9e30d858b0a7617d434642d986e20b62378cdeb02923822237c61f0d21111608880d685c3046c03a42d98106020407a8f8a80cb209c3fe862d00ca06f416c848b0c2e23fc31f8907053a0b4c2a988fb121a1b1c2a385ab12290b660de80650de218b43fe890705b2185431f82d311f623ac36389150b16192434688470d1d0b660de890708de00b401483f3088a18b41fa802b12160b6431f829905360b4c47d88eb0d8e245432485ff0d6616ac29042d98c5a179430988eb12221afc48a83650d6616ac2a6890c857318b430a8897053a18fa0dec62d0c320b3431f40658c5a00ac00c827900ca1d2c31f4103818a0402032c7fd057209e4378862b0c5a00a400c829905360b4c31d82d900ca122c06d8103037a24c449c88410c220314072872712321d544a682e10c921ad42748f290def1e5437b87cf8e3e0402170c9310c2224e41f983e3010613744a484c51be60b8441d47558c560d5c41d472781060bc4327865512921afc4a641bd88de00b401483f3088a0a6c14c862b10aa03940de896b0c2203143aa85f50e4e24843278f8913361b044cf47278c2218ac393475581060bc44908727869e20ea125c6f70f9e17820dec0e5053a0a6c14c82b90c5611bc04186c7037a3e84178872712ee16ac125472781ca18ac30880c502021c9c38f86b50dee13a43ca8f28837b1b1c016802907e6111415c885b0bea1d5430880c5037a3e247ce4755925219244bb41bd8d9a0ae41348611018a0404393871f0c921bdc4d989270eaa06f444d485b805a00a41f9844507ea020c01582f10bfe1484366885b124e24a41a78611018a20ea42dc85b0b161a3a42dc8470b161a32423c3f307c6211a42ac02d00520fcc22283f507c600ac42d884f1f3e217a081c6f108de00b401483f300ca122c22282d90c760b4c14c87fd057218b41fa83e30056215444a810310b6213c42fc6c710be19242ff85210b161a34347884782ca137a081c29b05320ae4134862b01060394081896b108e24a4363810512ee1c7c32486f705e21d5448e889b869e0a5a081c0e504d218ac04184370c22)) (q (ReplayFast.packedGroup 6 0x7da3dbc3df07c6198c2c087c10f521c24044813f028e053472f87b71c39240e053840d1b82375c1ff850f1b9d029e483840d07a2029c48183ff126a24e449e8dd31246373a49ec3ff126a24e420583df07b624f44988efc927b102c1e883df07b6060428186a512463c1a49cc40b081a0f7c1ed8ec1126236fa49ac425081610341e8893507be0f8c1ed8939127a250409f814f0292060428186a51c461edc732494187be0f6c044893104123c1a49ec3df07c6374c7b88209011124e638487a90f820f7c1ed89391e0e37541c5818109fe08242bf852307ba0f8c1ed809f033a005c2438483076524e61ef83db0d4a140c49c81811ba524e610483df07b61a9427e87090f521f042c0865d098a0e2c37184850902292a49ac3ff081610341ef83db1dfa24c46e749039206029a396c7c70e591bce04487010fc21ca416f812c81cf04b409780e70de605c2498c181124f1a9428146738ce619f42ff4919847216da44ec7b90f821f843d487290e122272488c919010d029e4838409084a102c20683d1079e244449380a6925b044423180d6924f01441ff8ccf1e0237447818ef9199a0164030805f0412249c4918d6f071e022475e80390e061f8c37d806b039e075474882331253084c13240a787fe3c046e88ef90412249c49180a71d79248e3348922924f04fc0a781491c3e39840888463015e013406b40a781121c043f08729124a05ac0ba804f1cc2029c095492587c60f6c04f40a7814e02a470f811108c6058406b49238422054c490c581123f3cbc04447a38a0a1e8a1c7c385071e0aca48ec27704ea00d248dc08512333cbc2c04915807207547b2491188123b4231cc6390bfd243e2d886e2921b0b7c5014907920e100c2008ecf0a1e3b5a483c4010812241c768490b8f521d1a483c401120710341ef83db12061a9428181811b81240e2058ed490f7010443d48ff809a0ffc23483ae91f705ec0bf82b291f300fc0458f2f0afd14163d487c08a0314141f385008b4f16bc2d383f6909718bc1b5884a8d6b18bc35a48f780920f1c1d942cb85ae079a066c271019a0b2c14748f580d21c3638687e10df123c6088819e915722ac41d89bb132d1e163c283d891db1dbc3c448e78082021c46fc42911b71c2c3b0878e91af0d941c948cb85120352463c08711831c1445fc06b0dfb1f5437e47fd904e1b2440d47ed8ffa1fb245cc7e30f75034e35d80d29167126424986d51163185c42348ad8fde1fb2455c83b128922a6252816f02552296054812a914321b4043489d810a000c095476f8fc61dba44cc7bd0751225e34584e2912b04ac443cf350e0121ee0428871874e21b638587610eed213e0b284e2900f3ce404947698ed21dac3f547ad822a01da3a7c7dd0e9d1d4e062827c8ea30db411c474d829237b20e6c649039a222239ac1c10a890df63b2837c888b00a400c84448c7f0d8431f46ef8ea209f231fc1bf04ae08e2010c0210032144608d807687d718b47cc40d381a6019401580190ea6098c19d833707d61cd42e743eb81a61d4c19b833b0056006439a80d30ea60cdc19e833b0656019413182cf0c7e0bcc1fa83f307d60f8c01580190bae108c1c0888703ce06dc15881bf0382186c2db86490d6a1a3427484bf09be225424686ef10e223e413485108ddf09ac43688070a230af4303827b0e9a1bbc39087ad0a22213c44c80c1020121b643d886d0a220af4303827b111a1eb244ac3eb07c610ca443c3eb07c621fe1e4843290cb046c0cc47538ea618fa42dc3c903cd20be22785fe8c7f01943ca882682470dbc2d881bf0485034e31f81bd00ca18fc13882c90c3e0a3c1f983e301a6192442d869081a718fc03282710592187c0d4828f01063dec1f983eb05b2098c1c9811105560ab41b183610a06048c069816310ca17dc348412387d60fcc28188f710fe048c361882e90ff249436189208247020c46b8997113a21fc181812290cb11f424a485b88be20360b184de8c7f019431f87958c5a0b5c7cc475585520a6c0f3463f8c7e01943a588270ea7206c367880c8e970b3c1b28263072518fe31f80650056006416c82630ea6064c24d8f6f07921d2c2eb475387e60f8c26f875285b30b647b5463f8c7e136c3a9463f8c3a020c7bd80650eaa1e54413862f0c7d1e5603287951ed6211e316863f85ae18fa3cac065059e1e54420c62d0c7d1e5616783f307d6020c4cb8925121e21fc4df82ff04c60e4c1b1889d0a06048e27781231c911d5e08880d48eab1d543a9c7530d2d1d56032861d0eae0b3c0418f7b0eaa192433a87951242098c1c9821b06c220be42388ca8f2b0b3c36182630726086c1b088f68eab18743aa475785b219243aac68f0ea700ac00c874b8b16164c0db47358b1606da068c0d109bd0b463fe8794839b16f43464065839a019416882d90c921cd4459862f0aa2155c4c9885b131d1cd603286cf05a2073416c864911291bce14b87570e690b6647f88b885a30b6408881cd00ca217c0c9819105a20cac3fb874b02220fcc1f18483090e137c43286f285a30b640e6806505a21d2e3aa881b0d8620ba168c2d903260734088885f07e60f8c24184df05a21a5a379c083116622c44548887115a22aa168c02b0032162c0da41cd85b2019441d884111e20b4431783650ea6042c0c886f3039a0acc138874a839b) (ReplayFast.packedGroup 6 0x5340cb8137022237ba073c407081613a41068663030225ec1f1820b048a0f4404487090f521f043a3857f0a46039c1288253043a073c0528017004a0742073c3d10416022438487a90f821c0c3f186fb0e021f84394870b0ec21e3c2038181041a198c27483ff07c619741bc82fb06ee24e4052805101ce25dc2d441d1843606ca073c03908160ffc76a80e707760744035493981121c243d4873d07a224d2073c40b081a0ffc1ef83cf19b2337476a80e707763994217815912713d5e1cd8049078e0ec27a1c87b1b8139260da8285056538de6fb8ef5081e3bc26fbc40b08123c0a2d4cf591dad0c9638487a90f823d62106c20d064a16a46df8ebf1bee3ae2704c2030b0137de2088ebd08263b046498c97080e0f441078581128a25ac3e08037008200fc6ab87a91d5a381c384839b078a0fe41d783b108b211ac2988469011217fc75d8149096a15cc722808307ed16a610585a8929b0fec21948ff80620fda3adc0fb01ad023e04782508b530c9410684070eb6253447f84110b512ed635785028b53091410d85a914261aec34b8a4b87f621fa4c7cf0112463be24c5c3d11e12248c77f45a9848a086c40088031426262c2df8f050d2e088425583fb13fe16a41fb498b848a08f411089fe91ff0f446e989451246010401f8dcf1b8223fc6cd494d864a25343f18743176a0834192875b1496104c4c5837b131d2ed65da82509bd70f446b889231ad92ed61108a4b9ba625ac688475b87a23bcc3ad89451246051c0a680411dde397470d8ecd0962280e1ff8f729387193c17549bf873e17fa4ddc7290de526de1e18eac93673c142078f0a935b142c26849a988d2035a4d1c28501b5266e1c7819c923f3d7c3dc48a59c46103c70f46f3879e2292192c20d064a3afc75c820f12d625146ab8037008200fc02c8ead1c0e0f143d64325841a082c19286f3123e05d40a38e6312d625140a68d39006e01046f78059021a01dc1e28e4e92b7051c7324921828e398248fc20b064a04fc0408407123d1bce20386f3028e25540ba8e5c923f256c3f187430146066c10e837504a11bce779896b1ad50c9610583d1079e0c940b58175123e16043798e62864b2484106820b0eb6101c192895506f6266c207898b131f16fc4c78d74933f0f4478389231df9266e780896b1add2486106820b0eb6020420383d10302256c04f80a312aa1f8c028821d0df61d0c1288375033a066c07d899b08660edc4908d71007201a24c5c98b1ae5266e0408181013e008c05183df07f6140c1b7811102d204f4139865505d5259673285bf1ccd23fe1cd83c511fd1efe0ea8d708eb70f444908ef2864b082c040840707a2256c3f1874304a2094c10e80a5002e00944b281cf041609143df87c70eb60c924b2c58112c9264e3e3875a884b1d84385420d87a210344b78425041a374c6df85810f821ea4384840d081237440bc89531b5125a607d806892a7051c04447bb88b6137a106c42502d610241e7818102ea3af410687bb1cc11cde39b87e10e811eee0a3889c8f3f1f8c3cf4425881a102c4b78409080e25a42128dd51ba637446eb8dbf12ee373c1e88922884b102c4b789690812101c04084251d7a3b0c7608c97192625444bb8488884b0204205896f12d210242038955084a35bc6b98bcb179a35d44bd86a50913140c28084b5013e028c030805f046e0e3c2444425810225bc204840712a6109410687bb0fc61d0c051821d1eb9254e21182450bad1096205840912de25a44c98424891318cc0ce8489023a1b8c15985eb0d291096040840b080e256c4c587e30d4a1bec28184b712d63bec731803912a6021c21287090f521cf44c380a500a2265e0ea806a9327101c4c5898f12ee25ac780498f92d63c224c5c96b1e0d261e1e8821d05be07da4c0c4ab0a0525ee6b78d731aea25de255892692df07fc1018ebe92d30f444b485810f821ea4384840d12de36fc4a280891246051c01f813f1b9e36a46cd808312e525be1e889690b021f043d48709080e02044b789551aae25140448923028e00fc09f8d6d1a7234944b9c0af1ef92556040895492df25a44b5c039128925a62068dd31d7e0dec4b2c0811d7e0914203895b0fc61d0c1288253043a073c0528023002e009402c8d710072021c38487a90eba0c9409f8153028e3bec7be8e62864b0c9413c8961843606ba4adc081080e25344aac059013d254e1e781531ead254676186a51d8108361e88f011d7a08342c0494d8e061eec1e885811ae2252601c8086928b0f4448849418c6618bc2834939884a0f3427184e1014e111c43d492587be0f6c483c6330c5e13f22a1c2a50bfa150a481c0850e021c0c3f087e30e521bec095800900d51ede0b2819e814f029c483840908160f441ef83db12061edc2878f091e16338c7828ce10302140c27f89230d5e11e44928ec28f6f240c05389070812109420583d107be0f8c1ed87b71da63b4476a8ed70302140c27f86af08f2027c6548cad002e0094028805900c2357c159811d12723a0c1c6819c927300e410780870e121c0c3d487e30f821bec2c0857f00d6198c29181cf12723ab23dbc903014e241c204840b07a20f7c1ed83ff1df23bec77e8cc9198e082477f81810a0613fc35784790f6e3aec492c92500c20acc08e8387033924f601c806a92730a040da4935843a))) (q (q (ReplayFast.packedGroup 6 0x399e1cd83f9075d37ae0ea806c992f1bec381c7e30e052b861ce83f695bb0e6c02783b093773abc3308eb6936f24ec4a786c3128d1e863d087c70ee526ce25584de933f0dec4b7498b859e067a175c27309760baa4b9c17512e5261e32986b492f719a42c0496f807207540438f6104a5240e01c890292cb2b7456986c315c1256e1b7823a84a33d84128494181b605a244cc0810302028c2558deb0a0625040e8836f1131254e02c804500e90bb6139836905d925462fa85730a8a16da49cca4914861b0c522492184e60bb2452c45f09b92266368823e90e3046c0ce47c18222065a3cfc11d03391d263b087488e7b005c1064729825e003c0fc43cd804a06ca106c025035d023e291857e80df08340378ebf011e0f3475d86611d861ca46df84130e791ca610786611d861ca475e840f0e7b16fc76047298102101c0c0895501461c2c6ab43cd811e01bc75f8407079a25341db820f136e1bae02085270dd5122626783798f3e1e22047c06f1d72102c2048ebd1d7e08340478ebb0cc22544761840d1b7e02047608c93192e101c0c0848886ef111c272408f80de3ae42048ebd095610346df808108163b044b78c93192e3afc106865d080e039c0478eac81cf0ffc394408f880e102475e840d1b7e06044aa8d5700720dda037c20d01ce023c39e8379082624e44c585bf133d01b6037800100d91cf6106808f1272039c39e8f090f8225ec20785bf1e0d1f0639e820b0102101c0c0895501461c2c6b8473d841a023c49c80e70cd23bfc39e8ef9081e16fc77e473d841a023c334820b0102101c0c08955014635b4385c21d122916a67ac85271131023e04780e7041a16a43858dd308223c02385c6630e161cf23a3c053132d1cf639e8411081e375239ecdd108263c0a385c70b082216fc6eb470b8b7e3c122d4c5a901ce101c3858ed307862532394c39b0e8e1372385c5a90102082c07383fb041a197420383cd008225341db87c10962398c0a3808b0e121c2c38087a90ec21f8439e87770e52261c1d380a3088e05ac27386f302c638823e0c041079a138c26e813f088e21c404545a9841a082c04780e70cc6020432e8407079e25341db85a9096222942ce85bf12ca051c3e08ed7078a35d401c8f5d122922962588407129a24841e188a492432484207895a914b0fec73389bb114916a61fd84070cc6020432e83d109c6137409f81630b5226cc6708ce31c4a23e429389531dad16a61fd865d09c6058c09f8407129a198c2df88a51cce0f141fd865d09c6058c452803f02b204fc203894d076e02041e785a9081e25946b98f431ebb075410e890302d6028a7a1c9151ae5399e1e88f8f081e3e2c768495387361d1e233845512a5023e7ae820d0cba039c1fd84ab09ba111c271820b1cce374c09f820b01121c043f087290e121ea43a3816302b23884731803f01521bcc7c3808e9ccf19741fd84ab09ba116c1fd865d0956138c26e866302b2058c223813f080e0f347c8816b129a0edc73385bf1ed63e3c2098f429f2312ac1fd865d09c6198c0b1813f07a23e4476b8f8b1c493e4620383d1124e3dac7c784131f1637027c7c3d11daa3e2e29388f89f0f0c347b9cf731eef032c38dc7d50e353dce38280889ee302a40974f6b9b36104c7114e67879a399c76b8e2500861bcc1d387dd8e521f843b647998fba1e627b2c1bf04753d7620380e7041a19746f5c3fb09561374255818109fe11fc4a6498f84e60baa3e0c0890e121ea43e083d11eb125ee77c86691e0125de25584e292a70fdc44ec5730ae217fa073c20d080e0f4410580e7113a1034205840906f2267c04089391316254c0c0893112aa12dc6f58039010e1c2438187a90fc61cf437d897b124625dc731497b8102101c72f8977930e02940288969877e265a4a9c3d1131d24e633186651df5227677986691ddd0de66e986691b9d039e105820d01ce22744bd8ef31de210446e686631dee197420383d112ee12c41bc8e5d1d9a051c4a987090e021c0c3d487e10fc61f043a3873d0e521bec2bf89390a4625a40b586f31c36058c23484e692d30fb40408cc1198625540528d6b002e0144030805f00720ed41d8838f09ae0edc4b4819892ef19741e784e309ba04fc0b18159088e25da4bdc20b0cba10242d484b11242398404487010fc21ca44bd8e1f1377058c22f84e692f70f3c05482df025d16a632e83cf09c6137409f816302b2111c0448e1f0b52398244ec20b0cba0f3c25584e309ba04fc0b18159088e22744bbce1b12ee397244ec4ab0416101c206840b113a374c6ea8da91b36198c0448dd70e02249c3f0816b13752276205820b079e22743318e211cc625de04485a9807e02a438087050fc21f54394871b0b512276203818112aa13a41e7897b011200e438087050fc21f54394871b1eba25dc712889d1ccd3d761e78e231cca227605485a9825e0c0406540e784160ffc073889d0b523bca49cc3d1043a094417d81f6913b082c1e884091e02227476840e787fe082c1e880e71de63b3444ec041064916a6766837980820dde1e88325864a021a073c3df07c6101c206840b01ce374c783818103a3028c2d8850281cf102c20683ff07be082c106840707a20f3c33180e71baa375c6e0892702d605e46d48147113a3d62073c3df07c6101c0c08955013e008c073813f028e) (ReplayFast.packedGroup 6 0x129c254844d0f061dfa846c463075d422e29c8f9aa11300940da50878aca08240fc8f3d011142160b5809292630454498508382ba24c2379c6f3012542060498f3901093d262b580831e9141fe1b48760a0fb014c034507ba0d6021283cc50b099941de4368fdca0eb05bc3e8507381aa188c06b5071830210744aa506f883e028447d89549fa3107c7e8506d82363ef2835c86d075141a63818086a0cf15bc2b685fe915302a40a088a8a0cb06bc0d98535051d418e08d819f20c30e0c1c68f911f79417e0128074a0bb08042b48949084a1e1282dc39b08020fda82cc5690ef5415e02580d6a0ab073c0354f9f88023e7a829c02f036525ce20989729f3f14dc56e40df9f3e0a3a06cc0df00360362828c949209f325c49e504d8e06412e1008086a087100c29a852f208541260ba80a495c312e42ff46858d0a19d43b58ae10bfd411e0ba8feca08b012c0d9802f01ad410e3b584e309be19d4417504186ce1d8281fc149025940f60a7844b10f524b6026892ca077013c29b8fb2a0730f1c03b503783ba01d23f2c7090e023d4479b87e4a06b002c04a50339e7a3d1a818c44b074d40be3818088a05b1c04045502b809e14dc1da502982ea028a813c36b0caa1ae2812c2231229408e20989c2a043027c02f82b2a03f118c1da4ff388263fca80ec72d07b13f060ea83bd00d63f041d3501b808e016480cc1e105c1405e20e8502a02b15bc2b6846188a211842ff5013894204ba084c119021140462128084a01f0edc288500d880214cc2cd861d07691ef630e8690887f010c3de40b9887e02e2805c0a9028a04aa077c0ef01e600d2804cf370125401e3b084e2a00b19742c15003839e093a800c6610b093ffe01180769e93106c7a44ffd8e721594110877b002607d27fdc5650ef503260ce80fb01913fe608d807c9fef1b9c3dc4ff59fea07d23dec57f0f7a3f727fac73f0f093fce0298f4a9fe305240444fef872206527f6c1551fad3fae118898e9fd3127c3c24fe7843a02927f2c4590bfd3f8e0a7803f01153f860aa89308a7314c429c85fe9fbf12dc3d94f799ef20dfa7eec44b07553f0e0258fc29fb73cd4250812f00221b9a7b8c4a11ee13ef60238fbc9fb30b740fc4fd7815e04da7d0c3831f413f5601c80849fa70ffc026846907693f4611988d29f9f15943734fcd894a1f427e5c05301253f2610789489f8f041c08782b29e5308cc20f80a2976b0e440cd49c380a625ce116809492a3014c04a4931815e035a493c0870002025244ac65506d6263a004c16f1152002404947ef8ac608ac2d241e58956106c28141dd83ba0794159479f871a1e7a3f3c0530e023cdc04a47e5812a002c0fa47e39e6e1f8602987d5844202520e8c41f03a11f4e2f689508fa300fc44a46eb872a1baa3e6c20f12d5073636881cc8f67106c49347a9883e24c2315c41b17690e9e1ca83a687570e541d543a5872a0e921d4c395075111c631584708c6f18ac79446258c4a18da239c62b08e51a8631386a08d3b189c34e469f8c4e1a7a13dc26904f509fe134827e8f3705544b9476184e6270a3afc7610ebd1cfe3b0873e8e631d8439847178ec21c5a3bdc7e30ef500563f180148f271ecc3cd47838f661e4a3bcc7cd0ef11e063f387e481571fbc055475d8f521d72374c7d50dd11b9e3f086e68dcb1f8437245e18fa617823bfc7d10bc10f663c083d88efb1dfc1ec477b8efa0f6238cc78307b11b9e3bd83d881571c6405540158dce0052374c6e900291b9637280149f0f0e541de8527007a3e1a7cdc049076123de1cd88f68e6b18c439a423f8c5e08fa7bec6311f351d2e36c874a9ecf020c7be4f5b8c623d9a09cc083027104d604181348277020c09d413d810604f2796c3bd1eb50276040809c9e4b020479240a581020292358c62f0d610bc613982f085df09cc17746b98c5e1ae2359c62f0d6504de0418136875f0e6c1d746b78c5e1ada05cc27701710a3e138828e8a8b18c42a245418c621502791c60f1e45151e31885468a430e7c29043ad87360eb21dac39b07690ece1cd83b287630e6c1d840a38102028a04fc081013d17ce0408f2c88fb18cc23e44678736119a050c41f0141150e2f985429f8b1b6c3ca40658d7601925c8c62517211f1e22384de8f4f1f1c3d34895828202a444a808a9f870acc087828501a93f063b786fa88cf013c1ff84670a720ed23b5c4af0ed53e761ca8f9c9f7f04340228fbd83c201d23ddc3ff0f753eee02380769f5704344a981e503ba23ec7d5819492e702044b94fb987b60f9c26f4fb7810205d47be819b004602cc1c1838d013a3ed611782b28f931ea43e44fb387fe0e6c22d83b49f63148c7d7c565041223e27d6c69b0b493eae47d80810706095c159805f01393ea608d819e9f4b01241ff839b08b60f1c1d74fa3876e3d827c5c10d1f153e861c68f909f3f012c0d94f9d84121baa7ccc6fb0e1e01a404980fb1f2f05ac0cb4f9180b63e427c9c209010d3e4602e82b29f173e2c06b4f8f8412022a7c5c02300e93e1e1d48f6b8f7a15fa7b0c11b03c201f27aec07f08551bfe3b086fe80ff1e24381808480fb01f400b807e846b0e6c1ff845b009e0eba0dcc66909a106c60dc801d036102860408061046a02823b5c4ad0bfd1d667a8872e852f0a5c3b587588e571f8c3954f43805e036a75bc40b1e0d)) (q (ReplayFast.packedGroup 6 0x3d8c04443218cca0c828e1c70f0e0644123dbc3890f6d0f561e9801107aa470416f872f1ea207e28e0c2df029604ba8dfc0b302e604da8dec289035d46ee0b0838b069946e60ed81a3035d46de0a4812aa36b3d54044455f8a6a14bc2ff455d8c6a06f42af855d039e148c0d851b3a21244128d8c509081210b28d7c38b071217528d6c40b08123baa8d5c6690ac6246a47fc08309760b9c47f51a987fa1a2c0b2859b09c614d4297876a95bb0fe456e51a7877244e48a451a58aca081c16f83d90e321cb47a8812f001e441a8d1c49f0371435e79a8f5f025a07cc0b590d6a34300f41dd83a6a33f01041d343ad88b60eb28cec40307e21624272519b840246661108914a32f101c4a65195841e021a8c9c13f0f8d13361d387a10999464604f819d00be01841c7501189a240443d2518f87be10ca8c6cfa90115462e7d48088a31312ac866c4032199040e15d8102a30f03a431b42bd857a1892871c03921c5461615781e6a30700243805181882a11f28bfc4ab0f7545f61618f40a1c7014c20690e300d13d0e0258f43036d45ee0a0807e91bf237c04248ff91fe04ea8bcc3bb085145de00b9088a2eb1054219517387fe0ed28b8c04b01b600bc0da516f8456093a8b6c40d08513f2e0b78fcaa2d7053404243ad87fe0eb28b4c54914a1459e20c809ea2cb059c06c4af38c0a1892577c3710d6d2a2629c8315809e0ed2187c30f062a0c0c5a94a8595e60be454282f515110be657982f905fe2bba8b1c053201201aa8b0c0a9007e451c0974af3950e2bb41858af2a29b09cc138914ca2bf356c0a38d40a2bb05941a44af7a2ba2bfc57882f515ed45768ae8af306022bba8aec2fb061a2bb28adc0eb031545660b18469009a03728abc041010d45562068094a2a7103447ac05311ea025289fc3b9077e2f1a89ed13d227e35828a8c165229f1a0c270514d82ca0e2c341834680133cd479b84110011452e3c4842aa293149c1dc83a8a0f7010483d40f181e200d28a3c72d0e0e022a8a2c3f107ce18c431785b6a2871bd42f0514189d618da89fc3bd1d9944f61dc83bf1abd44ee206842aa27323b421547eb8dea1faa89bc04111420e9a89ac40d1b6144ce029806aa263012c06a512f815a0352896c395029a21ea7e0c0411f8144ae3758e38a1f30eec87c51299f2201ea893c701010d44962b1840b0dcd201e0298806a24710bc2bf83b70a460eca890c149094204aa88fc703220144760a791051f533d5426744e787223ea2270c4e107be139a079c0f301d601da88dc419086513d634d84f4a23305647b35117896e05e427f4f719ee2032c18084d2a0171284805475f8ebe1e9288ac38b033d444e0c1819ca223043c1c6819ea21f0e9c886c7a1099d07760c3818503b9442e0ba809ea213236c216411382260a0e14180d4a20f15940fc5105807e053c042510391da0e9a880c14921ff0104042469f883e234a2ecc1bd035d09f607282bb02021c7c3908f83111a11c42ec827c838700d448e81c305651936325864d07ed0d6e1ad869e9f37005c01281b6846f08dc5c7c17f01452e2611181f68ea70e6c1ff83f68c17182c15f830d0ea52e1e360835506fd2b462d386b2959f0fe47cd40cd867e0332176c13305d92b365c38ad1159e15245664b879712155c2a88b8697132e3c2a68b88a1fb0d4c87dc6cb058218943b3c76706fd43e67968f870ee20f443c5842aa1ef1034215878f012943d632486b4935b127c4d650b382de12948598092a1e712ac20d83f6a1e3102c21550ef86e21ae2876c051013d43ae32e84dca147428c7eb50e9830206727dbc1591f6d439e0ac84b109bd43961f884de9fcb11ac7f250e3a19e10a2085c11d02160aca804d0090df13f6639c87030aca08243bd8087093a00147ec813a824f1ce4381856504121dec0448087024e00140fc50e187b23d4c26650df82aa05e47eb50dd82ea065a86dc6e90e09436620e8181013d435e10e80a2a1ab11542ff50d39e72408a3c7c7170f1d43460f68094a19f1bfc3c750cb8d4a140285ec3cb009e0f2c86590bd08c60ed429b8ebea19b19fc26e50cba17a0f2c1db8eb91d7e39fc703803f0a6e16f47d98ec11d76102c0a78f5ca18343047e850c9883a13fa860c061218142f61e583b7217a118c1da85230412355c2b280390afe431e7978086a18b236c04350bf89421dea85eceb9041242fc85e840908163b0473f8dbf1d7a430e0c08f28a02f060480b50c19e5208cc47d838d03be099285fceb9081a42f621587890e06252469090bb807e021a85cc42b205e1e223a0cf370e8116a61ca85a8a16f1c3c85ac76f074d42ce38b87849243193c4904953822a254a853c5650f0a1cc439f90a6a163080c84e50af8dfe01aa853d0a702553fde2b282031fee15fa3adc03d074e01a4223875aa15b08ac04b50ab844207ca854c56503e941fe09d907f026d429e00781f49e97104c7a550a5855e08ea32ac65506d61aca851c369027540c602190308a6715a42d1452d8a5a14cc2ff41dd80b23ed40ee811312a542862b1857ea13f103c373509d8aca3d627dac09f1f6a234a84dc0591f793ed61b68fb4a1330574057813aa12f12ac26e50958df61c0c7ea50938412109404350918e0a1dc4796508f8ac608242bf49a383460aca3c1c11713451dfe20f809e8953017c03082b2894f) (ReplayFast.packedGroup 6 0x1041dc83a72276111c3c4870321fe04fc0a980d701b202bc498477d8df23364020839504de09b45e480530dd21c4481140cb8896032a27ac50b09e91d6e0a490128df30e5437c90db00a62f243be83c90efa497c1ca86f921b601443ad907b0f5a232a3adc6f921fe1c243ae839521b6014c028925f0efa0edc4e68bc91772082c92d87ad0eb52ee679f87ad183127560aa8177244e0d7c0cc49cd876e1be41ca90db00a62f6492f89cd17722f0c5d8815b179d273637c839521b601445ec925f0efa0edc13487ad182a30740ab88cb023627344ea81ad00f91be692f813f02a61be41db83bd184a2f3e5e787ad179130c61c3819e979f01041ca826f04da008c00b80510dca1db45e783ab088e035c0868bc8979f01041ca826f04da01443728701010e07f42918bcf17860a247cd4bcf80462f64133805d00b62e9c6258c9124aa3f0a37cd25f0df23092465c5270eb716ec61846f982a604fc5ec88cb00820e54137826d1792312c02980af0dca1be43b6875a919701146258c91015e0434465477d97b21df46254931851231023bed25f184a1df45e7893124ea111c64c8ccb80a21eb264cc041072a09bc13686e50eda0ee41d3477d979e32645ec925f17621df45dc4c99881a01041ca826f04da014c37290db0eda1e1c8d084c722f11df65e78041072a09bc1368c990dca1df48934c9980a62f223bec40d072a09bc13686e90e220254049816b1fda12740f6877c979f2f6492f893100820e54137826d185231440578ccb027e054c64c925324aa33b4208849f22022f3c02986e50dd21c04388877d21a2021a880cba904ce01149394ccba4be30a4498839521b6014402987ad179d2f660a49101110e404a498d27717b2054c0a4814f027e0edc8b68ccb233e111c6128c4b008a24c2665c3b70ee21e2c9228c25189602bc6489253199545b693b8bd902a605240a7813f185231449328c9897b3054c0a4814f027e0edc020839504de09b45ec86e50df21db43c3919f098e45b46148c51179e02bc3adc04b0eb52f661db8053179e2ec45dc8bc321be2f6408892450f121dbc8cf844724f30a2406c5277876e0e5493b90db21fe497c02987010e062f3c5d88f350f1249148098bd921be2ee293bc3b7072a21ec87f925f088e1c0479a90131896309493ac045021a3f82809c26f04d6404a86dc26f04da010486d90fea43b011c90e5273821a044c7c88076819709bc134803f029e032a938c3c3046949be1db8234a4db046c3db4a0387fe11a4501926b895a12bc5445269815e04ec7eb8369008a04348df9036a4bf01041378269220a112c92f51bd809646f283bc04120ee4412933c50f08594996057828924c7043489852619ea242ae10090aaa4bf053c7bbcf770e09464e8cf919321fd49761ca887aa11b01348464acf878a2b3a92dc26b04d2054c3348322a15709ac13690aaa4b30fec88d52578962057c272525582ae0b940bb8134a4a705e425b8157026d494624f911c9e7f011c79f524f90da3f8a926c0412095144602c8510a497016c8c08498a4930f9c04f524780a63e624cbc7050dfa265a922c4090a1210a2921c201122949061de923f841e1baa4dfc39d137d48f601e82092122021a91dc3bd24751d1e1de8746a47707548578f2ca473325c8ca4feb8976028c7f59226a03f013480f50df896e437a91bc4b102b21eea91acf370fa948ce1e189eea4630f0c7cf502b880240aa917d031020148b620880929e77088479d87d4a15f42bc3bb522b893e427a914c0591fa1468e28491250f3a468a913c0af026948960a7814d1ab12e1e23c84fe8b6b1adc4258365069116ce2d985b507ed1da63218769170d488e07a818aa443123c06a521f86ce08e2908c2c10c060bec322837f0ed31da4336460782ca484215ec607057948760f081b2a4370dbc35b52198d821a8632186a0900f201c7ea476586aa22343b2837ea42f3d7c79a81f703e60f5c007812ea3ab104c8ea52158f921e3421650fb8c0643ea909c36f21e946de25091b7110e0222908c68309c526a600c80291351191e32386a0a12b00e4029909500d5483e05480caa41b0b34147499381160c8c4c98706a417434c7ea43f387e60f8c26f52098dfa019a903c00d0129225e0b28896a40b159448d48d7903a206c01a46d785a61b5c46b45338f9214ca3d6c0450f59480e35481830a05470630a88468eb3128416f91c10eb22e22900c2011d1147fe1058153011147f68268788a39f103402981d5239d47ee34485fea3f312ac20a8502a3ef143c8d947e1a20a1c0479b84110fc147d60ba8157026a028c172823a9f9710447e547418faa1d0412751f39e6e1e1c8f8c3bf085547be25082df2382003c86b51ed87de16da8f5c06104750c861bd8320971315a45c451e98dbe067a8f3cee31c2a402c72b51e58442093a8ead1d501290de61bc84d0a2fb25440dd8053012600e403480e306b245f28f1c1092135478602980fb02d640268048068a3bf014c01c842b0f121e1c3c587031e6e1bf47ea809300d204fc8eec16b01f60662759c2051d65476e34d8a56a3b3434c4a44b758d8e2dd28ebc5f3079b005c1e651d58e2a1f242d247cb8b461cfc3e5451b8a3615028e9c3bf23a31034029842b219e01aa8e7c3bf239b10ac867893ca39701642f951c99e6e408a8e3c22b238b)))) (q (q (q (ReplayFast.packedGroup 6 0x33165fa84030d16059464cc59b07e2138a625c3a711db23b42174bf597ea1f2c6628c1597b2497c60a47cb80fe30240ba826f04d609b402083950402412c5f387090e0215a47a886e50f9607cc60cc051181b08747924c099832497c63d4bf582c2012c14481b7005e04448984beb987a2f6463d4be784d609b402082011932412a5d3c3df07e2166a51cc70318fe1e248d8499384d609a40208992946f30f48238c189327082c0a98992945708041028c6a942f3d4c4d6473b888e044482b407f819601fc5fe4113a262123406e407f80fe17242de811319b10dae8848084839b10740c080a280ff07342e485bd00fe09a41c482651eb61cec51b858b035a33641a28a171456167c1b58a2e946f0e841e58a3706d2028c04e8bab065a3e6a51bc26b146e28e42a58a328e7707341c48265174e077c0ec82670566017c0bd809c839b171c2e485bd04b208bc11881cc83f7007c01981ae839b08740e6852304de09ac1368041072a33642b481fb0e761ba402890d91c6e3fb20e6c26704d606c41e68281037a2f9c51b81cd13d52f9e1968bab013e28ec0ba85ed05e12f3e14081b097570f6c1f4859a973f02041598a3b00be02b41f28034947723ec81047cb99fa497c61a47198c6603d4159437788061a2c0b289768137103c7d6407f81962ff42e4807f0136044e08987ad0f121ce479f8c9083bb1a6c50a41cd8aae28ea089c04119963ae204dd22900b201fc84d81e10136087404e819104c9026e135826d0082328c10280871e7a07ca03fc07f0806032c020868b0b7a172404d8cd9180a1eb41dc86f90f12148c381876f0b3602141d383f106ed026e2e4807f0d16100c020809b080e0fa42cd85231fd9026e02c85c900fe1a2c133826b04da010404f88d3043a096c089809b175215a40fd8f510e12021409f834d21360a040758fb481370874201826b04da0e54205809b0b36148c2b481fb1ea21f2c24e87188137087420183b90135044e02c88d3045e027c1b685bd04ce2eac8f1409b84d609b42b083f103f61cec7a887710e12464a03fc0cb0082026c08985bd0b9207345fa8cd9180a054c03f87ac839b497c5ec81dd07ce33640e68c51208e30a20e6d25f17b201043d683b90f121c0c3b78085074e054c2238c4124ea3072089c09b019646da04dc0cb1812497c2e4809b17ce044c29191aa81372e7c60485c90b7a497c5ec804122c20fa45f5809b0b36148c5e7838902ae05d4432409b883a16f41348687039a312c6128059008a0f9c1f2808102b602bc7eb80350276026c7ba832d1456285c2cf8a2e97d7497c5ec8267175630d4632815b1f55044e5ec8beb0082044c60284b7077230348dcc3a911da49128b0c5c922c13026065826b04da30249148cfd0b9233943d687890e7207842b481fb043a0e241324b9f81960f6c1fe8b9f236e07746028bf50082054c04287030f121c243ae8f5104d609a41dc8205139a44dc19183d1098a10a20eed25f17b209ac136804100b2077404f88d30ad208740fd8f510e12021c1028175188146de0208c9b181248a46658cfc973f0ff41ed80cb0b1a16f45cf925f22c22f9c8d5c1e122db0a240d85161a4be2f64135826d00b2077404f88d3043a15a40fd8f510f1a05d4855c7ad18a12e7e1ed826b04da04946048cfd00b215a41dc90f111a61e2410e90aa82272f6483b8267173e2f9c5f5815b015e04ec08982e51f2249a20eec059013e48a41338bab186a077463247698d821da23b2c6bf0ec9449e10891aaa16710448594ffd84063ff20e8c08103a116d644485b4924f1034493475983fe1d62880c149236d0c3e365921085f30c3c17c5075894a41d287ec14122c1434630190fc87ab004c1ea503d808645aa089c04502253f7e1ca903c815709bc0554fdd80863f727b5c0472371191e1aa921886af0d5c3234237883e08da5dcc1791fbd1d6e7b583a8819b187c066412587fa100c67240cb8eb6049406547cb80821cec7a887710e120eac1bb90fe824b04942b58cd907e215845dc868b08060104135826d045a1f2c0fd873b1ea21dc438490ff027e139422383a70a960eaa1bbc13f06ed04965dc868b0806085c020839504d609b42cd85230b9216f466c8413045a15a40fd873b1ea21dc438487150e320eac87f8097024a111c92b8bce8197032c66250ab8e7207ea81bc26b04da15a40fc47cb882609ac136822d0f9607ea5d0c2671742157a809ca7114921b2c5394fed997e31be1dc8bc9979210aa5dccbb90eb71d6c63740df81be06c27bbc41312a13cfe2b489cc99db3e840cf4bb997723242665c26b04da08142b4808719333cf40fc4bb9808209ac1368205010e1c247a881f3045a2ee25e7c6f918a12f2647683a8977316f466c49cd84d609b410281f8910f221c094497383fa148c2cd49318962056427148cb888e0c8c32e84e48efb056425887c68eeb010413782691eee43fa3adc04124c21c2482546f987720ea447690f081971d6c37c87730e3a032c612475b8df21db479a875b18961be43ba8f51215602bc3be80450df21ddc21290ff02a604fc1ca804104de09b43b686e500a2099c6378ba7192204341c49255206e05cc0ca47ad877243c237cc77d0f5a232c1e48041072a09bc1368ccb0dd21c4437c897319b11eb63d688cba4be30923d6ccbf0efa04545ec877d008a) (ReplayFast.packedGroup 6 0x2afa61ec0eb056530d6250814b234930b61b3823a923f080c48f90b0985313ec3714c1d8512459260ac3b9198505c620e818902e204f2606c2031e89302628290b08b4b088c2d24bf5a24a1e1a5f8c0b302792fae057815b22612f9e2588138923f247c7a3468997b2137c344876a97b3138c270845d0ed52f5625890989787020402c804712392ec600d9052975309c413a81b6974b014482a83cc97473d540454ba19aea14346b745078c5e18cc0c0850695c30a245704b9f840a3572570c161146d28e61e58814946f0e241a64a2b80c23ed2500c231014527360ba81389327264c0a381531ce5264e72681491d8d2536201919d0b35232e225910d2061221e0a3814d1a391f760ba84b102b23d9c09c80230f36401a3e5ce790a1a39f23e3c08b10da0e9a3cdc23102fe02723bed0310fba402a3bac40b08123c6a3aec40b1ae51ba6284850f1b151a7e2048d6e8bbf493c81845db80821356862842a89a3102c21344b9894a1b9a214c0fb039e01b2148c3bd1ad509be0d88f9b04b2234a136c49f0ad2427a135c1df179d099e250849f1cd507ce26884d5079e0e8c214413184ee09cc09d40cb8816388a03fc0cb026207cc602807f03fa010404387091ea240dc2dd8cd883e712e4065813100fe08545f8413183e609b4098840300fe07f4137826b0082021c38487011ea23cd414884b91d72099c62881470bb512e603f81fd0082021c381878917ce0f44191c3b908550c762868428852304c413684b9063909b610c807e826304c40f9c07f03fa09bc135826d00820e5404387090e023d443728051199617ca098c29100820e54136826f00fe07f404387010dca01443848f5104d604c45ec83231e8e07cc632821d0d3d04c6020839504da09bc03f81fd010e1c0437280511e6a1c247a8826b17ce3d1c0f983d719fa0874792816b02ea04c462b4291852212e451c8c748973085403f432380820e54136826f010e1c0437280510e123d44135817519960272148c041072a09b4137807f03fa021c38086e500a21c247a8826b042e2fac6048175208e07cc1f38fe680ff032c03f8bfc84cf09bc13480410f3630a43be814d1ee507760ac81751ece05c6011809e824b078c03a407f824a10640b885bb0b8a01fc191831d04de09ac02085df21b2027c0b5817502fe1adc13381dd0416051c443808683bb01fc64f8a2b194607747614267988231a46328c5d041607720b8c323024a0ff420c807f0eea05c429182670eba0a445ec815318810a4664d814718ad099e137826704da01041ca8175013e008c02886e921b61c1409f8087026e04d410584b90cb22e942af417180fe049420c83230eea0ff42ef809f02ea0a442cd81710cba2f644c98c408bbf0c8c137826d00820e5402886e90e0a177a3bac39518d631ec5f5815302ea43b486d4323824a0ff420c826f04d609b4020839506461a2c0b2894d09c2138c1db8447087a0fc424e84b1095e0e9c2cd876d1e6a1b94028809f02d604c45d04323824a0ff45fa852306461d7683d8733876e446a191c07f024a1064191875d04d21ccc144820114011cce60a87328ebb049420c807f02ea1f2c04f80af00c216ec8fa473398ae0504616466b85e20d9c469432384ce2e8c5f58c0902ae05d4057809f24aa005c0128061173e3f1c1c38194852702bc0ad804b05120372148c56117cd049665f812505260a42092c2910a4601fc13380410cd631d45d485350a5e1ccc0928ce50d1605943b5832309c91cce5d4826717b2497c6288c29208e1c2e25d8ae08cd70ee414885230cd60c7e020831f075119ae148852300fe010433584030d1605944bb8c7f081231ba335c07f17460a441338beb1812411c25d84b90abd0a4e291807f077201041d48777084a0a4a191c44707560c7e436904a852301fc6628291063a100c020866b0e16082c04387091ea21d7418f859b0ac2273218fc20b04d609a432e867f06460c7c0a3837b18d11c2e03f831d04de09b402083951882177c38487011ea23cd4372805114561c2c135826d1e8e07cc6068ca28e1709bc135816b030204c42528c9e8cd701fc6628291063a100c13582690082056425881750f3604dc018866b0416021c3848f510eba1c2c0a688cb0ee91c2e2018081139a3cfc2b08c35083e0fda335ccc51921177e03f804105250c76201826f04d60104635831d187a051c04287090e023d4479a85db825e0f5c4e6431d824205642588a37029a1f1c3ba42939456021a148ccc500fe0a4463a8eb919ca264c5ec925f0cba31446148ba7208d0a46662807f008228e40b88bd9052231041058993010e19943818c690f1216e48558c648523497c1ca81750522307410581531326436c32e8051175602944aa821d122a2ec2148c1750082411c0aa90df015e0f9c1ef83f112aa166c32e8993193e2f0c28483bb0e76312a0b8c0cb052609bc2ef82910bb609ac13485770082326c10580870e121c043ae8f350e16315c0a38129025e0c8c18e84a506f605c433587810e651c2e020839504da09bc64d820b010e1c0437280510e121d74135826902ea3cf4616814d064619745d58955014a1c2c5ea4f3d82ea01041ca826d04de326c10580870e021b94028904702aa0f9c1ef83f1244e0294820859a947301046358c7b17d630240a990df14720212665c21d03e5)) (q (ReplayFast.packedGroup 6 0x36148308041010a1c041ca907b0a52149429181fd2562012c05d8f9d00a642540e781d703a606cc0d086e5040a010404287050dfa41f4070839500a6436c3b887011e6a21ec6508ec5015648ba6c2cf9d1b0a36040a98d5a9b0b04fc0258f9d0082014c1028ec5029204447258fe121be111c76483a708221dbc7cc40ada5723614958804b02c64abc1fd811108be1f044788fed1fc2300c1c180ad03153616958804b1f3a01047cb813f1b0a41140a481531c96044405790df01ae3b242239103248941167ce82051d893e5e2068f5d80823d726c2c1fd2562012c7ce80410222117c841915f08be058c08880d923c6187c20683a11f2e4a14822853b1b0a17d41c8868e9f2f073c7cb9162a57f044460e52bd87f612c495dc45f09bd478620991e0a563058495852b99f3a374a3bed0310ee61c74225877d015205ac064494d8a46111c4a641c38386071c15952b7840a3b0a14dc29d05354abe1028eb89c17382c7ef814d1d89382e70581531c6549966968fdf1b0141861028d5a802b07a400a503f9f3a3e2e1028e0a9b0b014c3b687771e6e1bfc9574d7f81860e9a1acc84709350b0e16f8de485370a6c12141bb8586014c4a8809303760d62374c6e91afe14346c24de5879e0f443944c03895620325d1c04102a62e8c390479182c20e240cf47218cca26b2253cbff180617fa226c40b1bc910e6086906085c715a4932416d808a3e2a055c4390e3e1c8439180ab04961e440b684a705c640fc2264f4188263c721acc0e306b23d0295ac0af2567055406a52b1871223c2676c10d008a33b403a48ed91da0ea2957d07d081a4ab68ee8092a5571a2c201859aa08b0ea41d38523088e41128b0c27722c149960209264a55309c413a81aea37b0f248ba516d8f1244ea724c04b18de009402f8e48a21b09c4886462180960a248b691bd005e069431080dc9ecf084c0af8bb11ecd4a9e0a382df220e003c09452a58a460f32951c69912721b143638a649afb35f41dd8d7485230ee4148469589b61a52950c153028e39a294fc5630b514a6e94d81dca53b09b40a9902ca5370f6c3ee529982ea055c0cd426b842609aa874c1cd0462060482090d900c210740858a3b071a43a2494c389125121b67f1886d1fb92e761de8d6c86fb22341be4b9397262e743678b7ca4e749cc2bf4a179292054c50b8706a1c3103c8704d7d877a35f294bc209218f0104863909ca52b06f40da528f8a0a427264dcc9b0e11134e012801d00ed0f661ec8f5309a54076252901d115143863308563072a142c24f922b21c21ee41d1928ea52717dc346506d83c20f34836529183c20f347df420d809604340f0820d1f794a3e2b1857ca51b0fec271500980a64022945cdab02823672940c28925014a262918447176206c462e832d02754a1e017801d01b94a160b19044a16b111c85a8f98a50709c41398342a5033d148de4f8b82c63e2a93fc663029a246a93ec0af1fd949ee0a6808a992f252464b907ca2db084c8b65279881a135293bc209129149ce02090c681d7067c075819a95c3084c57052698082452620691a6a12701048a490930eed45260209148a4cb104c930c22d0fcb1f940435035810e1c243808f511e6e40d4854525f888e496e881842a9eff04347bf512782a6449a92bc1492129493e16f8147242e40b2914c7030ede464a90cc4dd105f11744174629808213742718447027e1f1a2d0c6270c521682908c4b102be138a8fecd2f0896360a5f5c28917d522961fd88a4a3eb0504042519d881613528a7c167229d3d662b18f58894f128425347bf8f7e46747464be782b22f9a8f7c1570331478e22f84e08ec30d7c1958760a36f056425889cc9fdb044422f8feca357053c8d1c66112351e8e0b287a318b94676604919c8f07012c3c1519d8f7e3bca803c059200d45961cf81a50069458613880da981301048ca856798121c22251c56709461b9a0e4c1c90a8d4496258813c8f7f0ee43df4f639ec6465287ccdfb028238ea75bc20921f11efe3df8f9d1d251efe91f87be98bb059427047bf8f7e3adc0208c19a3fa10aa3dfcc5d040201046b880870bb61c1420486fd1e0206043df8915183224f2886c2c7056531767ce8e93247e174420f895502f6028411b805918b943b602091a6a18b010482590ab91b60c8a62eccd719a60e840238c5ca14b011c288509f881e12e284dc4ab0c55426616f8b88852f10740c080a481fb03f414b47a390be06622c2c7a30b0941be1c59057891a067a82ac09f004603541638194a0a7159410185a8a08318cc3178500a06f028411b841f04e20b1c51d4ff7872a149c7fb50218f1249123e2c77b0f89401e092906e9fdb058c06b4fe782221b4e0b09278847f1b4c11f4fc782ea4462092c047023204927dac36107253eb631684989f5723ec837809d033a3dce1b0823a9eab158c9154f45805e44c260ec45f18393cfe0a591ee9e7b195c1774e73834a148268ec5651c1133f60e781b49997010c2d443a58a460e92662c28522e132fe3b791a098bb314462e4ca3894244925facbf5084d327e15590a4993714142c24c7f893e468a63dc739215131d6059803498df09c413a81b498d7123426e4c6988123a42632c5271041317603a810918af09c413a85eb0bfa14ec0da4c5183c6076c159415b82b604ea620c24d0492) (ReplayFast.packedGroup 6 0x55409a40df84e209dc08692b280e3037c0388ca8903f43c43c484d50e7220360028f46885310344a841f388be036206fccd3101a44fc1dc80df1fbe07cc13a8271042a06dc2de804b183e30dc10280412339037e669880d227e0ee40f9804104ea09c406f8c9d026216f46218215036e329402590f122f6307a06fc81f19a6203489f820503e60ee485b8041010e1c0c3c48cff077207cc02080870e061e24878870502621bf489b84470bd60a6413a827304e2085406f85bd0852073c61b8c6700da0b7c0628aeca16f01045e28205010e1c0c3c490f10b7a2f7a40fccd320c220320f9c3b90082432409f80850e061e240b0821704e609c41c483450cba42dc40f81f319ff43c42de8cfe83e7010404287050ee20ea438187890e0e3d4c7ef81f30a1e30ea89fc07119a6203429191dd027e41ec830913ea3bb334c40690c900e2148c0209061227e0ea43bb8771084a1e2c043820521e216f465250c984e609c41c48217068542de10b91dc8853012c864842922c121ee3458c5c901b21ec66990b71019432613a8271009606d285bc2a50532079c13a82710096238e47181ae901b334c63883b904022032822c21923b9391e10082e2901b010404384d524f21c24380840917fe309c7a88f35199a3f7c0c08cc721922034723487b808e21ea098c159026140f62b5840321e521ee43d8c7100820ee410084d508122ffc8388ccc9c8f324c6268147058521ee13882771c8e043406a9161027e111c1ca83b910f5391e6698e47081a09d41388219036e148c1dc80411791391e1dc8c27192640f4381916c946b406c3df4a2984e609c41c482130685208e51a8a290602299a038ccd3009e01c41528299208a47c410a81e680e3013c038481f84e609c410b90b680e317f4152853720563e7c8f880710916151472388271046152440f48c780720efc46351f184ea09c429b81b4a3df156493c51e184e609dc0ba81570269477613982710d1605941a547379e8e088c39b824ea37f1424928503f810240fa493c7890f0e1c0c79b8926a1ef43dc0009278a32f18343b2c76504f530461118c10a2c708641a2515f844633fa8a9c5450b6d30461108c10a24b013c10c9044946309cc1388a25944a28c41808a46a2070ee400a50eb8412436e01c83bf09a943261398277224942de3408344a16b08b42b482050fc941b610282e2a0c308546c2504584ea09c429b81b69b0b07846c248df807e237a0b8c4b702e140fe02c8e4695432a841808a94826312c40985005840a4a727f6cf2f21413ece291900509b91e76020808b0e1214147ac43b38f721e742bf84cf0a46111c1d9415b815e0b9c0ad4f9980720efc7654f978e061e248f84f95807246727bacf5b0a363dd40d94f8b8a6e100480f4df38a1237ca49ac2dd1ebe24d27bbc04f1f65356e6ad87049ecf11dc2364f41896e0624864457d87fe119c02791730a4614c42be876b21d53b2e104919c9d931e248bc451d8a3a15d2762d0672555392e954821518ad144602483c70a21391e1cd80491239382e1dc8ef29be7127c8874d85808e4aa26adc7710755340e0a08e4699db0f2492c4ca19a0634141594bdd82ea47ba4a6c63309291bc6378814702a637ca37fc4030dfd221e02087030ede02141d483a7027e2532406c40309561a2c31447a3827a04dc0ab898e8dff1a2c90846f38d064842372c67923f50cb62f68f94841b1a3c2f3857483f30584144834283d3115c05880d683b3100c40641d3910e34d40a08d208253058434591e2817b04a4096800f07ae07e200ad2b9002a02f47ce85c305c63c1a05ec01525723e74779804124f102ae05f8bb0812305844784015802a024483d852303fa41b2048c0ab1f3a02f40a68ebf002a02ac05e8fdf1f3a49b477d401581564ae47ce8d71002a07f40488f9d015b081475f40918082021438090950e061e2489d81cf1e6e3e740488fdf1df60e5443d8f9d008202143808f37212a073c38187890e0a1bf483d8053227602441c48523036241f407d8f35088e0594196820d0de605ac3d140919c5624a42e1821d1eee38d200ac1fd1f3a010409f80151a5a49945ee8bdb029a05046ad8d41071212c405691bf017e02446bd85c307f6066c4948d8d09be05ac10e8413088e42dc04b40919f3a2f6c5ee80ad096246fc05f804103a612c41d49289074d00567ce8091002a382c029813f1f3a010481f814d02823ae472585c307f612c476584df082642d200acf9d1f16010400a81d38ee21e2c89d4015872a00541d34091827e3e74020838903a6024405e8fdf1e1e067c0cd80fb0b8605ac7a09008817b3e747104091827e07f41c480531f3a01041ca81d902820834196852307521db43bb8f370dfe41f407d80bd0dca06640b581e901210cb6258838900a60cb41fd819f0336137c07d848d02d6465c804432d896246fc0568389250633cc05f81b117623d9c929813b02d63c4c196841118ba024c22390b6841b39b42e1819b033e478473d41d99c56170c0cf819b23c238d20ebc4132011074e09f81d2802b014c00a41d380820e24070c40d00a644ec3c3878b1e6e1bf404991dd20f902fe0ef81d9056502b60bb82e517cd005605f80c322a641f400a86fa8157012c0fe83a101560784948820d2552148c146907b0a7604fc2f78cec81574ae49588f9d015a))) (q (q (ReplayFast.packedGroup 6 0x10482587091216011c12781cf18ad4bee0f092faa603406c980532f946a40fc6575301946a40fc636475b97b6159415285fd0bd62f1c29d852700821d6c1db9300a65b01c45e885bb17b52efe5e885c3177d4cae10e8f3722a92fde01c84d4947b28b417a8a3c9463304c5fb837b146113ee27d837101ea1ad42fb847ca2fb014c206808722fa4142994c3bb20f94c9e5328a670d7a29a2992c2011d2d0fd61fa89d8a64735340a78d1e9143010445083aaa6430e741cd83dd09c611b298fc65b137d4c7635e89fca6370d9435a53198cb614e298bc6531e994c5620e930aa61f011c987513d852244f283ec40d20f94c4e3df8e88a62318c4553530f83b6340a80ec41120393c5e02383cd00f128ae1588a2a9b173a5c6c58f17239e379a1fac9d30d92275a1f1c3e307ea166a986c3dd07de166a1dac40107694c2e030809ea613294c8b48a4e8bb70eec2ed530789de0d7435051ed87ca47b2982c05901394c0e4ec89db0d7a275a980c545154d1fb625884dc86af1fb41ab52ff834a17fa52cc13f14b24bfa52fcd3d028e35624f2c1531cfd27861ed83df0a05277e4f08a5f13ca13ac4ef522d9d863af42868eb894bf13b42778a5e8eff08e43bf823aa30f081492741c786c2071c8864d03834606ca554c1110de32aa4378814f1a052e6e209856324592b6e0a78e0494bb13cc8c349e194d2297427989e095b32b644dd8ebe95b319943318ee295af162c29d4acd8c5e0d948864aa9829a1bc2553c55315992a060a68e108aa7154c2a585590aaa2b6a2a9ca810a9e154c56c4a8195ae156c5cd4a598996132452c4a7f86be263a53eca7d14fe2a9c2798aac94ff13bc2768aa894fb29fc53e84eb1501459e0309166845f0184117809ca5ff276452d84c714cd45f638286fd0e023cdc8be52fd916613f297dc11b078e01f264fcc9f13354be62d8823aa5ef15cc1fb52f58cc226b2848d09114514bce34d8ec2a5e3105c864506b807a41ac4a452ef80e60b5412c81e68ca319443585189880612ac33f918909c6111c09f925ca5db0e5413652eb889644727a7c1bf04811df6040841f1e9d05160a2877ca5d319fc27050e587c2439291dc053007a48ea973c7290f85300e22f8c02a5cb0ef492e52e382fa4b860c18c50a5bf15ac20d905aa5bb05d44aa52db837a126a96cc155032d4b5e0b1811103e6478c7c08197066e0b1c96ac3630725460e1e29183159d3cce4548f331f954b4e223804f1ccd4b4628492cf829e237a966c3f9078645d2621c89d1885492e08d8196a3eb149c58951838092399c228811b219201f481c91c1249545ee514814923052d6627f8501096a45ea38cc1bf0e310c5e13882c905650c2618b830516a50bde17b831106122d627ecc3ff1fb142de1028e8098f71b1463d50a3880642da1a7c03f23e90c3e1a7830e8fdf104c3f74a9585a62a52308c0af214509fe308827ea5970fec8ba509b8306426a8f1c16323c5141e20e850699e301c467851a9843246a2964c65107ed4b1e87991caa58b0fe488d52c3877a0052960c3bd1fbd4ae60298fc0a567364c3818789077e4912924c05902ea4924823529d809a04442318fe0a523014c1169154a51313b475e4ffd844210440b78ffd214e1c3c0068098a317107c05082371475448e8c587090e06111c282878922453a0610482011d013cee00080051e754a161dc8eb8a19f046c81c507d8856433c83e52658e061e24928c3bf227538262b18e088977013425d50c987f2432291cc1d5247244ca921cff30e1a37aa91ac21d248548be91a8700a15b104c8564deb877a37aa916c20924c1077620c81dca3f73f1424c5039809240e23bec0430ef93ffe00d8ffe9f53112c0a78fa91fc547c613882c911f5477691f8e8ea2f716c41b786b2a27f0db48ad50f7982e08ea758c36d04811c661b6871884af095c1678fb49ab7390c7028fcd1d612c4e0208d5b01152c465888b030a9e2c4a879c11b079201f412c81bf21e6429411c50f386c20db443844bb878612ea864c3c3086512ee2318e6682b712ec0ad50b78cfe138a844c211029a23e25c4c2dd171140d6107822120693f662348c029f271ca43c24c2d80c230b405141898312140a6c9c1491fa933fe01c808a8a3f071428f8544952b1b84420427f8576031413f4a85828e05346c942f9950a0be454a8a8f05ee2a4254ac30905fa2a5264ec04b051206da63dc6bd148d31d69518a6898cf31ec3874c4387360ffc8794c1791a60db404f4bed808e422403d4be9808e06cc1648c511f2231d2514c14901091cfe0a3820b01151cc6029922c8e531cc439f872881bf037c7d183bf1795037e5ff80df00e208242068277227643dc3c4822d186e049c63340df8b82037c5148071252e44ec3c4840d00e209dc5f48c37024e310a5f4c0710aca103413b913b12461e243818c37024e305c62c40df80e24a5c138827717f615946098a2917ee198c06f814d02a62fa48ac8c0a81bf01c47c287c3084a1cfc104891b1faa001401f8bad220e2fa416f80df17d928a603885770bf217ac1398271071228a410981650d1a0d1260bc13100e209c413b8c4722b2082485d8c16986f1c0c20682091f260224003813f1fb1049e3818f93000e049a60fc059054a0a8c5e1823b07ca234a0f9c163022207ca06fc04501bd2bb6139827702ea) (ReplayFast.packedGroup 6 0x2bac3628ae8854f09042a182a70a4609d448e87418482182e2e48cd28a8709042e480df0a863b4c961860a8a8709d42b185431f0e47645fd45438bd609042e485fd0a760a642e58841011e150c5e38527002a0edc2a9825f1621182e5e885c917b50a9e027875b04be2ea206fc0df048109d60478cda84830a8c305808f0482106415287490546182c0478241054a1d0414c8275054a079c1534749802e08ec46942a7854e31ba13accd30482182c151808f054a08ec8e58c71083217cc051801702d61d243b2896117ae457c7e487090a0a242c606852304e92586120860b0546023c152823b23962f2c638808f1f921c248808f51001e3d1c66d4765811e090430582a3054a08ec20c8765014509d613a827119fa093a3b2c17518991d2612082a3011e0a9411d860b0be6005c8e5829904ea09c42e781e7229a25823a0c23b2395183e2a691328483090463842a78b1e4aa2120c2a50546023c120860b0bf217ac14c82a71822183c3a08ca10b8a1acc4208a1d1a0d1d06307808f0c161d043b28bff18220a9415182410bd60a6466985c510821d2417183c51951183e307876517fe1d3c2918c648ecb183c15282a3011e090430585f90bd60a645df89e9181e2eb42e281d50d662104609876515922b143618abe93d3183c15282a3011e090450f81d50eca27a250fcbbf054a0a8c04782410c1617e42f5829917be2f6c11585c50d6621045f18a1d943a287c3618a209463158c2bf87b90f863cdc2128f4b0002021a48ecfed12911d0604785428d2b120c1d742ff8bf217ac1398271163a2c9c18082ff16661a54546460f8c160a6415281e707921d04152808f0546090430787659822322c1168bf28c1f023c2a1860b0bd624742e7860f0eca2b9459d8b39035628c23b2c7651496153c57481ab168d292e57381ab16891d962a585551699183e179827304e21b8436d86d5068a06ac53a8a4b0a962c8c5988b51169e2d0c15b860f0ec9292e5978b4916822d2c5258b2094eb2c7c5958b3f167a2cd4525c2b7232d24762e288470e931d2448e8ae51676163c518c549166d24762a5854f15d2163c5a3474996722b9c5a6858f0aaa2d123a0c2990c161d042e285eb108e023c15281e7008e073c638829905460e4c2fc86b3054a090460887491a0e32941bd89388e9333845ff82d9082624723a0c08f054a0a8c120874118e206ac0478c1113fd1d06047860b039e0a6415281e718e22b3c66d8ca919a63d643e18bff0e9245ba322c22b08261d02305c08f0c1619141528299183e079a322c64518ee023c67a860b039e301c11584130e82093c00090690e85231e1dd91d08e9f011c637460b8e9e182c047864503aa2f4446385d08c8b023c32247e984e209dc931474f811e1d3a305c08f0c161d3e3228c768c17023c305864580e215dc2e8460b811e17440478cf51462023c2a185770d760a94151827304e2088c11d8ab5156e2acc56185930b1e2b1c5608609060219142a585490cda2aec56287e90dc21244245874f157229d43058abc9463023c15282a30532174c2bb807119ea31dc67c823b04462acc10c83931d720dec55c491d900a1d04028891c811f023c5ff8a31149633041108071081a159481a8005000207d45d9cf3122a9292e6388a31011e037c6604a318b8631c45d985bf0b76170c0478a31039e311a518c41719a628c45258c0b1826340461d814f18ad302e2fc85eb082e292c3468c0b0e12465485d8041185e30846238661159e06ac5094c0b8a0a242c1278c6d0442302a636c6611f0928c62fc85eb05460a641388277008a043406a813f02c6058434683931462315e11091c4988f011c8c18c56976716ec2e1808f17662efc9969199181d2efe14c82a503ce2efc6238bad18cb30343dc87c31e6e3d7c2128f3b2329311e7e487090a0a30325dfcbbf2332148c293875b178d2efe29185270eb62fea5d9c299054a170c0f385bb084632145df89490e121c1428287711e5a31b42b2857f0a461d6e0278c6e811f0a9414c827504e21d6c5d984230b8616ec6428565188e2efc0f380391f0e021c6368709009e141404781b4988f32142fe85eb207e2f0c29d8c6518d92ece3ad8bb326021d6c6238c7121862f2c01c83bf199a32be20484d4988f1d6c5d98cf1177e31dc91e80390aca17046578087122233e438486630a0a013c75c857f0426148c5d44bb38aee16f40388c768eb71d6c2bb85bb12ab01c466048e3a09a1bea463c27504e2073c02388e28eb7091420f8cb70eb61efc4638059207e4cbc96e895520e2234c623816b196608742048fcd024e30843a1900312a5231e04085fd0bd62ecc29d839b009e24740288bcb03aa231c6604bb385320a9412281e70f7e31bc0278ca88eb70914152829917661d6c91981e718ad48ce2fe82a50eb615145d985eb0a760a642df88410102016448e89f7904a20842a488288eb7011c00b8299054a09140f385eb0bfa2ecc29d85bf1082107c46985ad13ea07543ad49f593f227dc2a489f49767013c81f8cb7246615945d9523385320a9412281e718dd2ece2fe82a50a8a0a64122903f03ce17ac2df8841207e148c919857f0f86109485d84bb176548ce0ea89f913ee153c9194cb7883e33c48648cb717b60a64152824503ce33c448a821d18ae005c2f94cb799e240fc8e58cb7043a)) (q (ReplayFast.packedGroup 6 0x39444cb8a1d877a44da4cbcc5518a607f44cb49e998aa314c73689e907124a5c3db819b01d6394408e87bb11f60f9c51549e998aa314c3df80e11ca1075e3a48069028200fc0a6813f03ae3ae44f48e3d143a39b48ca87090a0a287c62e865d1f09287e223845b2572394250ec05306ee39ac2088201245e25224f4cc5518a6084c4cb8e6d252e39441ff804f08b61a242989172932f100c34590431931075e3a48141029a49c40eb89971cfe17244f44997828205343a4927103ae390c1de923f25723afc06192430b7639320ebc13f02821d2493881d71c9e0ef491f89968d132f64344844f0dc9265e5188c4f143d075e0eb813f028200fc3a483fb00a602344cb8e3b04260e243db9175033603ec0b5913f0126099438881cf2411265e203843283af04fc0a0803f0e9249c41fd83b7132e023c50e85c307121edc0cd80fb091a05ac4d981d72012104473c4a1d876e30fc50e8e3f041244aa4cbc3b702821d249388053132e28c45108c4918c63f04345844718b928c68228c60944304fc0a08749076e265c50fca1d1cc5265e029803f132e465250ec68b23520fc494649ff8d161a0c2e749e99c8625ee94b8ebe8f97465479c8f4a80d301a43a4c14f0282397a034c14d00d2050472240e187fe1eec22d926a80d30504034845b18ba1a2c32e813f0f7612bc25684ab077e0ffc01f874901c2083c0388c63151103860a0803f077e04fc03487bb0956116c62e865d0d161d2425784ad07fe023c0708c3f15111d2626a840912d639da070c38901c2116c62e868b22a21eec25784ad07fe07f44bd8bef151101a61df8141007e04fc03485770d160ddc03886b31caa102426a840309c631240fe9043174d1ace2bb807106ee1a2c2018c5d09c6111c89b81fd174e496c2048c5f208501a60348141007e1f2c09f87490d6638e471f91491b451ace01f8141041e395c6d686b32342030c83e47498f96021c38187491b4e1bac6d647cb88461efc7274069828200fc09f83890f9627a40fe80870e0a1bf41df89ff143a1edc07d806900a23f447318ecb1cc9287600a8da693ff021c3808f37081a014c9568c9693d31f2c4f48683077e0e244bd801501c2369a4bdc38908461734046824504663f441328051039e41448e6840912f527a61c48a370f960efc4f489ff04663f44794826500c2313c8f849ff802a369c72b820924f127a64f48f9d1cf6102c92f8c5c93d3395c7658e588f970e2410b868b06ee171c51b915d109616f40de83bf0f9643c43c488871caa396c286869b13032e5c5cc86cb16f51f2e72c8e790f96221c2048ec892f7082473b8dad218638fa4b0c76f0e06100c255919292430b5416b8498923b247457f86bd15f9247636286c1162d211658d8b010d962c62406c2c7059e06d23f9c5e50a751f9e3bc821926191e4e10c8c9c8ef319dc34389be8ecf127c33090788ecb187c14740a98152128422590310eda1dcc79a871d1ea63dc2076c0ed08f91d6e1a890fa8e9f3f1c0ba802301391d2620692468b0b19842c292f48e83158c2068209045a1f940028001176642a2392c20f1461090681187150f9215a411684130482168a38fc50923651c360578c368d6710341dd91388c8f411c0ba815507ce3faa22bc1d523a502c6058804b02ce0a2422b80dc8c1f183c54f8aa30d862a72307c60f155e1b1c555460f8d8a1b3c55644898912109a305c3b9247d181602991330e1a3d2a2fec565040e25ea2fcc50f085d150e100880d209511d602081490942443a059c669202102ae05980aa85a3181452e82d10c490f1636783c488e70b4c420443586ca261a1e2c2c10ece2bca1a1c4eb0c8e0d0c23a436d86da30f213dc60d061a09ea081c27f108a040a1e0c33f08dd0ebe38f87251f061de423983c1086a0e84236410581ca04121aec4f306ba297435083438f261fca07bc619241903c607b80f086630cc449042ff877e43c217cc40b24cd0a9e002808a84ef158c209878483ef111c92e408f811e080463882750b96172404781fd04ee081475f838903ed09d613a8cf104ef082404742758aee2552120c03d077a408c38787110ede1bf430783a8811f023c03882410c1633020fbc5f90bd609cc13883450686059434640df883a06044c0408f848207dc2e5808f01be09d42b1901b04e209dc5e58ce1007248f46548213192649fc8938c2722b2331a0fbc1f71981037e06f81f78482023c80d827517960efc7ca40df9982023c13a85770482406c2fe85eb01be148c29d804f2552098c5e5856304e609c401c857f0f8610947c7813f05f24a0c64940df8482023c20c827104dd023e120808f1b0a037c12085c919a607dc13a822d17fd07de13a85630482097c130825501be023c2fc85cb0b9217ac138804704261d3c725868f0a460fe41e283af0afe1ee47af8ce11926198c0fb82ff05ea2c9206fc0df180e023c13a8241045a15a483081e11b0a33c43a782130a463ae42bf87b91ebe07d40fb800505be449c629813119cd09663f38948811f090413a80df04b2301c5e88039054e023c15282a3048608b44ff42a788260854678856324c1096613a8241011e17e42f582a3053209cc13885c90b961acc4208543009e1d041538bad17c6096412a826104262f143478663045a2ccc59282f51651096613a824125520964131822d15c6) (ReplayFast.packedGroup 6 0x28e43f38e97003e009c80c4ab781520e6c55b8ab99afa3b5a55bc01f004e403a55ac39b227a28e23f3c39b1dae02a43f3839b1afa28e23f3c0a9048a175c0478ab51dee010412283b919c6401c6eb840d24f22f2448e85230fcd2ad612285d48153003c6ba8ab51d2e02a41ee83e508660edc55b85bb247e3c2255bcab51d2e02a402083dd07ca10cc1db8ab707ca007c01880270066235c1ce85f3013e43640bd921b1e0a11f441884eb10312ad655a80a8956f375c785814383aa1812021c14300852ad62e492971e112abe0888bea81530e6c76b4043808602a2550c41d010212d497b4a9995420bd41868a98954747042ec4a9f807a0eec8dc4a9d82e62fc254ac1d521292a3624f850b09990c76204831c8e9b1d243a68e1094f712cc2af4a79896a157a48fce8b0442372248ecec304163a5a459c223249d21fe100906a8c8b083c322822b00023d8a350c3950f090db616a836c852b13ac4568f830d420a548a047d58c2a14ea391c2091c55062625b841d03111bbe1b1836101450d4e07183530e451b7630186c90c490c6615d80c10c1a0c6437744a98dba11ca249c40b17e90cc6099836906610976167825d0725120630a8a9488a7185c239443f895202921d7c0c7018620f21acc2c706660e4a1a1c51f0a8a0e7c01a42ed87864b120aec15d257907d61fd92ba81e7083c11090350aca001400081f51e621f52007c11b079229d403e800f1ed2023c1ac887e801f0f2408d807d05da22c424c85bf0b8a172c3708a5d123a124c0478a751e5622cc36d80f318a22a3432d86171eb6134c24085210bfe114c22783af02ee067c963816b06862aac09f800f087d12061e4811b011e01f417684991162172c0798a7518a22a340bb83af0686297448e86e1033e04fc2e285bf0db6124c223816b258e148c0d681ab068a120457b8b13155e22946ad4481840e3a021d7c3c9023601f445884990db622cc4908493011e3cac52e8a75159e40e42288f91151a4c621a1c3c9023601f417684991162172c07985bf1eb6171437086db011e3cac2698a75075e3afc1a184810a422a340d581ad216e2bda079c04701e50ebe08d83c900fa0bb452e83af123b105497e43af8792046c03e82ed1162171424c86e1033e055c0b085cb02d62aac55a43438792046c03e82ed116216fc7ad85c509321b8436d84930c2e22cc490808f1e56297453a90f30846018c75f8481151a060c32d85ff08c2113c229853b051e0d0c516891d05ea0adc5b88b6f14f6041407283ae923b2df45bb854b16fd0d0e48e834305f62d7c5ae854b16c10d0e5aa8b5316ae29e45ad80e506852476180830d16da2d9c5b48b2716ca167c2758f1e8903314403e42ed8792023c08d807d14ea0bb42f480f512390bb607a816b0792297408d92c7153a16fc2e285cb154618f424086db0dc2067c09f8a9f123e2acc23e85f705da2ae410d90b7156e2aec020808b251e1c2255dc13f155e05541478af71d592abe7278ed11d9e3b5475683d5081e2aba55bcab71da52ae60248e66956f010475f811b033e04fc24080f508fa17dc176821b216e2bdc04580f70e1249d47a88e631d2642647834ab387f6137221fcdef1cbe393c2b28527087d2abe25091a5214e39fc1108dbc923f2a7c08d8a9d07922a8c370819f027e12042e585c50b7e05ac03e81cf258e055c0b08165008e399c5558ab51566003e48f8aaf0082451c0074ab59cc63c047e68e20923f3be47e68e1c801f4484805800f1c46247c6fd4ab39c7636a48e38e64955f12843e88e131bf23ff46cc4aab841208047494a9f82362a741e480f5011e297403e8a75082a2a7a551c3c9153a03d40478a5d023601f453a849b0876460423e8a9fa406314254ec0f50792023c08d807d14ea211c24d843b123b4b8423e4845923a21121acca5d05520a8c15682ab033a266c1b288b1153a17a421d8358953b11f48c085029163124c4588498951b0d7c1b4887094eb18cc7d64a5d87ce463a525c681051208648dd436d837e0db2518c223013527a610c8ec481633f4c0588538932f12bc32684e492c312bc27246b3830206620ebc6770d0e40ac29b845925fe1e4a070c45b18b901a6034814103ae258405d81d30e9204fc01f80e10d1634ec62e845b0d6634da070cd41177a2eec94b80e11a6d25860eb8961028239724b0c961011e05043a4814d027e49b4622906292c3265c4f4860b028225844cb89e903ae1efc01f8dad0772103460c49e98e9205044f44a218b561b8a50fd1092329265e4b0874903ae050401f8e3f143e368c20691a7132d287e51a899692c304fc0a681410e9225844f4cfa51c9d265e7d28e3892c300fc4b086b31cfd25864b0803f0d670ee43594961807e0ee44b08ebd081230624b0d07112c245b46d241d780d205040a780bb027e075c3788d3d18b6316408d83c9032e067c1c3836310ff3e447dd41d780d2050409f8d3907f6046c1e4924b19da46f443f807d033e0f9c1b1928d244647ea075cf370ac61b9c0068f4a80d305040a6813f0e92075c0348e45132e36a420c9259011e03ac4f482370142313c4ffca3b021630c24f4c9ff0b9e41bc62e40eb811e10641c487b7033603ac08e817f1456313c51d49978d164a341f88c4f011e46a2034c1d70e9201a40a0814d017604fc9458eb913d21a2c62e844708b6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x184c14c88d0818f0ae412f813f005a0fb41ee839b003e00c419780d5091e139406e888104be04fc00f832f00620ae406a848f01ba0f741f684e50736244c4ba80c71c22131c4ce40d58aa2097c09f832f003e00c406a88a7005a0e6c440c8811da5229e1f683dd09c5220612f8313073622f44dd455184be04fc197801f0062035419983dd0736217448980c1061638141a3884b24a625dc45b432f837a0ae641482b9115e22ec440832f04e2187c46842b9866602a44a382b90666251c457808f11a2186c49f85570a921542440c25f027e007c01888a7110122be0548333115e26da15cc2b91295229e19980a9101e09c430f88d1115d220606e845f1101220e3178649011e26fa440c25f027e007c01880dd0c3a0ccc01680a90d1a192445788a712750cbe054839f07360e74362832f0c3a11b4457862f0c92023c417432f84be00b44418697065e220445ec25f027e0fb401888b70276494c425432f84be0e6c3a6802d0736385434b825f027e0fb4018813b05ca0cbc929820921ea238245bc39b0e99220e12f813f07da0f7426f488192f2031c48b42a9818e384212fc881110600b4054839f0736097c29d861b0551097e45b8033003e06dc0da87f9005a22f41a0825f043522f644088bb91060aa405448b7916e22060168033003e220494a87d5873e0e6c3ea488191020fb41ee8fc5108e185c26e45eb8066007c2f581b6916f220c3fc802d015220a4365882d01520cfc30f88eb115f22bc4d086c5133122be36786c71381229e361894e91070ccc4074881815200b4440839b1da6198476748818ff200b41cd8033003e20b434b833f06821c9c0db46f587da185c9904615841248021b0c3610471040e0718102866700b405483ed073600c437a86151da60e242eb88a7115e0ccc194833b02760fb4946839b003e00c444087570e99220644188810d9221f2457c02d07363b4c1048802914f0ce419e8209115d185616983eb0dea185419c839b08e6185c1ee83ed09ca00c4194813b003e06f406e874d0ff118562398615037a00cc00f81b68deb0e6c37a8261005a1de440146f5805a22dc7da82d30dea0e7c2d685450736086c3bc88a6916f0e7c2d68545005a173c37a83ef07ca16dc36b88b5957620923dac6f10ff11bd61cf87350dea098c2e7477984123aca2acc8bb12c615644d5455b8c3a11b22aaceb905be394229ec53d138a1b1c4ce453d8d9a1b044d042a9855226f4367899c8a33247c11682231b5d0ae6364893a85531b2c561402d8a320ae429e85930b1600b41cf8033003e26c439a81b2805b14f42c58593011e14642aa83ef07ba0e7c019801f005a0f9415485570ab618bc32486850ef211bc0db455b811e02a42ad86c50d8615444ca839f0c6215143bc85ad853a3db22adc39f13721cd445e4551873e28e44a142a98b16023c054839f134a18c42a085450b561de414e82a9135e0e4c362893e8a7b0ae428c80a9073e0e6c29e81cf0aa215042d585bb0b5a156c3da895e8ab715642ad89a68b5b0e7c2aa8519057214f42a885410b5a0e6c2c788b511e623641238e82916b0e7c28c82b90a7a15442a085bb0b56073c054855b12be0e6c3dac3cb003e009c1704551815226c44da86c9132914f615c8519015220941cf8541073e1cd42d588b711761af445e42b9873e00cc00f81bd0a7a1cd415c81b48a7b209428cc0a90066007c04789590aa2146498681b70f2a187c29e87b5116a152436289af11a318bc32489be916b25642a88519261a1e5441447b5928e152449f453d92b214642a8930d0f2a2344019801f036e155419b8ac112b914664ac80a90b262b1428c85930a5702a4019801f004e00c441686cd11ad09ee15b827a8a3314f42a882190aaa22d42ea86f5035225644a3893f0a96146429546f584ae1d2c8f6452b8aaa15dc1f783e5108e180430b852b0f6a1bd446e86d704ae16da46ec8fd125e24cc13f8491108522d610c855112b2155405488dd12ba0dec56488b5001e3dba564c3c91ede203a562c54913221b244d548d191b2152446848b5927e152c497455192b200cc00f88b50a9a154494a89a6916b00cc00f88b50a924a5445b49598b1e2b144ac8aba958f08047414967905a1af4414495f92be258c35e8966958b47042c5858f0aaa02a4457820111b92b060ff88dd87363a0a457c8dd11b21b2446745558b9215542c58ac10aaa163c2de88af12b22b1255dcabb0ffd2b162c7839f0a82229c102895d87363ab24acc033003e17622aac39f0b7a150405489590aaa09842c98943136a1b344ca4555873e16f42a08959134a17241cd930d158a1e544d8855512ba07841e54ac58066007c0d9495987de0f744ac82150b3525662e4859312b12a8e248807492b30e6c019801f243a06cc1e5913d0f2a25642a4895e91ab00cc00f8aa28bd747040d74299853217ac42048af915e0e6c65648a791b223542a888a6915f085c1f783dd011e1de42cd85bd0b9200cc00f8ac10bb20e7c2a088af136a26f42a888ba915f0e7c2a080a9115e0e244a38ac38d9a2662457c0a90d960e244a18551115d2b06054839b03c2470413183cb227a24bc4af86cb12c52afe0a48e42957b0b7c05e4abb8aa220a255bc3ed07ca140a47ac03911e928e639a88ae92330ee476b47e78c620ab4158862f123102a6054839b156e) (ReplayFast.packedGroup 6 0xc436c838b0322064c09b86f1110a21dc431835d10f1030603c810507ba0f9421980c1059e0fb401686d90202140c09185bf070a009c04f8f4f0b8a1b841c5839f0e6a023c85b80e5058a06ac46440e5852a00b416784230d7604cc0724123873a0c1a080c079018200b41c58101064e1b641f783ed0cb61b841ee810507ca16fc2e2839f0e6a023c00f839d0062063c2718123120e17fc83987b4824700b41c5818f052a0e14211834704360aec7b28e811d7a23240918836868f0e7407a847c864f0fb4018813d031e04ea080c02d01820e2c1c2898f00f2041401680c1059e040436c86e107ba0f9421985c5073e1cd41cd839d0bca14ec1938347060e0b121a3c3ed07ca05e42814327805a03041c2838b05d10c1e23e82af10b50b164c189850a9225fa080c02d020a171406086e1052a0e142df80791eca040214ac39f0736180430186090a76269a080c02d020a030436c839f0e6a108c37081010267048c43084eb10a1048e099802d0d76048c3eb87df115a1ec414a8995134223bc321835a852b00b435d84eb09da145c45184c9031e2212099c9c109d62662080c3e5004e234c01680c10db21b84167810508461aec1cf8735011e01e4072c82901ca215c430843910a10396072810102470b1431241018fae1f7c4568f830f6211c428a85dd132a26841ad88ee818300b408285bf08460e7c0478079073a009c0ce81230dc618bc1b880c109d2436435181791e9e17fc30082f1005a1aec14a8307105218943ef87b10a2a2072060c079020a108c01685bf02461b8c0ce80c1103217141cf839b204e43bc2f286410a7604cc14a83070202180c30489a6860f0b1415f894682030a5401686bb02021894414410181ca0674060802d0d7601e41cd839d0fb21f7c3c08f8d0f62040405d849508da12fc18385170cde086c49d8311119d0a564218859107e20e417d875a826706fc1a34123820a00b4047807907de0fb41cf839d0c5a1b54091865b0c71048e0ce819f06d204cc17882d707ba0f9421983ed079212140f384fd055e0db2082c02d0d7600cc00f80270062048c34c8105064e1b8c245848511ae205c40c84eb05290db601383e5065a062c0df88d2852b131414a87ab0a250c9e091839f0e6a023c34c83ef0736007c01383e5104a205455a8077064e114c1b685b7100a167c06a8ed488a71a641cd839d0ff62adc076881909e63b441dc8ef0864f18b42544105805a0e7c39a86e109ca00b437082cf0246190c35d839f0e6a023c1cd8033003e009c01883cb0946018c412882911ae1fd416286dd0fae1f7c4568f8d064e0d6c3fd88050e32041440c4439805a1aec21c87f10fb60af42a4883d035a214a21cc643005a1aec193883506b620e421c87190b3a2134275869c86b7167c1ad4123805a114c09144a3873601cc1e54123894620c401686d5024620a440788050eb60c44186880303522022272c825102a12a62a78828894701e41f2802711a606fc1a3883088a71b644184439837e3ac2060c0c1073a03d4614847c80f301e4416802d086f172c0f08ab480f320b40168437105201e42e58ab480f3007c0138078886f20b401683af8c6a0e7c2e08541116901e6551807887472244180888e86b31fa421c434786de4be214ac6bf052907fe0ff9098866718bc98b430986220c22197c04107510c9e35f9306863710648854319837e4bba182c3fb13650ae630984a8847f0d9411f402d8cba00b2154c27117d10a8e087905484ff3cd479f427d807e46aa12fc0611c9104c610492a681bb103c25140d587723bd2062c1311f6d00b601680c18a56203a016c2b9005a0fb41ce83e501820aac151836506c60d7c06e8381134224ac45185030c3211f448b898d06024a22060c30505720b4c1c9801f006209fc19c835901aa0ce415c86f5060e0bcc182821905520b4c1ee839f0066007c1f281b50e6a211c2eb85cf0bca003c0f381bf23da4c6c21984e909221214060890910fa214412f897c8183031426480c11c390316419886f10ee21e4062827c860f0fb41ee884e84ff0ae413f83350bd509fe15c830504fe06f41a5427f84fe17aa182c2b90066007c154826104c606ca15dc2bb10d20c1c46142bb86360c1443942b9815220a43648033003e009c01888d684ff0d7c1638327072500b6054802d12cd03761f783ed055a0d7c98f402d805a0374248848b10ba12144ce81bd12ea262448984eb01ca031415d86f70c6d0376154802d0572258a016c2a901521afc4c8864301521afc313802d0c120374248848b10a212140de896d12fa09fc48440dd81521afc06e831908a625b218cc0a90d7e00b41d1895684ff10dc1348525228609fa06ec69901ba02a215cc9ab005a0edc1d189750c2e211c2ac42a991aa163c3ea425f81ca0c62063c39b073a188c23640c1875e24040608848805b02a419980c7005a037629e894f12961afc49d402d81ba0ae4316825f027e0fb41cf839b073a00c4309802d011e26fc372864f02760a660348e05028e37b2016c2b90c26037412f813f005a0fbc1ee839b07ca1a5c34688ff0e99037619782b904be04fc00f803101a9031e15c81bd0572097c09f801f0062031c06ad22101b9031e19980d5018e23f44a582b904be04fc01680a9073e0e6c1ce88a715b20d1c7c486171266132c15440d58572)) (q (ReplayFast.packedGroup 6 0xdf4544453d822214f2311cd2102a634a20adc08302b507be29c901e82b702bc047804f04260a240ad91650a623e6a097c72b0e06052425090bf145202240f78003025d188669c814914bd18660a48d388c1308046a846038a463272300c04b24f9070e0e1843e8bd7084c31045e98512058489845dd841e42e2235c1e102d91166100881e82db117c0b6415b82b63f9414941d7a05611ac22c9067080214dc0eb45b380b2169e87b88d2897b401c2f684bc8b4b166c0fe90b88b3f05843c98289021a3d1225ed007083e0db483885f125ba12f22b8cdb51fbe36521afc20521710d2e345816704320a241a5834d06be0bc22acc55f0aa30864955454f8d561f4a2a1c467009e45cc73990d48a831aac80b453d88c61b4a1d2c28902c244c406c802f088e0e943c9452d88b615f2173c15705ce04e21f7c56f07dd14ae2b68e728a2f06dc06083168a2b15a42d243438ad228c201ac0350685144e2008f5689fb04541c58161033d0416100810489f314b480f44f3811e43a2276c1650d1113960b183591efd137e79b81ba89970c3451344c9818a01a218cd22b063112a637f8e7e89473d9c24d4379893e14241bc91b0892315c441744718ae21a22229d3131b7110e62b583e50836166c193833f0d0e12cc97f81b6886f0f341704433879627ba1fbc41f21ad0f9620d83e487df12d419343ed848e2cb21f2c4b50ae60c9a1eec4ab083a0c9a1e2c6970767199453343af9e9a0c9a1d1c13f01ad0e7e1e386a50f66278425a84b32115036e1e3804901b50e7602083b909a90e6e8918088870b143c1b540db88c6045447b807d1ffe06b406d41d78432075c2cd401f803e2a821bec01f132d03be00f80ee8387007c0e140f1803e03c21b6c01f0ef90d7600f8f488553007c154435b803e40f21abc01f17850d5600f85b286a7007c3264347803e2b42198c01f0b4d0c9e00f83f686331e1c8d84313878e3e7a0fdc01f0b3619340fd430b89f203a2183d0f10f120bd638187390a850b4628f85b6858b1ca435042c18772496a15ec44b099d0aee7bd8af4853f1964177429587aa30d2147c3b7076509ee1bd82528373054c0dc421f8bd212f202bc057043e3de2139c1a5036d08fe381878905fd07ee0d981b1034a188c2ff41cb82aa489a0e2c56904461f1404d41c1838221520d5c16f0822052484041918c46226a09bcfdb0f0d04ce01e83aa824746cc1e7911c82033a1c3df8db681db17d43f94035803e07140e5803481d3007c4c392c90d69034615f83530f9d03361df842e818f18f47c840a9807e01a4045402d861a00b203cd01b1d0500ce01c88c119fd00c601e9328805b183413d87eb0cd9009e124837d1e45007e03c880f0066007c013803111ae02a4016823f0d9e04ca054c0c7005a03a426d8817073e0e74054867b0ce2033440482b701a20bd4405827306623e242ff87fb106218cc316881905a220a2068c02d018e19c433d868301a103a6063802d07da0f743fc84df0c3a048c05486830ce20334404830b01a3023c09b40cd805a031c338867b0d060e7c1ce82710bfe0a843b280cd08be033e316894c819b0fb41ee80cd01a1031e01680c7019e184c09186db0151033e0198031003e009c46b8079101e20a436780a9086e0eba063c1910152031c016839f0db61b4408081ab0e6a07ec03c802d07da0e741f280e90662067428180cf01da20a441887fb102e0a3c40c40e98066007c013803111ae20a4418880b01d220241ab82bc83f706b44fb41ab835600b41cf839b0066007c0fd861f15ae06ca0fdc1ab03f50a3e16082d0835700b4063834111c9064603c81ab101e064440e41ab805a184c091c23f1039031e03c80c7033d040603c880e818f048c04780330062007c01388d7035608fc0548079101e0bcc016839f073a19cc468862d106220a41aa83c5102e04440638100847f01e4407802d0d8e220c41841ab80f2203c016867d0c2602a40c8c6cf1051048e01683ed006241fc0914137806600c400f802711ae00b41f6839f073a0f9446885ff1062241c0748ebc82472aa43fc41018736007c1ce80310eae11b2067c0cf0c3a0e6c1ce84db08d901e603c802d0202048c11f41338c2620a2091c02d0c9218bc0e7839f073a023c2d585ff104a184c55d41019062040440e80a9005a1b0c15c882882031b7c01640e9820203a203cc7ff005a023c36f8fc5015220a4091807911a1048e41886c3103904161028e7e80f300b430f861b0066007c3a5833b036d00b603c801f004e0b841cf882d005a2ad42e285bf0a82209403c87ff0a9a2aec3ea8820820313a42758347103103a627787fa81cb088c1168db280f301e441640c1853e461203cc3dd020a0f94219802d0b7e1714211807907da030416a8491063201cc14a875518d6121c246811101ca1b8c07482f3101e20a408090d10eb6063444540e987da0f9401880e9031a048c43a86f10276445c81341239052040601686bb058218943ef87b102021d6c18987f8820300b435d88ef11d221ac265851681d30fb41f284ff204e1ae42f2828f020203a449b898502462412080c8931116227c1d1875a81d300b435d80e9026613b428a81010f5e25c449987db05821892099c93b13322424091c30d21a1040601686bb0c6e1e5c3cc888d0f5e145449d827b1211039601686bb07da) (ReplayFast.packedGroup 6 0x4704420811f00f600947d340f78b7a2034134840320760ad407b85ab0b5e0f2c40880e90eaa208a07bc269207620341e584030ad60ad42cd81fd0dba11942de82692076100c2b582b50aa218b40de86e908e60b4c2f285e70c2e07645ec839314fe064c0c7823701ed1ba681d83cb0c851b7677b8ed70dba3c1215ac5350a5e09a481d83cb080620342de8577056a204416386ad8c5e1dac19842c7904206f4239802c856b14d4297852308060db43b58bcd195a21fc63942698ad60ad416383cb080240ac7c5859b043219ec134862f0b5616bc0748e730d5a1182134c2c7079615ac15a85bd0802166c10c81fd04d220343d58f6f05961f1c99387f303aa1ba23d5c80d0f5e0b2a374c6e91ad50b1e13482b5058e132e40685ab26110b1e2658269056a20342de8821103215ac5d587ab059e0b1c0d847ab8dde1fd498887aa9043119440fcef71aea3a5c40ed1cf1bad203e1b2862f083e16c4052843f059e0f32265c269101a15dc4078269101a132c40cc1fd0432119416544cb8b7a203415a8f9f099609a42b58bab0c86205c52985570865205e16487f48e433df455345459d723af436e8eac85973bdc77f8f05103a3b0a134c2690796122c8154269837a0ad440685bd1f3e1514425881f03fa086436b8269083e0284165917711a60874186881884d3289c1868269192a36fc75c8ebb1d7a3ab43908d568a8b3e7c15a880d0b7a208423985e7102e08647b785ad0a8a208e52784330a9a294240bc56b1756205a410c1bd0c8720342bb802d94aa289c52b8a410c861b04016481f837a1fec0d885e50eaa1ad240ec153081242e240cce7f122a355a40bc1bd0ff606c431d87f489972e2c5b984cb0d822e32406c3b71f3e44f2306ca570c1a31ec5ba42b58a4614dc26582b5227a0f2c2c6880d1022119440ac435066111962328a54901b0ad429b913d079615dc406880f90960c3a406c5230a6e132c15a87ae8ed30a041a2460d970a2e0c35e8b8089973bdc77f8d751dae2a7c7824301868a0bdc18042b58b1e14d442082b508e606f429b913d0796148c2bb84cb14aa290451382f3068a1834425876914ad132e52a8a4109960c023edceb91d763af47568041250a46e2078c0f108f91e860de847305ed0c0675c8ebb1d7a3ab402091b88207203484d839281ef03dc0818301090a277c75e88230fb6362a180c7a110461f6c55c8a27060228ca081c9e3145a271c0818a5a8fb71afc5178301147d0c3e5198a4114aa0c3c52942db8fe608043ed86cd0d7e2c0208cc1e305020e1c08c82da901712cc53c480992ca1afc3648ade900b0b3c3fa47fd8ffa20aa123c24d048e28623eac7d513f11fc6032883b0fe1200e49c92a318ea1b3c53847ff94aa29343668a408ff706f442381b08fd31fa450847f994d61b2453647f794c229942a48a628feb1d5406081e71e4e06fc2db47f38fe6142c2878e9a8fe73a842868e988fe3470441347eb877a41aa3c9c7931d711f563ea89fa8fd328143658a128cf7020c33d46498b26164432481b0885f10bc75c47df888210f424a47db95e229dc585810315611f66287850d1bbe1a7477047d795322a3c54982fb15211f564f5830f13d91f3e0cb92d5033d1f1e4fd931d13f11f164e789d713b20c3c4e847b586e203a23d9c0410f8d119652986bd14ad036623280d88f63260463d8b950d822de23d7d2a320251e863d08eb88f57028451d47a186123af476187998a1a2932186ca25147a0bec1868a228f2f4a8475c42fd9d86054c17e479382a605347134309877e0ee46aa42fd828e39d217bc2f715ee0c245b182fd16d51e0620492d085ef0dd417b8af68efb19644c7476583061abc280475b8eb62b2a0a8c15111951d7e1b890f48eb72b4c3608ad48eaf10348624721881a00e428483bb1fbe45e487184df8f0e137c8e8471991b6364a37bc053077600e483591ef20a11bd60a486ed8942240a372c1510e41033646d80cc8dc3054c70346df9ade2ee46ba46dd88120e7236dce4f1da23f3470646d9880615ac34586d28443088449342bd9fba1e8415e46d584162e8a369c041081a0ee434e897317911b4624f92ea8ce3053c33846b984160e72351c3b911cd1a7602083b924f11a2672e90751c3519f674891bf1bf504be09787888cf705a437887f68ce710242068dd0820f012c1448161020e44ba338c50b093e232a337c11b222919b634580e08cb701a45428d9684ff09fc045464d84322f3a324c35308dd19062508149231909fe13f870081333cdc04c4271894a09c2318c1110c6118e62018c0286431c843af83208c6f01a40a38df08c6b00fc93d4433a27a10ca27cd1e303e6044422f867f25b509c616f90fc83b3100c22f91e303e604440ec80cf0cea19fc13884ad037a126c27c83ca8c6308642f4802f1939072e0ba81ca8a43060c3154451880215ac806859b0b7218d21abc357200d07ee200841f010214dc2b5859b06a640ac228804f08c214840fd4469941a28442a48557141e279c318851f01821d5423443a582220e922fbc5f70bca11b22aec20120961c2448586ed049e155c2a6855d1629087e10f86908c6b0d4c3484633960e15245824135804604d2313c36d003e29ea312c03d215e0ea2290c0c10eaa0694290853f08d30c5c0db41e982c6044402783ff08d207a44d480cf1f72))) (q (q (ReplayFast.packedGroup 6 0x8640fe8f9f0dd20d7401392e3039e046c458819908f204fc628862b053e0b4410e91c4816b02d42ff41a9804e01ec00483df0836046c492852125fa11e4628407b823e009c289807a81ef3bdc6eb82fd081a169203dc1a9023e009c2b5800904920d742cd87ab043201941ad841b00ca0c9c14f811b00f61ebc0ce86af061501ee1db81bd091645c403d80f68493009c08f8595047106a6013811f0ad616f47cf82490012106c3f38f1703fa08642ca822106ba0194193829f001201941ad8f9f023e009c0d486af03060dcc3068f7d0aa509260de811b17d9088677b8dd70d3a3b5a0d4c047023644a45f68285050e06f425182a8823f009c00490710a6e15ac2c680f90fe21eaa084d071004d03e629a85370a5e002420d856b064e0f942598361101502d60f181db18a24b8c7c8810908f602d407c4027801215ac013808106b6047c1e58401205614dc7c5835d0b36123410c81690d65047e2de82210eaa047c0048027049216540d4864306da060420d862f0b6213dc490843e849300240c085bd0eaa106c2b58ba70a0e092440b82c90b6210fa124cba71f360a5c2d8901684430024013811f049216541ae8219003e0bbc1b68f9f01020d6c4068181044206f43908297228a0b4412f82b685a31abc1b942b782d203dc3788a97154a0bec54d4221804e002408f8220849306c41e681bd0e420a5a110d17721b1047e7cf8009004e02041ad880d0a461634016c627179a32b46618cc919c600f428788ec804f00242b58577004e0f2c200902b0a6e40ec7c5835d0b36122c10c867b02d21bc496f829f0f89009e406856b1f3e047c2de81a7148229545278027140e08642ca87ab0dd21b341bd8220804f00244068a55148216f420d856b0aee009c0de881714a616c43658a1b04923a5a013ca5514820c44513802d056e16c450d8351004d069e2c685350a5e16f440680090aee069a08fcf9f101a15ac08f8433058e16543ff87aa858f293c0d881bd0aae294a0d3c2c706662044198411f8a6a203400485770b7a047c35782c6823f00242c6835d101a15dc08f81a7037a0ba418741a78b1e14d42de8f9f101a15dc163889505ed047e2c685bd0a6a14bc40680090aee069c0de811f061d069e2c685bd0a6a14bc40680090aee458c08fc2c70d560ccc349834681ef3aec7568fdf1c0d01ee0b486f10fad00262dc811f207601ec00480f700b2107c10c81fd0b7a1b744698c170b62401c092862d07261eba03ece8d0a1a3a42004c11f207601ec10c85bd023e07f418f830d080603dc2b586e905a224c41ba81fd0806046c8f181a701121c244858253039e01f41db858f00110c7e81d86dc861b047c2de807b2076100c2b5821903fa1ba4168837b148e290c36486bf148a29240de884b06190aa608d84988013069c04482a90e023bc46e680091cb90aa633985a4834f051c0a68dee80f7047c20185bd0ad6166c291852f0a6e14d403d836d0ed632b46398c15063d01ee08f84030ad6166c29b87ab00f612043fe88150b7a047c03d856b0806166c29b87ab0902125c154810480f715ac2de811f0806166c29b86e90f5603dc0d3807b055248b41bd820515fe1b2457e42a98a6a14dc297840302ca21ec271843d095e1dac2538cad0db2330a03dc4030ad6166c29a852f0c5a1dac26e848b00f5069e2b585bd023e100c2cd85370f5614d429780f7034e0aa21b0c4a7195a1b4c66142a991561ab43d841a78ad6100c2cd85370dd21eac29a852f0c5a06f48e0876b1ed60bdc0328331243e09a41b0875a823f03dc0d3811f0b2a12f208fc1a7043207f408f80f70a261b741f682d107663bbc1548ece84433ae46df8221085d0f8e4f28e8e86cb3a347418c690d450cd60a98ece85a33ab475c82a98ce60e720d3c11f01ee16f42b5859b175610040d3805911a608747be9007195a31cc6618cc9199e3054020855d237109a65878afb0d822c320d3c11f0ad6166c20080f70b7a069c2d5884b04d24c6c2f287fb06ca18bc5d3824704721d2c628859f153a0b6c3fb426985ee06f412387e9020a167c1a4813f02ae0b6c10082d08473011c21b41a78ad6166c2008bab261e0f8c023823904d20b2c0d387e7037a0f8c1238497020a0e042cf833505524c0c10085d8847315ac2cd8401261e011c12387af023608e22ecc7491bf50bde17b91631d5a3ae46df81050d390fb63ec922d1de23b345d18eee86c331041f643019d1a19f474742db8fe608043ec8ef10d123732168ce8d1d0631a4020836a859715ac0db863f05a109a62b58bb1079a00d41b085b6848f3bdc77f8ed71e0a09a41658509093e4bac2cf8e24847315ac2cd8401175606f43fd81b70c2e147c7a185b70ea208e416d836705ee458c7568ebb1d7a1b4470341ad9d2e080436e411f8b1e03dc08f858d0979047e29a85370a4616f42b5811f10960c040d684350b1a1eac3fe8330835b148c29b853510960c042b585770b1a1eac37485b10fd208143ed9163035a091c3ea411f8b7a14d429b80f70ad616343d586e9023e080424bca1114261af450a411f808e470442085d9023e417a232c5ff088210f424b4301837a210423987a10ed2119418047ab9dee3b5c3698dd68dd33a3474186d31b610b2e48e82ca88cb4a147564443888603c215ace4f028e3ab2134c9191ded01ee29a8047037a) (ReplayFast.packedGroup 6 0xabc515402d8ce63bc42088dcc805703bc0c54027829201a46f7401982a603da004c5b9003216f429b802d0aee255400485930a2614dc0278f8b10be06c40db82cf034603043aa89a2803315dc4aa800900ca1a2c016807306b6006401580270b7a040a039c57712aa0024032868b0cea00b415c931b0b7a164c08286dd142228543618a0a80cb019403d90710aee25540048065010201ec2c5802d0b7a107c15c856b101a0f2c2c9859100e60db400f81a301821d540d384b3032101ee2bb8955001201940da857712aa0024032858b005a16f420f80810ad616441b68435100a01ce2c981b1066e1922032c02d0aee25540048065083616f403980470b1601ec0ed8593016a0cdc165862f00f902d62c982570e961f4c23782ca80fb011c3438677066e0e0413980b480f7162c02385930b2201f2039c5bd00ca106c2bb8955001200b415c856b101a0f2c52988110b16293c2ab89ef059e3dbc06087550fea1a1c33b8f270b220d1c739833280cb15dc4aa8009005a16f403980270b260194082824707da282a032c57712aa002401685bd00e6011c01380650b260ae433b833d066e0cac98d81b7059600bc28f83e7027601ec08987f705b606b203dc11b09a501ce15c857712aa20341e58a530b16293c2ab8433059e03043aa8f2722d100b603d80270aee2554004802d00e6164c289808106b63e7c1db840106ba16f42bb895503f641045e68c731992313c0b581d50de901ce016903b0ad600b42de807b08361f9c8158f9f0916009c2bb89550012164c03980f9034a4c944004073805a3e7c2bb89550012009c03d85bd009e100420d859300fa034c039856b0fce4b8c0ca41a5809e03e401582d9036e1aac1e040f9809e100420d843908a1034e016902b1f3e122c2bb8955001218742de807b004e15ac40f80d310064b7c19985ab1ce500b603d857712aa0024016868b06b616f4082808101a60882016c07b005a41c401680470b7a01ec013857712aa00242c9859100fa0694016857712aa0024013807b0b7a011c2c9859100fa1e5407c862f1005069667180f9823606a203ec41b0ad606c40d9861f0fce00ac0d283ef075d00b62de807b0836009c2bb8955001215ac40683cb005a020403e85930b220fbc19384b301f203043aa81a30322069e2c985e70d0e1cd408286331605068e15082b103cd06462ff8e730a7e3df418b8f9b052d03e61e58aa7079a3df414b407d837a0fac3ca86130c9a06c43488599003d00b61e5880d1482207c2c9802d00fa1e54529407d8d9e293203dc07b207615dc4aa80090b2601ec2de80f9004e15dc4aa800900fa0c4c20f85bd0aee2554004856b0eaa07ec87a82a10fe901f6289902b088e1e547c58755060243d44018ef7103a35d203dc57712aa00242c98027032216f42bb895500121a2c07c8795020a1b74201856b0b7a15dc4aa80090d1615140d1807d00f60dec31785af0b5623147398684832315dc4aa80090b2616f42bb8955001203e40c881ad034e04140e0857712aa06d20e0c795101a0f2c3aa8b0715f243d43628b08834f06440d3857712aa00240dac5910979069e2bb8955001219dc34385bd0322107c07c8795004e15ac1e5875521ea1fd440b82a105aa3e6c2c8836d11a63df47398464832316f40c881050dba15141f681a386ca0dec50241918aee255400481a301f20cfc2de8191004e091c2bb8955001203e43ca88030ebe066a0d1c57712aa002407c85bd0322011c01381b7034a00ac2bb8955001219dc34385910b7a03e43ca8027048e068c2d78802834715dc4aa856b0fce0c9c2ff811b0fbd06463ca81cf101a0f2c3aa90f514a6290452b86c51dee3b5c6ba8dd7023f00f446340f98aee2554004859300ca009c0278d03036206f42de80f9020a144c027846881f315dc4aa80090b26019401381b1067e3e7c82b902a80f70dec57e86c3160101962bb89550012164c0138239005b20341e582c713dd009e2bb89550b1600262dc802d00ca144c2b5806500f616f40168009004e166c10c907103fa0dd4374811b01f2073c0f182530f9e1d0c09f902e81f3009c03d85bd0ad601942cd8219001200b483887ab0836068c2d6804705c2016c8bb8acd0f8e4c9c3fc855714de1afc53840f79c8a052475d4065805a0024838853700f616f401680270012106c2b580f90f561f9c29a852f0ad6019420d81db038218fc2a785b70d5e02d203dc58d005a00242ca83df08362494290823925c62e1c628402d901a009c004841b0ad601ec2de80f7003e00b42cd82191ede068c0c09041023e0f2c815804f1f1611840c881a50369047e10c8f6f0e420732016c08106b6148c29b802c81ef01ec2de800906ba2034013841b0ad6047c2cd82190346069c1e5903b1f1603dc0b486f107e9069e7cf8a55149a294c36487aa834716b423986d705a6179c7da9152823f14dc1e581a680f701ec1ef8027001216342ca8181101e405a084c18109fd01ee20083cb101a009c004841b0ad601ec16785bd034e16547b787550182079c3fa8a07149e3c9c0d181bf0d56294450d854914a606f40f581b71466006c92982f080f710041e5880d0b7a069c2ca81b1037a132c41040278b720024084856b0b7a002420d87e700f6009c08f807303534b8c0ce411f8ad616f4004841b023e06a42cd87e700f6)) (q (ReplayFast.packedGroup 6 0xe3c4cd819f02d205e40bb80c701e100de01b8e8301ca02f40eb811b02fa04ec004803706da0bf48d784fd17ba010a05ec36d023600dc0728e7f0276002402c808f00820544201867f1262011c092807503b603bc05e8c3e82a30db408d803702fa0bf409d800901ca01640478047024a01d40ed815118fa03ba0a8c11b00b2011c03a81db024a010473f839520e208f40a88c8101dd054624f850902a237ea11ece7f20e20c3c6409005191905f601b8e8c827700dc0728a351d05039607280371d05039609d836d006e03941dc823d00120b04525857106da292c340821900120b041c58041006e023c206913b1792496c3c48523088e1c0c987811b019e021409f8349069a21941b48281056605f4174423d806e04ec072823d04a208242294251a4d23a4a072c36d1b66094400482c114963a7c74c8dfd0826039483b91051fbe152c299870884a3010474e856504120c9209dc13b006e39fc02083b904a20024102927909aa0b1e2058dba84a342dc11ec3b9008249e43758452827700dc6d98e7f040a0b8c8ab8e9f0e120024282909d1d3900de1289071006e08f409d8cad1da20d5c20484591da9094601b825106463702128c03700123b4c165823d806e3b32077c11b06e500de020823d0f7e03bc83880091c6e00dc1b6813b0582041426a40ef806e08f43df840300120164023836d05c219fc16081db1d7203bc10583e7027618a211ec2c704a208f4020803706da174416082d885eb102417a42d986ba3754082919c858f1d5c11e42c1880619fc047821906ee46bc303915d204e12bc2568ba70dc618b42af4251847a00241bc8037047a0944206804106da454422382c084a3002485b869c847b010401b8251047a0b1c6ee820101ca0db42e8867f080624c46d591871d72059410c8a4b25162a0a163c2d904a3002416341d782ca19bc1b640cb841e228201bc2510196075c01b9071235a023c18b810d195a0c3a01bd07100123b4c01b8ed083af0db406587bf001241c412881d70eea0c2c186866e861f254c0ed8059024a3eaa0ebc0cb0f7e0024128836d03ae41c43df80091bee0dec1dc8fdf1c45075e8388df7249213f418740cb8196075c6e043619c1a47dc76b41d783ae032c191c2b11da9075e0658dc104a2032c00482391da5032e12880cb06460d840eb8de086f70ee422c432381960944004860b1df5021e107828b010d032e128832306f600243ab83b91fbe032c22c8da086f709441bc875704a10de63058dd286470c8c27e836c86c3391c77e432386f209441b68009020a01048ab87030f120c8c86f83b924f20d82191cdf706450de6128806f2189094612886bb06db175c19bc0090ba90946047811b04a200241b68edf19620cdc02c8378866f002419b4379808e049417081db06e50db61b6805904a2002408d808f0baa011c09282e103b60de41058eb9235e13f40ce88fb0bc617c423680ce86f342941db8059024a00242ea811b011e0de41bd85df19d60dca1bdc059024a00242ea811b011e30ac1b94379a14a0edc02c81250012046c0478a4b24921e5c3d98447019e0dce47d8c9f26090db61288dcd00120b667238ef484a30b1c766412384a2022205acefd016a048c71142b5856a180416c43658ab6187494940439d063a3c71d8dfb008605141c58e7e86c337046ea8da9231243c46e7911f0f110d761dc8dc08597370420682ca868f0e1c1c082b2867f08e46e7433d9b5208e473143379b860ac476e433387fe3ecc8b9428b83f61c2206cc28b01b10cc6250849f1cc102d621687890e06337c77e91ff016a3b0217ac40d08990ac611584130ad2080417a87e50e1e0ac2195c32b15023aba195c15315b50c7e18f8eaf028e394a18fc153157d0c5e7688ecf0e3e3832186c13f06190c461b591b30dc10c3e1858019061b42ac87f430b8d723aea180c50900320daa14ac20705290bf61dc8e8285ef1024747871f1bf50ba67418e8f0602112c6fd42e587b60f9c30342db9cfe3a3c1f1866906f10b66756814d1c1907ee3e481fa85a3083c85d42cb81e63702163cc091de50ade30a8948856300047a540f18936126421d80f0806f10241078ecf0a12127c8d891b3143e06e43c48e0d006e3ab4381810d05124ad404481491c9d03ae07587ef09e242b2154ca1f0f12001c7fd42a59c4602bc73242a182c224b2143c03f1a4909ce10091e484bf00fc90241b982a646d40dc410982ee0b940844257805a03ca124c41101e5006e017801a848f39843e88e1e819b03347e44239881a03ca110c67301e637420fdc5630456104c39286450a9a168a0f5c041041e326c8ca41e38706019451d41d78402102c1ce41c5840a2af20e0d0ff0e0606de3c487ac836b130482c41b18ca21ac43298326835b1a6c28a409ba42a026a0d4c70321fd069e10588b2817b051c10282df230e022c10e87090e024c147a88f3502d602f20d2c1471fa9068e1e790108323055c0ba83890335062e24f8395081e071209dc3b72149038e1dd88e681a3038c068413982c607cc08882850f9d044e30987fa8213055c09c41038efa0ba4041832681a711dc0694027804e01a470e40f987ce0c2a07bd2250c4503be80d85b281a71074084401b8036110a060c4b50a8102d689281d680cb0a94032407d8a5e14aa03dc03922f901ce35d8ad880cb) (ReplayFast.packedGroup 6 0x4be81d8f00821f373c0728efc81570a6c1324049a04e16d43408348800f001c6a480070156043c7418039084600247498c73011e012471d8149145204dc3818e970f1204bc0c086a504df1ea406090cb13c2095e2598251809e2a2429c847f076104be8d88e90809300e421180091d2612fc0978c691d22142416d80ef0091043e0038e83000e02ac74a8039021e3a540408251083a12dc12b8f991d25095e639808f20b6405481542519d2a4a74748850908160122055c00708463a0c6d880ab044300240b98e92825f108c0048e931772437c74b82211bf502ae01c8db1226a3a5409780ab021f043c71d40aba1be37ec88280ab0e0104be01c80531d2214240d58e3b253a0122087c23f1451016e74b8661029238fa021c40d058d001e02d8043025e023c0038423001235c45e68fd11e52430c8c5802302d605d434f83311a72082414a87d11aae349408785e8800f04bc047875d1ae6001c69c812f011e094412b8d71009e084c137850921d235ba137c209029223342b184a119460a3c249425782921284211880d2056171c2238d750a1e1222128cd57047b05242508250800f001c5e681b8800f35cc6ab8153047a35c48938007007e31fc69290df1add08f66ab81531ae6108c10280890e061e2440690f0825f08f412b8d11025e143c2e08d74825f10340978d3884af08f412b850f0a121b7a12bc23d1a22103421180091ae246cc2168d250e1a1e2211ecd7304ae08f468842578eba095c28785c71ae9095e12b8f8b1a49095e0a788df076e3e7a11ec7411ae104be11e842d000e04ba128c569040a0b7c1ea8f92847b10b43c48703145234e2084cf37045a481c136404380b6010c08440b98cae02e20f6c039224d040e4c78657020503be05782a08087023c077804283730e240ba8bdd045e042c3cd802324a903be7cc80ef05fe1e243818fd5220a054c7038f8b1d7d03be874819103b600e420584bf037239842848f8b004e0daa021c0430072449c0778dbf05fe1e2429e8703220a366a077c039224e158c20580ef0a7a0efc17f91d120fa1e243c687870e061f2479b91050b4230940dd40ef992a324407740ab9e6e4a42021c08f008607b411f8d931faa44146f781531c3e02ac70341d783ae38820f6c04d0222118c7f08f8b03b7398c0dcc71905fd010e01c840b0a1206e402183110b3a108c10b804f20563e7c4068f7508fe122c2e38781172238946cd8c25016d010e2058042837300e4026811108c63f847c58dd300a606ac731410980b604240478125047a07b401c84090a12127c0dc8ec103b639940a4836a83b7084c66f815b02ae076c711423d9e0e40ac7c584471c4643a48df8f0283db43a478141259e5205d47e88051218608cc09285c100720efc11e8f0503da398211ec039097e10248e68301039e24a2092cf2902ea430c21180091e024acc7314109824a042466c81731e0e337405b85c71e1504260b984230012334466a80b70b823c2205bc3bf0072103428785f921c64b3c26f40ab82f212dc929904105ce02dc29c8213096e04240559252824b108c03d81251ba908860a7813683db052409b41b9842206e20d1d287193905f61099280826f143c33081a30709049601c85650412244433085c11bad046620490ea81df00e4029840d077e49448e6907d0f121e1c3818f37220a06ea03dcdd50012374a02dc05b1abe01ec20584bf08463ab489e833506bd01ee2118ed500121de44a487090a0a108c0048ed30bfa3ab202dc05b011e0464109842315c20e2432e81f905ba2abc03d8d0f1a6e10340a480ef1aca00245258d671ad215a409b82f881df15941049087000a244203dc07b05fe1e243c387031e6e364c077407b84260e240fc82dd15c219740b080bb084601ec00485eb039e00e41df91d10072371c104894521b501ee65d8cb91b92396420683bf0292364c3808f371fb601ec0f684288233357c01c81190512084c5708569084644f41e58ecb10263b4c18c858b1da210741374119995a084c08c405b811e088402d8e0d220a1c0c3c482ff1abd016e109805b195a04668608ed480b7016c0be84bf0e9a44143818789007e04640928d0f081a0e142e08d68824b04947cb91048443016c10981571da638340edc209029e272a0ebc23f220905f670a8d991a4605ce1048151881a436a092c40d1b8104666b392511b910396811878f05fd016e02d840b01c903be69b90231b4d03962e3836081731964193405b8846002476a4049a36637ea010c0ef006e00841b6808f0092039401b802106da02e402d815105ee3a4205cc38b011e0ffc34182e522a2181c1f884af017201641ab812511a502e622a80b880b700dc28880e502a200241b680370042023c02481190ce60cf40b98efb00b63c020b9c20f067e3fc43818789236208820a8c0370a223a340a88ef5056237320a8c02106da00dc04780490012373412b8ef282773f3c3808f8e81731f9c29c83ad0a86122c51040498092046c1e38a75073e060c97180b88233055c1c5804902360f1c53a886502e605dc62880b9a25218f408c40358a36151c01a83b5055e02e2092c62d121d03be2e88313006d039606d8036818f248c1eb81b8817b0a2c168402186da00dc047802080b71424021d1b31c4100861e3811b14ea3e9402490cf0042134c06d805d00b6)))) (q (q (q (ReplayFast.packedGroup 6 0x38e0188019000e0ee407140e582aa23c2071c11901ca03dc2118009020201042118009024a3af428480f901c6312c09f80af0e750496211800902a603e207bc0e5023201046b6864701ee108c004812f024a355a097cd8923fa37ca092c395200a35ba072c11908460024072411f85be08142b482c482331884211800901bd04066ac8d8320da344a07cd0ff03821c0c6c190211b11039686f80e381ee49740e091fc81bf07046b9407fa1b2037c0e6806112b500c66a48019800e108c018801900fd02de21187bf226a469c749405b82c604448f4404388461742018c019008600c4003842300121754211800901f2016c01e83bb0cfe497c270405b827e0eec7ae40438846002400c8e950816006401883771cfe001c10285da8063006421180e51d2e00c43f98007007a0eec0218ea1081245e43c4876f0752016c21183368087006421180e51d2e00c43f98007074204640719179016e010a071c423081a102408040b7807a0eec1d083950846038c8bc87890e061dbc87f83a909821dec2bc8453190e320c05b41198032108c072833680b7149c751403180323a3c00c80e51d2e001c1dd83a108463f7c28781190f7e101440d811f07ca016c0188e0280b7049486f811102c203644e9868d00b6299a092ce97078a39fa08fc4230ba504662118009000e0eec7ef80191bf60064003803d21be3a54287812f029238ea07cc40b08123aa2072c0e50032001c1dd80f91d1e292c7ef8dfa81f300647478007003239fc0a990ff0e061e24072842300121eb474a40e58032001c211807f8f7e3a4c0b98db0806305cc6ca401980620064003808f00fe43a4211800907760e842e383cb01ca3c2c3cc8f0281cb0eec21180091c6e171c201842b0bb61e240fe8703110e43fc345867511121f741778a5714660c0c9798ebc818b08c45c7407f80620064003808f00fe039475b8f0119ae102406282c081cb058c22f811103e63e047dc80cf050a078a061c2df040e379203fc4f30063006400380e508460eec00a800905ea100c01e80310bb610ac92d81fd0f12111c381888721fe1a2c87381d90cb500c61dd80150846002417a807f007a1bdc8f981fd01f244ec018925b02321e2406181a881f31bdc0fe840307761eb43c488872452136414d40e58032001c1dd801501ca100c2118009095648a43c487ad1ba903961dd840d002a100c25592292295010e65f87888033001c1dd84230032002400a81250846002475b8efa803303940218007011e03e408f815107763f7c01e90e91c463c0c8dc92450a461e24381863121fe191c00c4151807a102c1dd83950f5a1e24381876f21fe06d41d3411f9e0e03e421181db03ae04440ba81551fde173207ccefb1dfa00f41dd83a108460f2c3d686f90f16148c2e386fd042a2e9477f879b21b21adc8ed8ef881cb001c07280f91baa0eec66c8fdf081a47cc37b81fd0233103401e83bb08562f2492d811f00621e242918447039e03ec0dd8703176230e487f804b074503e66f086f7040a3b1c1c4840d0776477a072c007007a0eec1ca840b0f5a1e2492d870321fe06d40728dce80873adc003c0f91a9203e4741804301f2001c08c8467083e108c0048081011e31cc7498f770a621dac104815121b5046600380f91d2a3e64119400781f2001c747404381f2010c6d884230441010e07c8043023243ac119d03b1d2504de0b289b28233108c07c80071b6a103408c800921d63a8a08cc00701f236d40728ea481f303e46af800701f235b40478137084600246b88565246e046209bc00701f204dc1198d6c826f35cc0478d6d026e158c0f482091a4a3ddc2918faf0afe01a43dc91b7126a1d3a09bc137046740ec6b841379ae61d046884119979a34e40f48d25069e1c24282852c821f084431a409598ce025207cc423021e002407c8ed3026e04647684137821e430c09b40f9821e04dc00380390846002486180f91df63be41df8209195d0546104896b0cba039a09bc10f026e37049328423001249dc7694137821e001c0478423001204dc0a88dd30412108c0048dd312921c2428282330ce6436a119c56508b612ac027833282a3116c1ff8423001205441048cd7040a0c5475f853109d904de21180091b9e05cc77d40f99fa2005c05083ff08b645cc42a80f907e215cc87284dd02ca186c2e0868e81f308dc79483ff0466107c04087530b6e170407c410f800e108c087813700723b3c76a913d07960bfc3c487031faa3b2c7698cad09f21324706423f82ca27fa09bc10f1daa001c08781371b8208fc0b282c6847f08fc15a8fd4858f0efc14dc053081600e4878907d0f0e03ec79b9085032d04de6e280e51dc9043e003808f021e04dc81d842321d238dc14d90eb1e0d0a6e91b803903d208d414d82c19cc638847cb834e826f00e477e83bf05fe1e243818fd51d963bec09f8f9f20563e2c24690dd004d04be205836a821f001c097810f058e04dc163803905810b1e25587bb027e49947ea428f82f22f9a097c007011e043c01c812f051e0b066ea823505370edc765428f85ea023c1478f030ac6333c22d92371cc207a42be8e1f0f8610941a7428f811e48dc1478e651e6607a4711428f80720ffc2118235076e46748ef8211071242f2097c10f025e04de81d8dd2825f043c0979237207607a47318f331c41) (ReplayFast.packedGroup 6 0x2d60038eee8163001c74640ab800e330a052c0071ded026e0038d7680f7001c6a54079800e3672038c0071bb501be0038dd8806f001c6024035800e3732018cdb3000f108c0038043084600c403880350aee01ea018c423000e010c211800700de026c03c83b9000e011c03880350062108c01b811b03c2085403a85c7079a148c19787710f1613446e7850f1bad01e603880788137001c0238035084600240188037023649b40f0821500ea05b40129065071a02aa038c09b006a00c42118007006e08540f080470aee01c47b083b705c232b489d80511f421e1c99582648137010401a80310846001c01b821503c2011c2068f61076e0b849528bc8806b001c211809b146a440c01a409b813600c4769409ba126026c05240a7807e461a052c0a500f300c400380791b81029611c8031014a3a0c02080b6814b023c20690ed041200c4656800703c2011c20682e100a23e847b083b7227642e43c3813f1e6e42140cd409b800e108c037c245004101b61b789e080af278402b4043a036008201ac4230042001a018c0070846006697d8020800f00640188d5f006200d400c80070aee083c021806d081a01bc34f8d11014a35b41ff801f179a2f2c058828701350296018801900da1034688869f179a2f2c02180a5014e143c0c0801f016a35d2052c03100da1a7c052804f00da0f441e78019000e00d4107839a80db00640038035041e00c40638d6d08b601b491b8d39019a2e848a88d57028e49bc2ee40cd88b60ffc7ec80cd212e349432e825e818f00640038031006a031c0798d10818f00c406385091ade010c2878d750d4a2f345e5818104dd031e01a8019000e083c01891b3018e349429e8d56817b345405e8d2a808700640038245006a15dc02140cd827e02948bf8d6c814b05240a780e31a7101b600c8007006a083c018842d00da1e241eb849d0e0622e42c08089098604fc3dd8d6c80db00640038035055210b202bc5030a0212cc06b40559e6e03aa018c0350032001c2118031227a083c0ea90db239e245482884091b82087402882971da100c600c8007006a15dc052820f00723f2438287030dfa07541df896f21b6473c0668969006201b44a28c0117fa015417982bf0d9a015a06bc4b504a1029600c8007006a07541df820f1f92436c066891520a21c241e783d1080e1024053821d00a214142bf80a50a4605ac80f81812092091a05ac7a904ae432a04dc45b07fe020420e84ab212e1eec3a9865d027e158448d4057806a0064003820303aa1bec3a18969049e015c129407f85be1ca2024c017052d00d601a8d710846002401a8d730032357c3ae809a806b00640038035077e07548e78dd30402436c48a90510812087402882971e0100c60378030806b00d42118009003201fc81d8ed4806b108c0048019000e01248158447006a38dc06b8f031dfa142405a40d78846002401a8e370092006404dc0071f3e0edc22c403580923e7c815804f0802108c0048019000e01c403f8efd19be00e47c591cf1c4611fc03d9105010210747a0870507de1bf4230896900fa014401a407f80923e7c1db807e80930064003842300123b542058245101a2b1c5fb403b83aa00ec30240318072306200cc0310eae012400c8423006209143df860b1a2d006601e801908ae026a015c1631f02117c088804b088a035c0cb9083005e0d8c015409b8032026c01e83bb20a5026e0248019084609143df809b00f5012621180090092037c6b940f9813e005c15140df8092108c004875d00620a4422c409b877201fe18380308093006401e8423001201fc02484571ba901fe00c82010846002403f8e370bb501fe00c84230012026c122807e8137006410080190092108c00483bb1dfa3f7c711906b0a4618c400c80490846002477e83bb1fbe388c4a487030f12491478187011e6a1c247a88ec102a6437c73282c30bb501261dd83068063026c0188019000e108c06f80f702ca0e241d08009042e04a4201868b06ee171c37f887b008228dc2718049088e09e45d38523227a0f2c0de83a90c1a1dcc6988d450e3a01a490740df81ee010421180091ae6037c37c8d6d029e148c3188d2481c7437c692409b8062006400380e301f204041dc809b2536005204dc1590962108c004840321461f7417a81031d7a34346ae8ec3245a15a4116809a82070ee420187dd096205648518423001208540818041040a49e468a8d091a3605342868a8a820705642588bd50c221084081410181f200c400c8007020225ec1d08309084600246ae8ebd1a6a0e542b4909f0f0e171c18e8ec2820303e407180310032001c1dc81010082108c08c801500120bd4102808b0e061e242e39279084e34542868d1a8233040494b8041023235046c38409094a461c16f8205023e0b140458d8d03e20fdc38041198202010409281191a7e081404587030b8e1e2418e8d44824b108c00480411b122e7c04587030f12171c18e8d9082330854201810108160e8421182df040a047c24e862907960aea080c1471a7103e6071810101f205640bc828f112a278428090e71262120c3b081988203038c2558019000e0e84211897b0012100c6ae8309245206da07cc007252e038c0188019000e03e46a08041230e08740e6910281f3108c004863903a6037a071c0e30032001c07bd2971ae1)) (q (ReplayFast.packedGroup 6 0x1d605d801d00ea0712053c8f90a462b7204cc02d1ae5021e043802d1b05011e6b68d710b9600740238075829e3ec456e4047869a35a200ec01d252e35c400e80a7008e026c2018099088e439c03a4099814e0074023809b0132467c3b68f3501c20b0c1bb86ff04ae22a407540e1813244b2023c5c9008d029e7ef8099803a011c2e4829080eb038400e8569045a0e5405d80a701d60b0c80e837704ad011e00e80471a910176034814d0951011e72380e0803b0a3404780e1001e046c00e804703c23fe41db8fbd016a02ac0718fa10289011e0f0811b008e0e240ab819502ee0e84041808d1ff20edc00a821704ca01747de4047801e4a5c04680471c160052023cfa30176046c209803f042a011c0f08fbd004a026200ec11b03c204dc012801d00e904de9368f61011a0edc00a81e10236104c01f80bb042a011c7de8099a43a06bc02885230a6a226c1d4887104ca1db40b5821d0131038607083a10106003c06b40e18742020c6b940cf87862b72061c14f02920542053c1c1014e03aa026cf511711002e04081c2800b075400580050e6d002e11181d5049e1cdc3a2800b117d000e11187590006461a009c2010072103c24f905d2096004c819402d81064bc400482970106033c1618211005a0134003801901c602dc4a487090e023d4479a80c30169033e10480cf01c2466405840e1810614f402685c10609033e0418019016d01360418fa5009a3f641ff845b026e0b0c108802d06461c2428282c3042212ac0278332809b020c22d80e1009a04448b080cf14050386041845b1f4a00b407082c304220c8c384850506c2020c04783ff009e119c18a85310ed60cce2b28332864702a44a481c081c300b40418fa506c2023c22d83ff01c2059433c832286c30b4416582a31e6606ea1acc53d05850c8e3dd84ad151100b60048297005a2ee4191402d86b200840419237253a00241b0835900590d86147828704de3a4c3f0829a86bf1f8c380402d805a03cc058435980120a5c2e08323810648dc94e8305814a031c1a680b4844b1c5c1a4417d9c7e0ef419140d1888e2872049c0091da5020e04180bb06120c1476983590b8616fc007817d1abe32ac6538e831dae3b3c029803903aa3f2410786610e021c144b789150f9a3cdc37e822501a2024a1acc251060b0c24041835f0b8616fc007817d060a01041ac820f232a1c242828527247e48ec5ce90011ae90d7e184835da52e0a5a191c3231a8105f60888c1d02f90d6691e8d48860b06646b883231d250a36007802083e749dc6b14199877a35c2016c08d0059060e0b1845f060905f620b816303e6117c1fd91e3051a0fcc1be85bf0d1d02fe04781610712041c0be8199030602fa14ac15502220d640cf40c381860a521a7c03d0e8e3a8a1a4c3951fd103de0a78a9481070c240418ed301ee020c1a4820912921c244858e8304e7075413943498b860942068c0d100cd02f605e819a810703dc029808d007a0d2404183bd06ba4b0c49e88e31c05020e1a7834901ee0ef47ef8efb011a4b0c1de808302822a54749435d877a075400a8e028107023496183fb01060d5e0ea92b9212a111c87380688107023c64480831c7d0d3e14b8349a47a03da041c3fb082e020c49890e706320d4c24840f78692357c07b83498692003c128434d8aca082413e4349801e00840468015252e382a0afc31902be11c219fd23f1d49087e0aa8161043d0a7e79e829f064d0cf60b580d2866f008412b43358aca08244884127882205440938fca817b02f40cf428382c20a0a198c16102f90c9601c92388647493402981d5209d049e093870e863b0e548594319810612c4193431787f61bca145c28b24990bd602082f4862702547014311812a3a8a187ce93012b104c1168b9b041200140008094861b41b4161430b856237e2121c76d233d017602e8242853b082c67f41a38c9e1a3430e861b03450716172803f1a4504262098108837347840dc40d3828e0712032c4b301a500a614e8064803700a400d43098b760022183ce390607434c5144301856201ea17fd1c32045021e6a680871b010bf6116825885f33b4c8938eac85ef3b3c94b8efa85eb01ec043829a85cb351c0438d64817b03ec0b58039201101568ca87090e021f2479b84130fde0154856869905ca02f2174c21101150b9e20b800882870ef40a142e582d647e20ffc1ff02a1001e003879685c7001c3c942e1800e18da133c00704cd0b76003872285b7001c2aa42d9800e4aba168c00717a50b2e0038c54858f001c67942c5800e33aa161c0071d710b060038ce88577001c67242b5800e33ea154c00719ed0a8e0038cee8537001c6bd4297800e3bca147c0071e250a1e0038e2a850b001c74c4279800e31e2137c0071e1d097e0038f0c84af001c6bc4253800e3582128c0071d99091e0038ed88473001c76d4233800e3b7a110c0071b8507c60038e0e83c7001c65841db800e38a20ebc0071c59073e0038e268383001c69341bd800e38ba0ddc007185506de0038dfc836b001c76e41a9800e3c520bcc0071e2105ce0038f1882db001c7284151800e37c2097c0071b5504960038e6c823f001c7374119800e39aa081c0071cd104060038e7081d7001c69d40e3800e397206fc0071c79035e0038ef4819b001c77840c7800e386a05bc0071ad5) (ReplayFast.packedGroup 6 0x7475e823d048238c49388e12805f025c04c90d30242021404b809908260074046802f010e026c1c481650f6e02f40cd811d076e456c2e58a5d06e208d402e8803077a386204dd2b1005d021e01792b1012e00e4514801d1c3900be04b80391452021404c801d010e00bc6ff809b1c8e384204dc01d00a600e46ff87cb246238ca017c099012e00e4514808701361c3c3b78085005e12ec767402f8222025c4a481fd1fce17a4223802f0c0604ca04dcff31f963a82043c085012e00e40298099003a059493892bf010e026c345887b043241149468447089e12bc5d3855f18363f04611409b9c06050c70a4087812e00e40298099003a158c3e58e01063a37e2042c087010a025c01c80530132007404d8151024e45ec1438569039e40ec18e81f08137021c04280970132026c07b846324163f9c0034137812a09ba07bc039082603dc7e584a522f61c5c12385690d4103de081810902d9026e042809908be03dc04a81251f16026c186816c81ef117c04380971f9605bc387872b0e72034c7f382c28137100c0b3834b0d162582043c099003a076c043825f012a0a3c7c5823920da05da043c0850232025c01c83030131021600e808703b60214161809701320a4c231824104710216043809b04be025c01c809902a6434c0424087810e026e04c801d246e18040f8809b0dfe0c3204dc01d252e0a1a043c099003a021c0e7929d048e0c3400e8aaf039d021e04b80390132026c1618153010e021204dc09b0132025c557801d002606da04dc09700a6026404d816b026e03dc34d822d0ad2475209bc0970132104c00e81571fde044409b82fc8137026404b84130e621c4c3d3809b01ee1c3c3818949003a2abc09bc5c705b903de00e81bd253a0424119409b893e13d204bc01d026e070412b8099012e05bc075929d04a641b407b4097812a0a6c2b4822d003a070420980970e2e3e2c129834920da026c0bbc129058504de6b78177026e01041ca8099011a04441588d4900561e446b690051aad05de00e8d24828b025404c4137803a349425d8d5e8213104c2b482252045026601680991dfa00b4084808d0055026601680990213007471140f7955e0b0a070c4471fcd026604c80f708220384016801d1cca0a9408889d502aa17a47608153100e05ac7eb82eb244d03de0168f0281c30264016803900a606ac781408782121c0202ec3eb091e2aca01dc3c32595007602e822d00ba007401d8095052d017601d8074803b00ec00480d70076007420989510e1e1c0c88280b5003a104c4a8870f0e0600ec01f805d22d60b0a02ec37700b9020e7cf824680bb00ec00e86ff0cda01a487f816d1e6608e201dc01d2336020c02e802d0076021c2e585c901c23c6c790834d1e3d038601d805d005a3bf400e802d0076021c2e585c91e66053c88287071ea63c2c28592f50dca274c73d81571d7d021e0168e950077038400e902300ba0074046870f0e0600ec04382411d09021e03185c9010e4b0c7694087a52e07ca01dc05d0076021c2e480951df5021e7cf831081074b3409b80870106172407b4083826e021c016808d0a32020a09bc087082a00b48648ed4810f021c120801c81c30bfc00e408780ba00b400e808d01c203cc9608ea48107017400e841312a21c3c381910501063a1202ec03b259649c409b808700ba00b474380831dd504de043802d003a03841208e9481c3466c00e408780ba00ec00e808d0b9208d496592c31da101761fd803f010e24c491b865d00ba03842e483351da5038602e80e1010e48dc741405d803a023402e80f38b924b0a02ec0e107f6021c8738447003a017418b8e7f029a4b9202ec0f301c20fec0438159126213a401688891d2e1a6c2e7805d13b503ce07083fb010e439c223802d003a0ef40a2805d24b903860438083026d021e00e8f3300d2021c223845b25ca393a043c01d1e66104401680f30106021c62e80e081e701a400e8f33005a00ec079817721a643fa0bbc03b005a007479980f3012a05dc2e482351da505de71f92311c7103ce72085c9046a39ec94b8e58810f00747998411005a020c0bb80f3010d05de43d867f1c9a39f4105899e826f13a41fd802d003a24c40ac8249010e1bfc33f86750d623b040a681370e023cdc398816b2232006c53e40e19c9a0d7c09b4087805a3c1a041c01d008f014c7a58715121609ca01dc087008e0edc00e80e1064a00ec1e180831dd9038604383b7003a05dc01683c301c23a2a0cac2f905ed05de2e18087008e0f0c07b80871da903de04a8ed2810f011c1db801d011a0e840418015010e0fec07b8241028b3e7475540f786ae0072043c3b7011a00547ef83a10106021c19f8f1c810f0edc04680151fbe00ec8ee8ea2808f0edc00e8087082603dc1168046826f053414e40f7810e0f0c1db801d0b92038601d8e82810f17241e1802d076e007404380e11fbe3bf2070ce8b01ee3b92043c3c3005a3b5401683b7003a3a5404383b70dfe21ec03481f6810f3b040ea814d2129011e01f895111ea1c3c381876f1afe43fa00ec087001e011c00e8d5e808f011c9188086808f011c043c01d016e00641284075805a035a023c047001e0262023c047001e35c2023c01d007e02ec0078047038a0f0c0708075010d011e007801d008e0f0c6af4047808e038600e82351abd))) (q (q (ReplayFast.packedGroup 6 0x7d40108419037203240fb40df801e037c0a284bb041e07fe7f1808883ef003c08d40c98192008420c81f703f7004c04b41f78042105c20c812e8373172c04640c9804210640f980d4804300d402180b7007200840f981f5080e107c14b80d7019a02942b282090026127c05881fb07220044013c0ab097e010c05b8039224e0b0c04881b9018e07dc07180270e0a3f3448d871b02d6131406441fb841204ec7e781530e020b0c1c4809103ef3f8c04581bb0372030a010c1f7016207dc01080b705ce080481280d683ef07d42e380a483eb07cc28581f5083203520fac50b03e603320d7c337035e095a0f9c41d082a00d20f8c26915fe1b1c58d41e186a6162410f8326838b0b7c0bb41c388322262015c16507f600ac2e741c18832459c0518f73033503a61b780e8836f07544fa41afa03600d2002c3bd0009026605f85cb013106ae0078034834b3cb47aa876c8333088c08f419581020f720c1c1ff03ad05f6100800482ef15942fe84a125cd05b6179820102da0b6c39f8147242e1c02095c01107a604aa049c093044606d2000c0011a2d05be0008d1882cf00046e94157800236e20a2c0011a15050e0008220826f00046cf413380023652097c0011ba9049e000812e824300046cd411b8002344208ac0011a2504260008d0c81ef00045d74079800201e2079c0011b7d03ae0008dca81bf000468740db800236ba06ac0011ba102fe0008db680e3000403840bd8002345204dc0011bc502660008de6812f00046d8409580023702046c0011bad02260008d08810f00046f440858002346a03ac00117f100de0008036806300040184043808600d2037c9f9049a284201ac0010069017608e819d032e0e1c0b440558e5e1cb47a88707054e441a029c20f0f39011e00085630dce0e546e0403b9ada0a340008d6d2036003c037402f883206048ba81cd26162d6411d8f73090e444a016c0011b9d00ae303911522a2123452e401d87e215b42b785892431006627685fb0bce14bc4f440018076014c00e804709760064015800107fa00b42e48c031d0900b600c802b008e437c00e80010b92014c00e8047097600bc01c83070059011e0298001003a48c40168001003a17240234053805e0904016402f800200742e4802d00320ac46a4401d803200ac01780010c7202d400e80c70032015402980eb05a200b4209802b056208f403d82c3022202fa02ac05d00aa006401590df059604440168413045a096410280bf0585017601c8a290e0247240164055807600e401680530606037a029c01921be00aa01dc2b10059000602e829700ba00ec00080190056007404683fb180634b403a8e02807700040168413003200ac00e808d048a08ac029820f04b202140e0803b00aa01040e2408580a600b4209822b041e09643928523048a0064015800109563f4c04282f504a5021610781f5114a04fc32e80891e5e3822029c001003200ac00e919b0536060c6964001805a021400080530072021c04a8ff30f961c4437e8097097602641a78ee28133021c00c802b005a021400080950072014c3e58ff30e1e1c0c04b84bb1452437c0be82b6812f16742e84095810a0c3c0164087810a00b400e831323360006042802d0032007404380011a5a347c392828b0a46033c0e24001810e00b400c84bb012a025c00080411e9635940fd8714812f025404384bb010a00b400c8e4705c9025600c80851a91021e042802d00320c02042c019003a0234042808700ba360471984bb25863b8a043c085026e00b2042c02d010a02540468019003a34b414d84bb1aca00560cc8014810b01740428087007200b400c802b21be0c0c0924087810a00e4016808d09764ac49618194810b017400c802b003a023403ac287259a021a02ec095005b00b400c8d7300ea0064015805d259a3b5202ec075011a03cc00e8e2300ba00640158efd1d2a437c1de81d524ae399202ec0750032060c0154019801e0074016801903ae017406d81b480bb003c00e802d0032075c08a82a9051a02340f084e506623efc14a80d51326021200cc00f003a031c00e828d001e025c00c805d03c2046c19882c302a6038c14a815524ea17b4316862f09ce1ef498182b480bb073c08182c50529006614680970826003c116805d022a078400c83310586461c11e8041048d025e02e846b0519021600a907b042a4a9202ec00f005f0074063402b828a021404d84bb00ba00bc0158097013202f47538e891c7e05740848ea2817b021404d84bb00ba00ac04b8039013202349618e5702ba4ac40ca409b80ba00740a28e20810f4b0c70a405d810a48c402e80970482026202ec02f0056025c01c8099003a017471c8ded2562104c85a8e4280bb025c04c841305fa007402e8aaf1c1901761028085005e172473f4047803a0c2a017c099008e025a015c09700720264017805d1d7a00ac7f98f390e7d00ae017805d1d7a051c0158085012e0264209801d1c0212ec74390ff0e023cdc4e1405d8132025c017802b1f961c3c39c872b02de011c0698e7e805700bc04280970132021c7e584a50e1e1c5c381802b072a43fc13b81470b923afa015c097010e00e48bd808500ba023425d802b1d9d021e04b8099005e434c0d28ebc80bb00bc04b80990826007402e816f1c0e051c403405d810a00bc04b80990826) (ReplayFast.packedGroup 6 0x1406180c100f6353c0a28bc118e235446a98419017200ec08481151abe037c09f932302a6012c0578e7f02ea495408380f900150456061807b07f207d40a24109800a030c6a780c11aa2051403d861901be03de1768d5e81bf127c2078563072a01041a48f5507b210943b6808b0af60eaa05cc447018603046a880851aa6158c0028d4f081e116c6af8395018605140028d4f00f6077492c8d33076e12e41214085816e16fc22380c30182105c04780b9000203dc0a28085041e037c08a83fb08b6117c22e844f1abe022444e8527063201a458940df818200040618145041e001405e87670f4a10948ab80de820b030c06082090c1102e60478417088e030c11b90c90142357c5e6918b021602e40ba819d032e0e1c09f8105021102e620b90c91abe2f3422380c301720fec09c81050c42042209cc0b907f6030420b90c91abe028411b808f088e462c4ff81b9070e04fc1b285f705e20504084c0c11626149c6b840b9882e43246af80c100ae028411b8081011e111c05c8733074e1ddc2128bcd231604e409e81b9070e0d94084814183fa1da209ec0c3020a18843d94139888e030c22f823f020a04263d980a9027e074c5db89fe8193116c6af40c3818235c4084803b027a02dc06181530c32053c94b85c31abe2f846ae815b1a5d030e10480c90186357a064c0c9016e149c2c28138827b00146b7813d018702dc1fc81f5018504f6084803b016e357c7ce90e10273172c6ba4109816e0fec061929703ea357a061c0350b96030406180850212045401a84bb069a0222084c109025349c401a41098182030a05cc0b905e1030605b811b000a35bc20c85bb0b8a17249188d5f0182042401d81dd0272074c0948ec3123a00bc6a24129818210642dd85c50b9235249188d5f021200ec0ee813903a601046ab820b01161c243e48343005e350a084cd4902121b546ab410980820e5476190051b21030606080c9800a35ba060c2f3016e0ff42e280c90182225c1f884ad095e16ec82285510abe03dc5f28bbd003e05040948bb6819302dc2dd81090cba02dc2e292311abe0ff401d813d02a20914064858b223618c41db8041151a112c692413d816e04f40a8c5c91a9104f605b85c51b2200ec084858b016e171410c92311abe103c24f8395044608042b492ed1fea1c040d08fe3193a34c2084c219016e17149188d5f07fa0544184859b007615bc2e480c91a9204f40b48d91008204220b4c03b0a16010430c818b1a860804545864102c247f20a8c0b70b8a0c241fe92311abe172401d80c90832161c0328d49011e14d42978523043205440b481750e16459c05182ad047505a6285849f0c320af40c58d2f04020584545415180822f946c8870b021308049768619205903266a48085031605ba060c1dd0dfe0422032c08108320c9a00fc68b0832171404083fd000a49640b281b1003e21ea017c0410116461c3848701043a3d4479a833d0145007e2459302800b007c064809500ca0c2400f802f003e04bc002801f0182025a032c0c1003e019404b40e7841e02540738777084a3f240ff40e78a4e3cb47ee808880cb019400f802f83ee00ba064d2cd005d03060178415219200bc06085c9003e030c007802e8187000494b8d5e8183007c01785c9082a4324961809480db0ef43d94065803e059c920802f082a007c0644057808200e46af4049801e0002017c035003f13cc03281cd0092007c0c0805700da00ba032c04909e60db202bc01f030210740c440498302410420e804900ae023c8c880c12406172c03240c1890e2972032c1cd0302459c00f823a80af012402b8181208209d420e84832321015e00f8057205613cc2e84057a0e2007c13a90e904a202dc058800501ad012627990d903021404354801f23d6073200fc08f0302410486181b305da0024024801f21b2008c20e80570d561abc06080c304220194137828502d2040a032c1b305da002414b90c300ca06cc176800920e2012405b8aab003e030c07390d9042205a42b2815104fa0402073ce931d2e00e40e840c1896e1e8a032c1b3030210743529041011e015a00fc01f07be141c0d9840121b2018401280170046430c83880650182023c1508521043614e4073401f8366007c0f281c30a0e019404781ee83cb07d40d941c38966007c0d990c30386023c13c81ee838701240f281c30169079686f80e2838741c405b8039036643640288a290e0a1bf40ea893d076e42320d9c1b30012070a0d9c1b3096e0f7c02490d9002e008c0c0841d0b7e446c0e69041011e2d64243847f2316065c0ce9037070e25020e8c5652345070e86187bf04a106ce0c081d08093430c040835b03861efc0248250818701a406181ce81cf145c0d94049811e06048208065010212ac0f283ff01ce0d5402440e7883a0204255845b1886039c30d917282d3080c004806503024104060808f2186085c161821b05de0b7c54385391eee05a210bc05f00c20604820841d068e1acc0b29041060a1a9402b421180be005c01181812082107408e821104ea002a108c6af0eca27842438694800b0804002413d87e20fa418d81750046028c09e83670f4507d61e1911a834f00fc0d341b9870e02420c4c0a3262a08ea0b8c1710caa062208bc117198903268648094802b00842e490c9001e025494b80148043)) (q (ReplayFast.packedGroup 6 0x75a01bc08f006e19dc025404f8006006408f82a9011e406c81d83cb09f2075c00682c3009308141384037811e0854027902b1eea01f423040358006406c000923d19ad00b600184190189008686080028033000c0168049003200dc94d82e3203644f400282c3004200d40298250806b06f4102803480a7014c102863480a71c143b8903101690126001802d0c8d00de94e9237005a008400c82e3014a000c0028019005a0b0c80d8035003200b416c4035800200e404580b50cca1c1c7a989ad019900be0bc81a90cca081450b402d8322000a010c003004205d40ac8bb48043000c00c85c7000a05d41c8819b253204fc1618297000600642e081750722067405a80030032406c0008021093e07b40d44021800605d400c8003045e023c80d80010072449c05982a90042280408540198b96000c00c9259006e00d417680488033000c01a8037078600642e18431005e023c20c802d0b9200a402483192422192c28e85750bde09ac15940498006406c000923d1d9d00be005800300e210642e485c3086200bc34b8353041a0c62017c003083240a403884310b8600bc00c86b707860edc01b80350b92095412d80491d86014c7ce87ed0ef2122c4224049800601c42e1802f00321adc1e18037006a077412d8057009101c60018037006a10642e4801924b2001434b80410b86012402986b702ea028c12d80578cc6095410381f0808f098402340538006406c000923d1d5d0126001901b000248f4773404185da000a01bc003097e172c0028035011e106401685c9003200a417685c30d6e00dc19682b30bc617bc346853b0082012412d826304c2475a024c6610c5a2e4c3d885270a1632d2023c003083200a412d910d0e7a17ca020c0032036000491e8ed6807f0b5416b8494806f000c0ba879e806b000c04785c90032106401481750f3e335c51d402f82e2000a016c00300be061404f4019800610641188187014500560ef8116801f000c102802e80170204001c035002a00641848047001e055c1008309008e014c001800f001600b401a8049077a038489b400b82ae00541008ebf1746002a007c00300a6010402380150cc2149c01b800f1cfe08240a98c9b05d1003e01b80150cc201040168035000a003c05f8001093e142c1de80e1099900de29380150cc207aa001c053008e0c24001802d006a12ec0438e97006e00fa029c02d006a12ec04a4003806a003c01a80150b7e000a01bc0870a4e03aa016c053012a00d401b8053005a005418492c300c6025c0738166807f083c01f402d805a0052029c035002a4bc4016c0190069005600a802c8033003c0014015825200d400a85c90031011e2e180348033025400a8035258607da00ac095002a059c00c80350a4e00fe3f58037801e0002018c39512921fac1de896f122a1c0438285290a4a44dc1a8822701ba1bf42248deb0bc203fc07e4019840208240ab4015812e08040d5800112921c244858035077a075489b84470b8a21ec046827b01e5003620180188007000c0068053000204bc01f80050072449c75e80710aee12fc0188137069a0262006c12f00a6158c0008039081e00547e4820f1246244438487010e0a1094333865f0cc214143e4922b0dfa0d242bf85a1073200341cb8523008e00dc0678074808f00e4125876303aa24544b7806704520afc1bf403182c20e24109828903f22b842e581a2802b0004097805300ae00540188095220a12ec090403182863f540a78153029201e416180ef024d005602b8031006a0054380840f093e011a00ac4bb02420f0c3838f5325a6053c24f8015099d00c601880db078601ec384850515ba148c847407b806212ec09982091fc5015e1ca81a480a7014c01fc001025e07ec01f405382ce172401a404b8802086429b902b202a166a01fc00501a9002e002809a800704bc10090250003046c05b80c300a600045e6841900962bb40ba815501f2462a000c00b0c32041405b800501860304000803f1aa2361c6a08ebf05be000c190807a807f014c05b84bb0002002c30c8565020a357c02b808b0e12141401f86690a4e160a01fc0c3216239fa000c05300023f9a005c03f018603046a68d810016357c2b3800b1abe04148ab4053816e03dc01f8105016e0014060839500a6361c6c08d2d093e3f8c7d487010a1609b403dcd8f0b7e3632029cd25008200fc08280c300a6022c38485050a4e42c44368d4c80a71594692803f020a053c5ce8cca807f002c6af803f0aca149c029403f818200fc69680b702ba030405b83fb020a106404080c31a8201ec10d829f121a3afa03dc001018200fc696914f01864b5a029c10524e500fe0298565016e49641db805305da357c01f81050b51014e0608d7080170bb405b40018002032400580c11ae2111c29380ca800300ec00080b700a6357c1fc81f508c602ba000c0b700a6357c1fc80c100f607d4000407b80f602dc0298d5f07f2002c2b1820f03ea118c1e180a7011101ee04280b700a6357c1fc81f502dd014e042800b088e03040298d8d041e47d40b780b70076030c0a78619009634ba029c0c11ae2002c0298085007602dc00280c3017201ec05e804b0c3102e6042803b015e04fc05b80c30c3205d40e040af829e022203dc40f0076127c7fb800a809710640e5831b02ea30b2005c085088e) (q (ReplayFast.packedGroup 6 0xb48bb803700b6067205ec24f127a018e10e8051005d011e00a8046805700ac06290c68057034c05e808f0056002c03140bd81a6031403c80bd017d004672780111d5902f604d83b700aa252438286fd0e12141401c8c0d0a462e94017821d012502be16f80ae812b031c04c40638046025c04a80bc809716fc14b404780c6012a000c0470001031e1e480008183043400040bf81820002022c045000100c60188006817705b402a40b3836e001a057c14b02ed00761f0801c8023082400840ad9f82001a054c96f000d024e48a8006811b0664029408582fa001a040c09300a901de100805480eb02cc04640719bd6001a02dc05f038d011e023807680b300140d7405783e6241a027c04303b500f602181ce8043010c063401f83aa001a005c0ab008232b2003c00700ae001402c800f00ea014c01085c5000a008c1fe800d001e0444184801f00a61714056850b07fa00140118071010a1a6c0a48aad02c2002c0578665173100860078055007a044400f808500ea4244040401f805a4b62007c0bf00b6478a003c05500a6036c03a83fb004602a4056804f0176023c00f8309003a0c64003800f0109007e02a805301b601d41fd80230152013c047808100423cb43bb8425021e02bc0af801e8153014c1fd8055007a16fc2e2809900e202041db8209253d007e10480a8801f007c00780ae81bb2bbc90d803681b74b0402ac0550082014a021c0db00860314069929d016a0a5c0718149038a0d62021cf8b00860004004805301ae44f40be40db84ea036c1ae81e904a1036e02181d881ab002406240d386ba0942067c35d1da5000e94c8002803f007c0014007800e43e2065c0070b4e000a032c065000500ae003802a81930654001400b80160782062c0071555030e00385d08183001c14640bf800e4b5a05ec23f000502e600580f0816f1bbc00140b3800e1dfa058c31b000502be0038e7e815b001c74b40a783ba000a051d18b000502868248002813f46dc001409d939a000a04dd2590005026688d8002812f08dc00140958142000a046c09d00050226792800280c30184001405f80be000a043c41f000502160038e3a8103001c749407f800e0db203ec00b064d01ee003839280f3001c10d4075800e3a3a038c0071d2901660038e9080af001c6fd4055800e3a0a029c0070161013e0038c728097001c0f3404780b2000a01bc0a3000500d604f8002805f17cc001402d82ea000a014c17b0005009e0bf8002804710640014021800e173a00cc0030392151c03085f2802b000c03081bf0be5003600580030f6a03a40514007801a4a5c00a80070b9202b400680070b9200d400180070b960e2400a81fd083200a486485c9005a023c00c8a3b047e077c13582810e4e1cf4076866b0689003600a8209001900560018007083243240168019002a4a5c010802302f600bc013831f0532051c7c08c4904c6011a013c003005e00640108069027e005494b8007083200a4864802d011e38146478026805f000c00c802100d204fc00a9297000e106401490c9005a023c9588c2313fd008e0018021027e005494b80070832432400c87c103360e2414c4021800600540109297000e10642e18029219200b40478019004632f472c8a3b094a1e7c0b58fcd1c2e4ac40088eb48047000c00a901b000200e4045870100424a5c003841900524324016808f0032103c2b18cad14761e7c0b58e4f1e6a04ac25c40218006005494b80070832170c01490c9005a0014047901b000200e400c8cb51caa3bac51d810b071a1e7c0cf816b027e022c38487010a0a3d4479a90a10262148c1358ebc802b001c2e480051e02000c00384190b92406c00080390046022c3828771001a170c014802d011e00640108d051cf628ec1de84a5233e0cbc3cf844702d61f4400a40238006001c20c80290b9200b40478019027e01a40118ebf028e318c6fa8027a22228ea011c003003201a409f8007083200a42e4802d011e4ac461989fe8043000c0068395000e172480d80010072006404587010ad2427c73140158006148c00384190b92170c014802d011e341471a8015147500360018007083217248648ed2800f000c0068f2902d63f4401185bd000a006400382cb05460b1c2529297041200443e881e305860a840dd40078042084c0018007004207f4047800d1e5205ac7e8805f004608dc050801905861704013813f1f860b82013c0030aca406c00080390032022c48d87090e02198c7a88f3501a60402003c003004207f4047800d23160e3411b80a102163ca40b58fd1002e008c2de841f000a406c000803900320a3c0928fcd050e3e04141800704de09fc1614021801a023c0104011828e0b7c02a812c801b035c00680051c6e000c00c8005005e00dc80d800100720a5c2b180cd01c602d40a4912702760b0c10480110712084c01388cc806f099c12f84a5020500be01780032036000414b923d04a100be0478f7703d20ffc291853101560a5c06384ed0ac64224161400d800a033410a80051c6e0064017856901c6129400682c3028e081411e827100fe02d4063878502c6219a006c003005e02ac80d880d011e003401b80b50b8e094497680a50ce21db41d280c6805f000c80d880d000a006400082a9023e013c0bc85c702e600bc28582c3006e06d4338847501c2) (ReplayFast.packedGroup 6 0x17e001c0018009001a00042e280048007000c00c40098016006c00240018002002476b400d800a005476980098082001600280bf001e0044004800c8023000c06180bf01aa02a2007c0030016097c029800f04de006405f400f8016014c10082c1057600f4004803b02f2021401883b70105000e00780030016000400d80411dad000e05f8375000623c4005800f0082006c2e28ed3001600140078041003617141ba800301ca004c0b5813f02c201541008fd50e1214143808f35002e00447298eaf094a04b417d8e09003a3b92008c00b000a003c020801b0b8a0dd400180e5002605ac0b080550402005c24f8010803b16fc007401780163b847748e55015e3af2009c1110339000e005800f003601041ba8017005a000c0ce832b0025005e005800f0b8a006c02083750e9a3f543808f35002606740b591e70016003c00d8055041e01041ba874d002606740b580050db5004e0078fd50e0a1bf401c802301f6004c0c6803500a2007c03340138086003e00580b5001e008403f808f002618b431e80a280270dd4002807f011e02fc00e91050e0a1bf401c890f0dc6004c31786a7002e00940288061021602e41db801f00d5007602991050e121414004807f0cba34740254013a20a1c0479a8087011202840b5900b01c5003e00580b5000a02fc006c05301ae004c06640018016003c00d8077001e1aec00e8027001a000419d803e801b023c0118047070e0112000c0270d76003c0068111000200ac0b080d908e602c4014402b804e007435d800f004602dc006800100f609741698029803e1f1a013c00d001e007435d8091004d00060638000801b007400786bb00520034013c03f008e00aa006c00b0052003c00d8005003a010401186bb00061d3400680370682009c4ed86c713a5009e005800f011e067c0cd80270c1e18b40858061005e087400d812300a900360058029001e000c002808f00461aec01987af001a0114218811d00ba13ec24c4033801e01040148005011e008c35d802b001a037402283fd012e0b5c31d82cd0d6a17d429d91770b6200ba014c00b001e006c05f801d008200cc024832900521d340214045800a18bc0224049803a1aec0078023016e01ec12e803f05a6011c99380bf003e2022023c005004600341fe80788067003c01180b7017e001400e86bb027e0ce40c7819300f600d41698017004a014405c83b7003e00ca022c0a301b900fe0058596806f484c3af8036805700ac5248a470d7e290a015c02b14e61b34534402b8d821b1c533400181820114000401d8016003c047804100461aec002801b00aa007450a862f10960374006809701460ff487a8a1300e60e1c1a28a0505920b34365806e803b1a6400e4029805a04d404e802d07ce00d200eca0b142a1b0c36386bf1422281415c8a12801f1aec03f400b8016010403f800b0082116c8a882c3246e001401080cd0092038a005c01d0016003a00ec01d001600ac067401d817e001c005809b1da60edc7e4820f00510066107896e801f00541ae400b801e02ac00a800a801f007400a800f027e100c00e809501360edc03b8055005233fa007c04d0806007404a803f0082011c0078e1301620062026c403003a025402684b100d2010e058801f139100fe00a801d809a12c42bb80bf007200fc00e82c30086013c04080ba809f007402982c3041600fc05f807f01a24ba2021c45b25d201fa00ec04d095a12bc047801d0ab100fe02684d909ae317402980bf027e013481d825121fe1c247a8804309620c24161820b007e060c18480530416024c024808c809b02fc047801d08060194029804d0416225c161404d811e0074201806500ae116c223804d214604fc0368250809b023c00e840300ca01f402684e3027e014c67f87090f92101c0238309019a035c0d680a4809b023c00e840300ca013402b804706121a2c2c9888909b60b0c5048a0b142a272c275814d009d0136201808f003a01940268057a19a01fa026c047089e11f402f82ab055e03d403a4047811e100c06484ab00ae007201fc053000a016402781a9007205340d3808b02321c24026809e802b02fc00d803f003e008c1fd80050b8a003400a804713e627f435f86c313f627e42c9858b0225011e02382cf05ae200a00ac00f003e0c242e2809b076e029c00280231e0a00647128015016201a4065816500a24adc019403f800e006c04d83b7018a2524014c7090e0a242c37e801f0179006e01480bf077a4a5c002805b008e02c409f925d088e00fc00d87831df63f7c710405b805202fc00f83bd252e008c031907b21fe148c38286fd00e224f477d8cd701f6014402d80351cc605ac3764063817e007c4f98029252e3bec1de84c7018a44da014c0bf000a018c056813f01623be400cc0bf003e27cc01183fd000a171400689fd0612006404c84eb09de27c44ee8485005202cc23e858708820192058c04705aa262a056c0bf000e0ef400f90ff0e121c1448586fd040202f2031c063017e0ef400f80b100a218940568523088e131c52c89f30b26011c1648f9a816302fc0039235005d018e05f8007077a018c7ef801f004641ec87f85230e0a1bf449e8051006a02c40b586f51bde18c47224063803e054c105803300c6024a02dc0230162)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31664 : (runProg 6 (evenMask 217) (s31664,get4 s31664 0) p31664).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1.H2 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1043 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1055 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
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
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1463 := (m.upC 28 0 [30, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 50] [4] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 50] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [6] [24, 58] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [24, 58] 0 1 (by decide))
  have Z5906 := (m.poolC false [23] [24, 58] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [24, 58] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [24, 58] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [24, 58] 0 1 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [58] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6149 := (m.poolC false [6, 46] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6169 := (m.poolC false [9, 12] [24] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6227 := (m.poolC false [9, 54] [58] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6273 := (m.poolC false [12, 46] [24] 0 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [58] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 54] [58] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 46] [24] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 53] [58] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 54] [58] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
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
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h6 h8 h21 h35 h38 h52 h72 h80 h82 h85 h99 h108 h112 h120
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u70 := (R u6 Z247 6)
  have u16 := (R u80 Z777 80)
  have u18 := (R u82 Z883 82)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u6 (R u1 Z201 1) 6) 37)
  have good : Claims4 f s31664 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z3990 u8 8) u72 72),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u21 (R u6 Z1098 6) 21),(R (R Z4800 u8 8) u72 72),(R u21 (R u6 Z1098 6) 21),(R u21 (R u6 Z1098 6) 21)⟩,⟨(R u101 Z1937 101),(R (R Z6135 u35 35) u99 99),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2946,Z7233,Z2946,Z2946⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z4180,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u82 Z1344 82),Z5072,(R u82 Z1344 82),(R u82 Z1344 82)⟩,⟨(R u108 Z2252 108),Z6476,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨Z3199,Z7640,Z3199,Z3199⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4436,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨Z1507,Z5463,Z1507,Z1507⟩,⟨(R Z2431 u112 112),Z6670,(R Z2431 u112 112),(R Z2431 u112 112)⟩,⟨Z3372,(R (R Z7788 u35 35) u99 99),Z3372,Z3372⟩⟩,⟨⟨(R u80 Z759 80),Z4630,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u80 Z1635 80),(R Z5771 u112 112),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R (R Z2777 u38 38) u56 56),Z6871,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩,Z3666⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z4028 u8 8) u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u21 Z1151 21),(R (R Z4825 u8 8) u72 72),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R Z2009 u99 99),Z6194,(R Z2009 u99 99),(R Z2009 u99 99)⟩,⟨(R u121 Z2980 121),(R (R Z7262 u35 35) u99 99),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R Z349 u72 72),Z4246,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R u91 Z1382 91),Z5146,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u37 Z2285 37),Z6523,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3234,Z7673,Z3234,Z3234⟩⟩,⟨⟨Z618,(R Z4486 u112 112),Z618,Z618⟩,⟨Z1524,Z5515,Z1524,Z1524⟩,⟨Z2537,Z6753,Z2537,Z2537⟩,⟨Z3433,Z7848,Z3433,Z3433⟩⟩,⟨⟨Z830,(R Z4672 u112 112),Z830,Z830⟩,⟨Z1712,Z5890,Z1712,Z1712⟩,⟨(R Z2827 u56 56),Z7051,(R Z2827 u56 56),(R Z2827 u56 56)⟩,Z3746⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4078,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1199,(R (R Z4849 u8 8) u72 72),Z1199,Z1199⟩,⟨(R u121 Z2102 121),Z6249,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z3105,Z7341,Z3105,Z3105⟩⟩,⟨⟨Z471,Z4322,Z471,Z471⟩,⟨(R u27 Z1401 27),Z5334,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2336,(R (R Z6570 u35 35) u99 99),Z2336,Z2336⟩,⟨Z3268,(R (R Z7703 u35 35) u99 99),Z3268,Z3268⟩⟩,⟨⟨(R u6 Z676 6),Z4534,(R u6 Z676 6),(R u6 Z676 6)⟩,⟨Z1546,(R Z5566 u112 112),Z1546,Z1546⟩,⟨(R (R Z2641 u99 99) u116 116),Z6776,(R (R Z2641 u99 99) u116 116),(R (R Z2641 u99 99) u116 116)⟩,Z3545⟩,⟨⟨(R u91 Z971 91),Z4728,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R Z1840 u35 35) u44 44),Z5984,(R (R Z1840 u35 35) u44 44),(R (R Z1840 u35 35) u44 44)⟩,⟨(R u120 Z2894 120),(R (R Z7128 u35 35) u99 99),(R u120 Z2894 120),(R u120 Z2894 120)⟩,Z3816⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4120,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u120 Z1242 120),(R (R (R Z4883 u8 8) u72 72) u112 112),(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨(R u108 Z2157 108),Z6282,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨Z3172,(R (R Z7365 u35 35) u99 99),Z3172,Z3172⟩⟩,⟨⟨(R u27 Z515 27),Z4368,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R u21 Z1461 21),Z5417,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R Z2378 u112 112),(R (R Z6598 u35 35) u99 99),(R Z2378 u112 112),(R Z2378 u112 112)⟩,⟨(R u120 Z3308 120),Z7754,(R u120 Z3308 120),(R u120 Z3308 120)⟩⟩,⟨⟨(R u80 Z709 80),Z4582,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u91 Z1584 91),Z5603,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2700,Z6840,Z2700,Z2700⟩,Z3613⟩,⟨⟨(R u82 Z1027 82),(R (R (R Z4777 u8 8) u72 72) u112 112),(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨(R u101 Z1892 101),Z6024,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u57 Z2929 57),Z7161,(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4000 u8 8) u72 72),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u21 (R u6 Z1105 6) 21),(R (R Z4805 u8 8) u72 72),(R u21 (R u6 Z1105 6) 21),(R u21 (R u6 Z1105 6) 21)⟩,⟨(R u37 Z1960 37),Z6145,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u57 Z2951 57),Z7242,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R (R (R u6 (R Z271 u5 5) 6) u8 8) u38 38),Z4194,(R (R (R u6 (R Z271 u5 5) 6) u8 8) u38 38),(R (R (R u6 (R Z271 u5 5) 6) u8 8) u38 38)⟩,⟨(R u82 Z1350 82),Z5091,(R u82 Z1350 82),(R u82 Z1350 82)⟩,⟨(R u108 Z2259 108),Z6484,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨Z3203,Z7649,Z3203,Z3203⟩⟩,⟨⟨(R u80 Z596 80),(R Z4444 u112 112),(R u80 Z596 80),(R u80 Z596 80)⟩,⟨Z1511,Z5472,Z1511,Z1511⟩,⟨Z2437,Z6731,Z2437,Z2437⟩,⟨Z3378,(R (R Z7795 u35 35) u99 99),Z3378,Z3378⟩⟩,⟨⟨Z765,Z4644,Z765,Z765⟩,⟨(R u80 Z1646 80),Z5776,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u120 Z2781 120),Z6876,(R u120 Z2781 120),(R u120 Z2781 120)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4040 u8 8) u72 72),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1157,(R (R (R Z4831 u8 8) u72 72) u112 112),Z1157,Z1157⟩,⟨(R (R Z2033 u8 8) u38 38),Z6201,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7267,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u1 Z411 1),Z4262,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u91 Z1387 91),Z5171,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u37 Z2296 37),(R (R Z6534 u35 35) u99 99),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨Z3247,Z7680,Z3247,Z3247⟩⟩,⟨⟨(R Z639 u5 5),Z4510,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1528,Z5530,Z1528,Z1528⟩,⟨(R u52 Z2555 52),Z6758,(R u52 Z2555 52),(R u52 Z2555 52)⟩,Z3441⟩,⟨⟨(R u82 Z920 82),Z4686,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨(R Z1735 u38 38),Z5922,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u120 Z2836 120),(R (R Z7059 u35 35) u99 99),(R u120 Z2836 120),(R u120 Z2836 120)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4088,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1203,(R (R Z4858 u8 8) u72 72),Z1203,Z1203⟩,⟨Z2126,Z6256,Z2126,Z2126⟩,⟨(R u121 Z3132 121),Z7348,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z481,Z4340,Z481,Z481⟩,⟨(R u91 Z1422 91),Z5339,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2345,(R (R Z6580 u35 35) u99 99),Z2345,Z2345⟩,⟨Z3276,Z7724,Z3276,Z3276⟩⟩,⟨⟨(R u6 Z680 6),Z4546,(R u6 Z680 6),(R u6 Z680 6)⟩,⟨Z1550,Z5575,Z1550,Z1550⟩,⟨(R u52 Z2649 52),(R (R Z6820 u35 35) u99 99),(R u52 Z2649 52),(R u52 Z2649 52)⟩,Z3551⟩,⟨⟨(R u91 Z980 91),(R (R Z4752 u8 8) u72 72),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u108 Z1862 108),(R (R Z5993 u35 35) u99 99),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u120 Z2901 120),Z7135,(R u120 Z2901 120),(R u120 Z2901 120)⟩,Z3824⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4132,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R (R Z4888 u8 8) u72 72) u112 112),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2161,Z6289,Z2161,Z2161⟩,⟨Z3178,Z7371,Z3178,Z3178⟩⟩,⟨⟨(R u27 Z531 27),Z4388,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R Z1494 u85 85),Z5428,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2382,Z6607,Z2382,Z2382⟩,⟨Z3321,Z7760,Z3321,Z3321⟩⟩,⟨⟨(R Z722 u70 70),Z4590,(R Z722 u70 70),(R Z722 u70 70)⟩,⟨(R u91 Z1591 91),Z5658,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u37 (R u21 Z2716 21) 37),Z6847,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3619⟩,⟨⟨(R u21 Z1043 21),(R (R Z4785 u8 8) u72 72),(R u21 Z1043 21),(R u21 Z1043 21)⟩,⟨(R u101 Z1896 101),Z6102,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u121 Z2933 121),Z7171,(R u121 Z2933 121),(R u121 Z2933 121)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4010 u8 8) u72 72),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u6 Z1115 6),(R (R Z4810 u8 8) u72 72),(R u6 Z1115 6),(R u6 Z1115 6)⟩,⟨(R u37 Z1973 37),Z6162,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u57 Z2956 57),Z7251,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z4208,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R u27 Z1367 27),Z5116,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u108 Z2269 108),(R (R Z6497 u35 35) u99 99),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3207,(R (R Z7655 u35 35) u99 99),Z3207,Z3207⟩⟩,⟨⟨(R u108 (R u80 Z604 80) 108),Z4462,(R u108 (R u80 Z604 80) 108),(R u108 (R u80 Z604 80) 108)⟩,⟨Z1515,Z5494,Z1515,Z1515⟩,⟨(R (R Z2457 u16 16) u44 44),(R (R Z6739 u35 35) u99 99),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z3385,Z7806,Z3385,Z3385⟩⟩,⟨⟨(R u80 Z809 80),(R Z4652 u112 112),(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R u80 Z1652 80),Z5829,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u120 Z2793 120),Z6883,(R u120 Z2793 120),(R u120 Z2793 120)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4048 u8 8) u72 72),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1182,(R (R Z4838 u8 8) u72 72),Z1182,Z1182⟩,⟨(R u120 Z2049 120),Z6221,(R u120 Z2049 120),(R u120 Z2049 120)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7278,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u65 Z441 65),Z4278,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u91 Z1391 91),Z5220,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u101 Z2311 101),Z6540,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3258,Z7692,Z3258,Z3258⟩⟩,⟨⟨(R Z644 u5 5),Z4518,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨Z1536,Z5537,Z1536,Z1536⟩,⟨(R u82 Z2577 82),Z6763,(R u82 Z2577 82),(R u82 Z2577 82)⟩,Z3449⟩,⟨⟨(R u82 Z931 82),Z4700,(R u82 Z931 82),(R u82 Z931 82)⟩,⟨Z1761,Z5961,Z1761,Z1761⟩,⟨(R u120 Z2841 120),(R (R Z7109 u35 35) u99 99),(R u120 Z2841 120),(R u120 Z2841 120)⟩,Z3762⟩⟩,⟨⟨⟨Z88,(R Z4096 u112 112),Z88,Z88⟩,⟨(R (R Z1225 u8 8) u56 56),(R (R Z4863 u8 8) u72 72),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u108 Z2145 108),Z6261,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u121 Z3142 121),Z7354,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z501,Z4348,Z501,Z501⟩,⟨(R u91 Z1426 91),Z5379,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2353 u38 38),(R (R Z6589 u35 35) u99 99),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u120 Z3292 120),(R (R Z7736 u35 35) u99 99),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨Z690,Z4554,Z690,Z690⟩,⟨(R u27 Z1558 27),Z5580,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u52 Z2656 52),Z6826,(R u52 Z2656 52),(R u52 Z2656 52)⟩,Z3569⟩,⟨⟨Z995,(R (R Z4757 u8 8) u72 72),Z995,Z995⟩,⟨(R u37 Z1880 37),Z5998,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u120 (R Z2908 u116 116) 120),(R (R Z7140 u35 35) u99 99),(R u120 (R Z2908 u116 116) 120),(R u120 (R Z2908 u116 116) 120)⟩,Z3840⟩⟩,⟨⟨⟨Z177,Z4142,Z177,Z177⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z4902 u8 8) u72 72),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2193 u44 44),(R (R Z6458 u35 35) u99 99),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨Z3187,Z7376,Z3187,Z3187⟩⟩,⟨⟨(R u91 Z554 91),Z4402,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R Z1499 u85 85),Z5441,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2398,Z6618,Z2398,Z2398⟩,⟨Z3333,(R (R Z7771 u35 35) u99 99),Z3333,Z3333⟩⟩,⟨⟨(R Z749 u16 16),Z4612,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u91 Z1598 91),Z5685,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u101 Z2738 101),(R (R Z6853 u35 35) u99 99),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3635⟩,⟨⟨(R u21 Z1055 21),(R (R Z4791 u8 8) u72 72),(R u21 Z1055 21),(R u21 Z1055 21)⟩,⟨(R u101 Z1901 101),Z6121,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u121 Z2937 121),Z7180,(R u121 Z2937 121),(R u121 Z2937 121)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4020 u8 8) u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u82 Z1139 82),(R (R Z4815 u8 8) u72 72),(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨(R u101 Z1988 101),Z6185,(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨(R u121 Z2976 121),Z7256,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z326 u5 5),(R Z4226 u112 112),(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u91 Z1378 91),Z5136,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R (R u108 Z2274 108) u112 112),Z6501,(R (R u108 Z2274 108) u112 112),(R (R u108 Z2274 108) u112 112)⟩,⟨Z3211,Z7661,Z3211,Z3211⟩⟩,⟨⟨(R u80 Z608 80),Z4470,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨Z1519,Z5507,Z1519,Z1519⟩,⟨(R u57 Z2490 57),Z6746,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3401,Z7817,Z3401,Z3401⟩⟩,⟨⟨(R (R u80 Z826 80) u112 112),(R Z4664 u112 112),(R (R u80 Z826 80) u112 112),(R (R u80 Z826 80) u112 112)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z5852 u112 112),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2799,Z7043,Z2799,Z2799⟩,Z3719⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4068,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R Z1195 u85 85),(R (R Z4844 u8 8) u72 72),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u57 Z2074 57),Z6227,(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R u108 Z3090 108),Z7333,(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨Z455,Z4306,Z455,Z455⟩,⟨(R u27 Z1396 27),Z5329,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u101 Z2320 101),Z6561,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3263,(R (R Z7697 u35 35) u99 99),Z3263,Z3263⟩⟩,⟨⟨Z668,(R Z4526 u112 112),Z668,Z668⟩,⟨Z1540,Z5546,Z1540,Z1540⟩,⟨(R u82 Z2587 82),(R (R Z6770 u35 35) u99 99),(R u82 Z2587 82),(R u82 Z2587 82)⟩,Z3519⟩,⟨⟨(R u82 Z935 82),Z4708,(R u82 Z935 82),(R u82 Z935 82)⟩,⟨(R u52 Z1830 52),Z5965,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u120 Z2887 120),Z7115,(R u120 Z2887 120),(R u120 Z2887 120)⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4112,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u120 Z1234 120),(R (R (R Z4869 u8 8) u72 72) u112 112),(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨Z2152,Z6270,Z2152,Z2152⟩,⟨(R u121 Z3150 121),Z7360,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z508,Z4360,Z508,Z508⟩,⟨(R u91 Z1430 91),Z5405,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2365,(R (R Z6593 u35 35) u99 99),Z2365,Z2365⟩,⟨(R u120 Z3299 120),Z7742,(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩,⟨⟨(R u80 Z701 80),Z4568,(R u80 Z701 80),(R u80 Z701 80)⟩,⟨(R u27 Z1570 27),Z5596,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u52 Z2663 52),Z6833,(R u52 Z2663 52),(R u52 Z2663 52)⟩,Z3579⟩,⟨⟨(R u82 Z1016 82),(R (R Z4766 u8 8) u72 72),(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z6009,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R u57 Z2917 57),Z7146,(R u57 Z2917 57),(R u57 Z2917 57)⟩,Z3859⟩⟩,⟨⟨⟨(R Z190 u72 72),Z4160,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1307,Z4979,Z1307,Z1307⟩,⟨(R u108 Z2203 108),Z6464,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨Z3194,Z7390,Z3194,Z3194⟩⟩,⟨⟨Z560,Z4422,Z560,Z560⟩,⟨Z1503,Z5454,Z1503,Z1503⟩,⟨Z2424,Z6626,Z2424,Z2424⟩,⟨Z3351,(R (R Z7782 u35 35) u99 99),Z3351,Z3351⟩⟩,⟨⟨(R u80 Z754 80),Z4620,(R u80 Z754 80),(R u80 Z754 80)⟩,⟨Z1617,(R Z5735 u112 112),Z1617,Z1617⟩,⟨Z2760,Z6858,Z2760,Z2760⟩,Z3656⟩,⟨⟨(R u21 (R Z1067 u5 5) 21),(R (R Z4796 u8 8) u72 72),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u101 Z1932 101),Z6129,(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨(R u121 Z2941 121),Z7228,(R u121 Z2941 121),(R u121 Z2941 121)⟩,(R (R Z3980 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3992 u8 8) u72 72),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u21 Z1099 21),(R (R Z4801 u8 8) u72 72),(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u101 Z1939 101),(R (R Z6136 u35 35) u99 99),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u57 Z2947 57),Z7235,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z4184,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1345,Z5088,Z1345,Z1345⟩,⟨(R u108 Z2253 108),Z6481,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨Z3200,(R (R Z7643 u35 35) u99 99),Z3200,Z3200⟩⟩,⟨⟨(R Z589 u44 44),Z4438,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1508,Z5467,Z1508,Z1508⟩,⟨(R Z2432 u112 112),Z6702,(R Z2432 u112 112),(R Z2432 u112 112)⟩,⟨Z3373,(R (R Z7789 u35 35) u99 99),Z3373,Z3373⟩⟩,⟨⟨(R u80 Z760 80),Z4632,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u80 Z1640 80),(R Z5772 u112 112),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R Z2778 u38 38),Z6872,(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4030 u8 8) u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u21 Z1152 21),(R (R Z4826 u8 8) u72 72),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨Z2011,Z6196,Z2011,Z2011⟩,⟨(R u121 Z2982 121),(R (R Z7263 u35 35) u99 99),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z350 u72 72),Z4252,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R u91 Z1383 91),Z5147,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u37 Z2290 37),Z6525,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z3240,Z7675,Z3240,Z3240⟩⟩,⟨⟨Z621,Z4494,Z621,Z621⟩,⟨Z1525,Z5516,Z1525,Z1525⟩,⟨Z2541,Z6754,Z2541,Z2541⟩,Z3434⟩,⟨⟨(R u82 (R u65 Z859 65) 82),Z4674,(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨Z1726,Z5906,Z1726,Z1726⟩,⟨(R Z2829 u56 56),Z7056,(R Z2829 u56 56),(R Z2829 u56 56)⟩,Z3747⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4080,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1200 u85 85),(R (R (R Z4852 u8 8) u72 72) u112 112),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u121 Z2106 121),Z6250,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z3106 57),Z7343,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z472,Z4324,Z472,Z472⟩,⟨(R u27 Z1402 27),Z5335,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2339,(R (R Z6572 u35 35) u99 99),Z2339,Z2339⟩,⟨Z3270,(R (R Z7704 u35 35) u99 99),Z3270,Z3270⟩⟩,⟨⟨Z677,Z4536,Z677,Z677⟩,⟨Z1547,(R Z5567 u112 112),Z1547,Z1547⟩,⟨(R Z2642 u116 116),Z6777,(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3546⟩,⟨⟨(R u91 Z973 91),Z4730,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u108 Z1855 108),Z5985,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u120 Z2895 120),Z7129,(R u120 Z2895 120),(R u120 Z2895 120)⟩,Z3817⟩⟩,⟨⟨⟨Z141,Z4124,Z141,Z141⟩,⟨(R u120 Z1245 120),(R (R (R Z4884 u8 8) u72 72) u112 112),(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨(R u108 Z2158 108),Z6284,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨Z3173,(R (R Z7367 u35 35) u99 99),Z3173,Z3173⟩⟩,⟨⟨(R u27 Z518 27),Z4370,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1463,Z5420,Z1463,Z1463⟩,⟨(R Z2379 u112 112),(R (R Z6600 u35 35) u99 99),(R Z2379 u112 112),(R Z2379 u112 112)⟩,⟨(R Z3313 u112 112),Z7756,(R Z3313 u112 112),(R Z3313 u112 112)⟩⟩,⟨⟨(R u80 Z710 80),Z4584,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u91 Z1585 91),Z5606,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u37 Z2703 37),Z6842,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3614⟩,⟨⟨(R u82 Z1029 82),(R (R Z4782 u8 8) u72 72),(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨(R u101 Z1893 101),Z6026,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u121 Z2930 121),Z7164,(R u121 Z2930 121),(R u121 Z2930 121)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4004 u8 8) u72 72),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u6 Z1109 6),(R (R (R Z4806 u8 8) u72 72) u112 112),(R u6 Z1109 6),(R u6 Z1109 6)⟩,⟨(R u37 Z1961 37),Z6146,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u57 Z2952 57),Z7245,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R (R u6 (R Z272 u5 5) 6) u38 38),Z4200,(R (R u6 (R Z272 u5 5) 6) u38 38),(R (R u6 (R Z272 u5 5) 6) u38 38)⟩,⟨Z1352,(R Z5095 u112 112),Z1352,Z1352⟩,⟨(R u108 Z2263 108),Z6486,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨Z3204,Z7650,Z3204,Z3204⟩⟩,⟨⟨(R u108 (R u80 Z598 80) 108),Z4446,(R u108 (R u80 Z598 80) 108),(R u108 (R u80 Z598 80) 108)⟩,⟨Z1512,Z5479,Z1512,Z1512⟩,⟨Z2438,Z6736,Z2438,Z2438⟩,⟨Z3380,(R (R Z7796 u35 35) u99 99),Z3380,Z3380⟩⟩,⟨⟨Z776,Z4646,Z776,Z776⟩,⟨(R u80 Z1648 80),Z5777,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u120 Z2790 120),Z6877,(R u120 Z2790 120),(R u120 Z2790 120)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4042 u8 8) u72 72),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1158,(R (R Z4833 u8 8) u72 72),Z1158,Z1158⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),Z6204,(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7269,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z429,Z4266,Z429,Z429⟩,⟨(R u91 Z1388 91),(R Z5175 u112 112),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u101 Z2304 101),(R (R Z6535 u35 35) u99 99),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3251,Z7685,Z3251,Z3251⟩⟩,⟨⟨(R Z640 u5 5),Z4512,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1530,Z5532,Z1530,Z1530⟩,⟨(R Z2566 u18 18),Z6759,(R Z2566 u18 18),(R Z2566 u18 18)⟩,Z3443⟩,⟨⟨(R u82 Z922 82),Z4688,(R u82 Z922 82),(R u82 Z922 82)⟩,⟨(R Z1737 u38 38),Z5946,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u120 Z2837 120),Z7060,(R u120 Z2837 120),(R u120 Z2837 120)⟩,Z3758⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z4090,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1206,(R (R Z4859 u8 8) u72 72),Z1206,Z1206⟩,⟨Z2135,(R (R Z6257 u35 35) u99 99),Z2135,Z2135⟩,⟨(R u121 Z3136 121),Z7350,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z484,(R Z4342 u112 112),Z484,Z484⟩,⟨(R u91 Z1423 91),(R Z5366 u112 112),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2348,(R (R Z6581 u35 35) u99 99),Z2348,Z2348⟩,⟨Z3277,Z7730,Z3277,Z3277⟩⟩,⟨⟨Z681,Z4548,Z681,Z681⟩,⟨Z1551,Z5576,Z1551,Z1551⟩,⟨(R u52 Z2650 52),Z6821,(R u52 Z2650 52),(R u52 Z2650 52)⟩,Z3563⟩,⟨⟨(R u91 Z982 91),(R (R Z4753 u8 8) u72 72),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R (R Z1867 u99 99) u116 116),(R (R Z5994 u35 35) u99 99),(R (R Z1867 u99 99) u116 116),(R (R Z1867 u99 99) u116 116)⟩,⟨(R u120 Z2905 120),Z7136,(R u120 Z2905 120),(R u120 Z2905 120)⟩,Z3825⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4136,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z4891 u8 8) u72 72),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2163,Z6449,Z2163,Z2163⟩,⟨Z3179,Z7372,Z3179,Z3179⟩⟩,⟨⟨(R u91 Z544 91),Z4390,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1495 u85 85),Z5430,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2388,Z6608,Z2388,Z2388⟩,⟨Z3322,Z7761,Z3322,Z3322⟩⟩,⟨⟨Z724,(R Z4594 u112 112),Z724,Z724⟩,⟨(R u91 Z1592 91),Z5661,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u101 Z2729 101),(R (R Z6848 u35 35) u99 99),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3620⟩,⟨⟨(R u21 Z1044 21),(R (R Z4787 u8 8) u72 72),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u101 Z1897 101),Z6105,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u121 Z2934 121),Z7177,(R u121 Z2934 121),(R u121 Z2934 121)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4011 u8 8) u72 72),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u82 Z1132 82),(R (R Z4811 u8 8) u72 72),(R u82 Z1132 82),(R u82 Z1132 82)⟩,⟨(R u37 Z1974 37),Z6166,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2973 121),Z7252,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z4212,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u27 Z1369 27),Z5125,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R (R u108 Z2271 108) u112 112),(R (R Z6498 u35 35) u99 99),(R (R u108 Z2271 108) u112 112),(R (R u108 Z2271 108) u112 112)⟩,⟨Z3208,(R (R Z7657 u35 35) u99 99),Z3208,Z3208⟩⟩,⟨⟨Z605,Z4464,Z605,Z605⟩,⟨Z1516,Z5496,Z1516,Z1516⟩,⟨(R (R Z2458 u16 16) u44 44),Z6742,(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩,⟨Z3386,Z7809,Z3386,Z3386⟩⟩,⟨⟨(R u80 Z815 80),(R Z4654 u112 112),(R u80 Z815 80),(R u80 Z815 80)⟩,⟨Z1654,(R Z5841 u112 112),Z1654,Z1654⟩,⟨(R u120 Z2794 120),Z7037,(R u120 Z2794 120),(R u120 Z2794 120)⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4052,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1184,(R (R Z4839 u8 8) u72 72),Z1184,Z1184⟩,⟨(R (R Z2059 u72 72) u112 112),Z6224,(R (R Z2059 u72 72) u112 112),(R (R Z2059 u72 72) u112 112)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7280,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u65 Z443 65),(R Z4286 u112 112),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1393 91),Z5313,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u101 Z2313 101),Z6550,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3259,Z7694,Z3259,Z3259⟩⟩,⟨⟨Z647,Z4520,Z647,Z647⟩,⟨Z1537,Z5540,Z1537,Z1537⟩,⟨Z2584,Z6767,Z2584,Z2584⟩,Z3462⟩,⟨⟨(R u82 Z932 82),Z4702,(R u82 Z932 82),(R u82 Z932 82)⟩,⟨Z1762,Z5962,Z1762,Z1762⟩,⟨Z2847,Z7110,Z2847,Z2847⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4100,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z1227 u8 8) u56 56),(R (R Z4865 u8 8) u72 72),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u108 Z2147 108),Z6262,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u121 Z3143 121),Z7356,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z504,Z4350,Z504,Z504⟩,⟨(R u91 Z1427 91),(R Z5401 u112 112),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2354 u38 38),(R (R Z6590 u35 35) u99 99),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3294,(R (R Z7738 u35 35) u99 99),Z3294,Z3294⟩⟩,⟨⟨(R u6 Z691 6),Z4558,(R u6 Z691 6),(R u6 Z691 6)⟩,⟨(R u27 Z1559 27),Z5587,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u52 Z2657 52),Z6827,(R u52 Z2657 52),(R u52 Z2657 52)⟩,Z3570⟩,⟨⟨(R u52 Z999 52),(R (R (R Z4761 u8 8) u72 72) u112 112),(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R u37 Z1882 37),Z6000,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u120 Z2909 120),(R (R Z7142 u35 35) u99 99),(R u120 Z2909 120),(R u120 Z2909 120)⟩,Z3841⟩⟩,⟨⟨⟨Z187,Z4144,Z187,Z187⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z4903 u8 8) u72 72),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R (R Z2194 u35 35) u44 44),(R (R Z6460 u35 35) u99 99),(R (R Z2194 u35 35) u44 44),(R (R Z2194 u35 35) u44 44)⟩,⟨Z3188,Z7386,Z3188,Z3188⟩⟩,⟨⟨(R u91 Z555 91),Z4412,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1500,Z5443,Z1500,Z1500⟩,⟨Z2401,Z6620,Z2401,Z2401⟩,⟨Z3337,(R (R Z7773 u35 35) u99 99),Z3337,Z3337⟩⟩,⟨⟨(R u80 Z751 80),Z4614,(R u80 Z751 80),(R u80 Z751 80)⟩,⟨Z1603,Z5711,Z1603,Z1603⟩,⟨(R u101 Z2740 101),(R (R Z6854 u35 35) u99 99),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3637⟩,⟨⟨(R u21 (R Z1063 u5 5) 21),(R (R (R Z4792 u8 8) u72 72) u112 112),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u101 Z1902 101),Z6122,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u121 Z2938 121),Z7182,(R u121 Z2938 121),(R u121 Z2938 121)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4022 u8 8) u72 72) u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1145 u70 70) u85 85),(R (R Z4816 u8 8) u72 72),(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,⟨(R u101 Z1998 101),Z6188,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u121 Z2977 121),(R (R Z7257 u35 35) u99 99),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z346,Z4234,Z346,Z346⟩,⟨(R u91 Z1379 91),Z5138,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R (R u108 Z2275 108) u112 112),Z6509,(R (R u108 Z2275 108) u112 112),(R (R u108 Z2275 108) u112 112)⟩,⟨Z3219,Z7662,Z3219,Z3219⟩⟩,⟨⟨(R u108 (R u80 Z609 80) 108),Z4474,(R u108 (R u80 Z609 80) 108),(R u108 (R u80 Z609 80) 108)⟩,⟨Z1520,Z5508,Z1520,Z1520⟩,⟨(R u121 Z2516 121),Z6747,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3415,Z7835,Z3415,Z3415⟩⟩,⟨⟨(R (R u80 (R Z827 u72 72) 80) u112 112),(R Z4666 u112 112),(R (R u80 (R Z827 u72 72) 80) u112 112),(R (R u80 (R Z827 u72 72) 80) u112 112)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5854,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2804,(R (R Z7044 u35 35) u99 99),Z2804,Z2804⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4070,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1196 u85 85),(R (R Z4846 u8 8) u72 72),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u121 Z2093 121),Z6230,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u108 Z3094 108),(R (R Z7334 u35 35) u99 99),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨Z459,Z4308,Z459,Z459⟩,⟨(R u27 Z1397 27),Z5330,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u101 Z2322 101),Z6563,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3264,(R (R Z7699 u35 35) u99 99),Z3264,Z3264⟩⟩,⟨⟨Z669,(R Z4528 u112 112),Z669,Z669⟩,⟨Z1541,Z5548,Z1541,Z1541⟩,⟨(R Z2588 u116 116),Z6771,(R Z2588 u116 116),(R Z2588 u116 116)⟩,Z3521⟩,⟨⟨(R u27 Z941 27),Z4722,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1831,Z5966,Z1831,Z1831⟩,⟨(R u120 Z2888 120),Z7116,(R u120 Z2888 120),(R u120 Z2888 120)⟩,Z3811⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4114,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u120 Z1236 120),(R (R Z4874 u8 8) u72 72),(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨(R u108 Z2154 108),Z6272,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨Z3155,Z7361,Z3155,Z3155⟩⟩,⟨⟨Z509,Z4362,Z509,Z509⟩,⟨Z1446,Z5409,Z1446,Z1446⟩,⟨Z2374,(R (R Z6594 u35 35) u99 99),Z2374,Z2374⟩,⟨(R u120 Z3301 120),Z7743,(R u120 Z3301 120),(R u120 Z3301 120)⟩⟩,⟨⟨Z703,Z4570,Z703,Z703⟩,⟨(R u27 Z1571 27),Z5597,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u52 Z2667 52),Z6836,(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3602⟩,⟨⟨(R u82 Z1018 82),(R (R Z4767 u8 8) u72 72),(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨(R u101 Z1889 101),Z6018,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u57 Z2918 57),Z7147,(R u57 Z2918 57),(R u57 Z2918 57)⟩,Z3860⟩⟩,⟨⟨⟨Z191,(R Z4162 u112 112),Z191,Z191⟩,⟨(R Z1329 u18 18),Z5000,(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨Z2209,Z6469,Z2209,Z2209⟩,⟨Z3196,Z7395,Z3196,Z3196⟩⟩,⟨⟨Z565,Z4426,Z565,Z565⟩,⟨Z1504,(R Z5457 u112 112),Z1504,Z1504⟩,⟨Z2427,Z6628,Z2427,Z2427⟩,⟨Z3352,(R (R Z7784 u35 35) u99 99),Z3352,Z3352⟩⟩,⟨⟨(R u80 Z755 80),(R Z4622 u112 112),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1621,(R Z5737 u112 112),Z1621,Z1621⟩,⟨Z2771,Z6860,Z2771,Z2771⟩,Z3661⟩,⟨⟨(R u21 (R Z1068 u5 5) 21),(R (R Z4797 u8 8) u72 72),(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u101 Z1933 101),Z6130,(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨(R u121 Z2942 121),(R (R Z7229 u35 35) u99 99),(R u121 Z2942 121),(R u121 Z2942 121)⟩,(R (R Z3984 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z3996 u8 8) u72 72),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u21 (R u6 Z1103 6) 21),(R (R Z4802 u8 8) u72 72),(R u21 (R u6 Z1103 6) 21),(R u21 (R u6 Z1103 6) 21)⟩,⟨(R Z1957 u70 70),Z6137,(R Z1957 u70 70),(R Z1957 u70 70)⟩,⟨(R u57 Z2949 57),Z7238,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R (R (R u6 (R Z269 u5 5) 6) u8 8) u38 38),Z4188,(R (R (R u6 (R Z269 u5 5) 6) u8 8) u38 38),(R (R (R u6 (R Z269 u5 5) 6) u8 8) u38 38)⟩,⟨(R u82 Z1347 82),Z5089,(R u82 Z1347 82),(R u82 Z1347 82)⟩,⟨(R u108 Z2257 108),Z6482,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨Z3201,Z7646,Z3201,Z3201⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4440,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨Z1509,Z5468,Z1509,Z1509⟩,⟨(R Z2433 u112 112),Z6704,(R Z2433 u112 112),(R Z2433 u112 112)⟩,⟨Z3375,(R (R Z7790 u35 35) u99 99),Z3375,Z3375⟩⟩,⟨⟨Z761,Z4640,Z761,Z761⟩,⟨(R u80 Z1642 80),(R Z5773 u112 112),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R (R Z2779 u38 38) u56 56),Z6873,(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4032 u8 8) u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1154,(R (R Z4827 u8 8) u72 72),Z1154,Z1154⟩,⟨Z2016,(R (R Z6197 u35 35) u99 99),Z2016,Z2016⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7264 u35 35) u99 99),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z352,Z4254,Z352,Z352⟩,⟨(R u91 Z1384 91),Z5155,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u37 Z2291 37),Z6526,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3245,Z7676,Z3245,Z3245⟩⟩,⟨⟨Z622,Z4502,Z622,Z622⟩,⟨Z1526,Z5519,Z1526,Z1526⟩,⟨(R u52 Z2544 52),(R (R Z6755 u35 35) u99 99),(R u52 Z2544 52),(R u52 Z2544 52)⟩,Z3436⟩,⟨⟨(R u82 (R u65 Z866 65) 82),Z4676,(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨(R Z1733 u38 38),Z5910,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R Z2830 u56 56),Z7057,(R Z2830 u56 56),(R Z2830 u56 56)⟩,Z3749⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4082,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1201,(R (R Z4856 u8 8) u72 72),Z1201,Z1201⟩,⟨Z2112,Z6252,Z2112,Z2112⟩,⟨(R u57 Z3112 57),(R (R Z7344 u35 35) u99 99),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z475,Z4326,Z475,Z475⟩,⟨(R u27 Z1404 27),Z5337,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2341,(R (R Z6577 u35 35) u99 99),Z2341,Z2341⟩,⟨Z3271,Z7720,Z3271,Z3271⟩⟩,⟨⟨Z678,Z4542,Z678,Z678⟩,⟨Z1548,Z5572,Z1548,Z1548⟩,⟨(R (R Z2644 u99 99) u116 116),Z6778,(R (R Z2644 u99 99) u116 116),(R (R Z2644 u99 99) u116 116)⟩,Z3547⟩,⟨⟨(R u91 Z977 91),Z4732,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1857,Z5986,Z1857,Z1857⟩,⟨(R u120 Z2899 120),Z7131,(R u120 Z2899 120),(R u120 Z2899 120)⟩,Z3820⟩⟩,⟨⟨⟨Z161,Z4130,Z161,Z161⟩,⟨(R Z1248 u72 72),(R (R (R Z4886 u8 8) u72 72) u112 112),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u108 Z2159 108),Z6285,(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨Z3174,(R (R Z7368 u35 35) u99 99),Z3174,Z3174⟩⟩,⟨⟨(R u27 Z522 27),Z4382,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1476,Z5421,Z1476,Z1476⟩,⟨Z2380,Z6605,Z2380,Z2380⟩,⟨Z3317,Z7757,Z3317,Z3317⟩⟩,⟨⟨(R u80 Z713 80),Z4586,(R u80 Z713 80),(R u80 Z713 80)⟩,⟨(R u91 Z1586 91),Z5655,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u37 (R u21 Z2710 21) 37),Z6845,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3615⟩,⟨⟨Z1032,(R (R Z4783 u8 8) u72 72),Z1032,Z1032⟩,⟨(R u101 Z1894 101),Z6028,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u121 Z2931 121),Z7165,(R u121 Z2931 121),(R u121 Z2931 121)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4006 u8 8) u72 72),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1110,(R (R Z4807 u8 8) u72 72),Z1110,Z1110⟩,⟨(R u37 Z1962 37),Z6149,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u57 Z2953 57),(R (R Z7248 u35 35) u99 99),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z300,Z4202,Z300,Z300⟩,⟨(R u82 Z1353 82),Z5104,(R u82 Z1353 82),(R u82 Z1353 82)⟩,⟨(R u108 Z2264 108),Z6488,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨Z3205,(R (R Z7652 u35 35) u99 99),Z3205,Z3205⟩⟩,⟨⟨(R u80 Z602 80),Z4450,(R u80 Z602 80),(R u80 Z602 80)⟩,⟨Z1513,(R Z5492 u112 112),Z1513,Z1513⟩,⟨Z2443,Z6737,Z2443,Z2443⟩,⟨Z3382,Z7803,Z3382,Z3382⟩⟩,⟨⟨(R u80 Z804 80),Z4648,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u80 Z1649 80),Z5778,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u120 Z2791 120),Z6881,(R u120 Z2791 120),(R u120 Z2791 120)⟩,Z3694⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4044 u8 8) u72 72),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u21 Z1164 21),(R (R Z4836 u8 8) u72 72),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z6209,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7270,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u65 Z434 65),Z4270,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u91 Z1389 91),(R Z5177 u112 112),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u101 Z2307 101),(R (R Z6536 u35 35) u99 99),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3252,(R (R Z7688 u35 35) u99 99),Z3252,Z3252⟩⟩,⟨⟨(R Z642 u5 5),Z4514,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1533,(R Z5535 u112 112),Z1533,Z1533⟩,⟨Z2573,Z6761,Z2573,Z2573⟩,Z3446⟩,⟨⟨(R u82 Z924 82),Z4690,(R u82 Z924 82),(R u82 Z924 82)⟩,⟨Z1759,Z5958,Z1759,Z1759⟩,⟨(R u120 Z2839 120),Z7065,(R u120 Z2839 120),(R u120 Z2839 120)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4092,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1212,(R (R (R Z4861 u8 8) u72 72) u112 112),Z1212,Z1212⟩,⟨(R Z2140 u44 44),(R (R Z6258 u35 35) u99 99),(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u121 Z3137 121),Z7351,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z497,(R Z4343 u112 112),Z497,Z497⟩,⟨(R u91 Z1424 91),Z5376,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2350 u38 38),(R (R Z6582 u35 35) u99 99),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3280,(R (R Z7733 u35 35) u99 99),Z3280,Z3280⟩⟩,⟨⟨(R u6 Z688 6),Z4550,(R u6 Z688 6),(R u6 Z688 6)⟩,⟨Z1552,Z5578,Z1552,Z1552⟩,⟨(R u52 Z2651 52),Z6823,(R u52 Z2651 52),(R u52 Z2651 52)⟩,Z3564⟩,⟨⟨Z985,(R (R Z4755 u8 8) u72 72),Z985,Z985⟩,⟨(R u37 Z1878 37),(R (R Z5996 u35 35) u99 99),(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R u120 (R Z2906 u116 116) 120),(R (R Z7137 u35 35) u99 99),(R u120 (R Z2906 u116 116) 120),(R u120 (R Z2906 u116 116) 120)⟩,Z3830⟩⟩,⟨⟨⟨(R Z166 u8 8),Z4138,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z4892 u8 8) u72 72),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2168,Z6454,Z2168,Z2168⟩,⟨Z3180,Z7374,Z3180,Z3180⟩⟩,⟨⟨(R u91 Z548 91),(R Z4394 u112 112),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1496,Z5431,Z1496,Z1496⟩,⟨Z2389,Z6609,Z2389,Z2389⟩,⟨Z3326,Z7766,Z3326,Z3326⟩⟩,⟨⟨Z738,(R Z4596 u112 112),Z738,Z738⟩,⟨(R u91 Z1596 91),Z5662,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u101 Z2732 101),(R (R Z6850 u35 35) u99 99),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3632⟩,⟨⟨(R u21 Z1046 21),(R (R Z4788 u8 8) u72 72),(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R u101 Z1898 101),Z6106,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u121 Z2935 121),Z7178,(R u121 Z2935 121),(R u121 Z2935 121)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z4012 u8 8) u72 72),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u82 Z1134 82),(R (R Z4812 u8 8) u72 72),(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨(R u101 Z1986 101),Z6169,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨(R u121 Z2974 121),Z7254,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z4214,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u27 Z1372 27),Z5127,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R (R u108 Z2272 108) u112 112),(R (R Z6499 u35 35) u99 99),(R (R u108 Z2272 108) u112 112),(R (R u108 Z2272 108) u112 112)⟩,⟨Z3209,(R (R Z7658 u35 35) u99 99),Z3209,Z3209⟩⟩,⟨⟨(R u108 Z606 108),Z4466,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1517,Z5500,Z1517,Z1517⟩,⟨(R (R Z2460 u16 16) u44 44),Z6743,(R (R Z2460 u16 16) u44 44),(R (R Z2460 u16 16) u44 44)⟩,⟨Z3388,Z7810,Z3388,Z3388⟩⟩,⟨⟨(R u80 (R Z824 u72 72) 80),(R Z4656 u112 112),(R u80 (R Z824 u72 72) 80),(R u80 (R Z824 u72 72) 80)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5850 u112 112),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u120 Z2795 120),Z7041,(R u120 Z2795 120),(R u120 Z2795 120)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4056,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1193,(R (R (R Z4842 u8 8) u72 72) u112 112),Z1193,Z1193⟩,⟨Z2064,Z6225,Z2064,Z2064⟩,⟨Z3052,Z7290,Z3052,Z3052⟩⟩,⟨⟨(R u65 Z447 65),Z4292,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1394,Z5327,Z1394,Z1394⟩,⟨(R u101 Z2316 101),Z6552,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3260,Z7695,Z3260,Z3260⟩⟩,⟨⟨Z665,Z4522,Z665,Z665⟩,⟨Z1538,(R Z5544 u112 112),Z1538,Z1538⟩,⟨(R u82 Z2585 82),Z6768,(R u82 Z2585 82),(R u82 Z2585 82)⟩,Z3463⟩,⟨⟨(R u82 Z933 82),Z4704,(R u82 Z933 82),(R u82 Z933 82)⟩,⟨Z1763,Z5963,Z1763,Z1763⟩,⟨Z2852,Z7112,Z2852,Z2852⟩,Z3783⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4102,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u120 Z1231 120),(R (R Z4866 u8 8) u72 72),(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨Z2148,Z6264,Z2148,Z2148⟩,⟨(R u121 Z3144 121),Z7357,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z506,Z4352,Z506,Z506⟩,⟨(R u91 Z1428 91),(R Z5402 u112 112),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R Z2355 u38 38),(R (R Z6591 u35 35) u99 99),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u120 Z3295 120),(R (R Z7739 u35 35) u99 99),(R u120 Z3295 120),(R u120 Z3295 120)⟩⟩,⟨⟨(R u80 Z698 80),(R Z4562 u112 112),(R u80 Z698 80),(R u80 Z698 80)⟩,⟨(R u27 Z1560 27),Z5590,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u52 Z2661 52),Z6829,(R u52 Z2661 52),(R u52 Z2661 52)⟩,Z3572⟩,⟨⟨(R u52 Z1008 52),(R (R Z4762 u8 8) u72 72),(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R u37 Z1883 37),Z6005,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u120 (R Z2910 u116 116) 120),(R (R Z7143 u35 35) u99 99),(R u120 (R Z2910 u116 116) 120),(R u120 (R Z2910 u116 116) 120)⟩,Z3854⟩⟩,⟨⟨⟨(R Z188 u72 72),Z4148,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4938,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R (R Z2195 u35 35) u44 44),Z6461,(R (R Z2195 u35 35) u44 44),(R (R Z2195 u35 35) u44 44)⟩,⟨Z3192,Z7387,Z3192,Z3192⟩⟩,⟨⟨(R u91 Z557 91),Z4414,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1501,Z5444,Z1501,Z1501⟩,⟨Z2406,Z6622,Z2406,Z2406⟩,⟨Z3339,(R (R Z7774 u35 35) u99 99),Z3339,Z3339⟩⟩,⟨⟨(R u80 Z752 80),Z4616,(R u80 Z752 80),(R u80 Z752 80)⟩,⟨Z1606,Z5714,Z1606,Z1606⟩,⟨(R Z2748 u85 85),(R (R Z6855 u35 35) u99 99),(R Z2748 u85 85),(R Z2748 u85 85)⟩,Z3639⟩,⟨⟨(R u21 (R Z1065 u5 5) 21),(R (R Z4793 u8 8) u72 72),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u101 Z1903 101),Z6125,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u121 Z2939 121),Z7185,(R u121 Z2939 121),(R u121 Z2939 121)⟩,(R (R Z3976 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4024 u8 8) u72 72) u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1148,(R (R (R Z4819 u8 8) u72 72) u112 112),Z1148,Z1148⟩,⟨(R u101 Z1999 101),Z6189,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u121 Z2978 121),(R (R Z7259 u35 35) u99 99),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R Z347 u72 72),Z4242,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u91 Z1380 91),(R Z5141 u112 112),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2276,Z6510,Z2276,Z2276⟩,⟨Z3232,Z7664,Z3232,Z3232⟩⟩,⟨⟨(R u108 (R u80 Z610 80) 108),Z4478,(R u108 (R u80 Z610 80) 108),(R u108 (R u80 Z610 80) 108)⟩,⟨Z1521,Z5510,Z1521,Z1521⟩,⟨(R u121 Z2519 121),Z6748,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3417,Z7840,Z3417,Z3417⟩⟩,⟨⟨(R (R u80 (R Z828 u72 72) 80) u112 112),(R Z4668 u112 112),(R (R u80 (R Z828 u72 72) 80) u112 112),(R (R u80 (R Z828 u72 72) 80) u112 112)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5860,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2806,Z7045,Z2806,Z2806⟩,Z3742⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4072,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1197 u85 85),(R (R Z4847 u8 8) u72 72),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u121 Z2096 121),Z6245,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u108 Z3097 108),Z7335,(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨Z460,Z4312,Z460,Z460⟩,⟨(R u27 Z1398 27),Z5331,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2325,Z6564,Z2325,Z2325⟩,⟨Z3265,(R (R Z7700 u35 35) u99 99),Z3265,Z3265⟩⟩,⟨⟨Z670,Z4530,Z670,Z670⟩,⟨Z1542,Z5549,Z1542,Z1542⟩,⟨Z2594,Z6773,Z2594,Z2594⟩,Z3524⟩,⟨⟨(R u27 Z945 27),Z4724,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u52 Z1834 52),Z5968,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u120 Z2889 120),Z7118,(R u120 Z2889 120),(R u120 Z2889 120)⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4116,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1238,(R (R (R Z4876 u8 8) u72 72) u112 112),Z1238,Z1238⟩,⟨(R u108 Z2155 108),Z6273,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨Z3158,(R (R Z7362 u35 35) u99 99),Z3158,Z3158⟩⟩,⟨⟨Z510,Z4364,Z510,Z510⟩,⟨Z1447,Z5415,Z1447,Z1447⟩,⟨(R Z2376 u112 112),(R (R Z6595 u35 35) u99 99),(R Z2376 u112 112),(R Z2376 u112 112)⟩,⟨Z3303,Z7746,Z3303,Z3303⟩⟩,⟨⟨Z704,Z4572,Z704,Z704⟩,⟨(R u27 Z1572 27),Z5598,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R (R u52 Z2668 52) u56 56),Z6837,(R (R u52 Z2668 52) u56 56),(R (R u52 Z2668 52) u56 56)⟩,Z3603⟩,⟨⟨Z1021,(R (R Z4768 u8 8) u72 72),Z1021,Z1021⟩,⟨(R u101 Z1890 101),Z6020,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u57 Z2924 57),Z7150,(R u57 Z2924 57),(R u57 Z2924 57)⟩,Z3861⟩⟩,⟨⟨⟨(R Z192 u72 72),(R Z4164 u112 112),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1330,Z5065,Z1330,Z1330⟩,⟨(R Z2222 u99 99),Z6472,(R Z2222 u99 99),(R Z2222 u99 99)⟩,⟨Z3197,Z7397,Z3197,Z3197⟩⟩,⟨⟨Z567,Z4428,Z567,Z567⟩,⟨Z1505,Z5461,Z1505,Z1505⟩,⟨(R Z2429 u112 112),Z6665,(R Z2429 u112 112),(R Z2429 u112 112)⟩,⟨Z3353,(R (R Z7785 u35 35) u99 99),Z3353,Z3353⟩⟩,⟨⟨(R u80 Z757 80),(R Z4624 u112 112),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R Z1627 u16 16),Z5741,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R (R Z2774 u38 38) u56 56),Z6862,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,Z3663⟩,⟨⟨Z1095,(R (R Z4798 u8 8) u72 72),Z1095,Z1095⟩,⟨(R u101 Z1934 101),(R (R Z6133 u35 35) u99 99),(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨(R u121 Z2943 121),Z7230,(R u121 Z2943 121),(R u121 Z2943 121)⟩,(R (R Z3986 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z3998 u8 8) u72 72),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u21 Z1104 21),(R (R Z4803 u8 8) u72 72),(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨Z1958,Z6138,Z1958,Z1958⟩,⟨(R u57 Z2950 57),(R (R Z7239 u35 35) u99 99),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R (R (R u6 (R Z270 u5 5) 6) u8 8) u38 38),Z4190,(R (R (R u6 (R Z270 u5 5) 6) u8 8) u38 38),(R (R (R u6 (R Z270 u5 5) 6) u8 8) u38 38)⟩,⟨(R u82 Z1348 82),Z5090,(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨(R u108 Z2258 108),Z6483,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨Z3202,Z7647,Z3202,Z3202⟩⟩,⟨⟨(R u80 Z592 80),(R Z4442 u112 112),(R u80 Z592 80),(R u80 Z592 80)⟩,⟨Z1510,Z5470,Z1510,Z1510⟩,⟨Z2434,Z6710,Z2434,Z2434⟩,⟨Z3376,(R (R Z7794 u35 35) u99 99),Z3376,Z3376⟩⟩,⟨⟨Z764,Z4642,Z764,Z764⟩,⟨(R u80 Z1644 80),Z5774,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u120 Z2780 120),Z6875,(R u120 Z2780 120),(R u120 Z2780 120)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4038 u8 8) u72 72),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1155,(R (R Z4828 u8 8) u72 72),Z1155,Z1155⟩,⟨(R (R Z2032 u38 38) u56 56),(R (R Z6198 u35 35) u99 99),(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7266,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z406,Z4256,Z406,Z406⟩,⟨(R u91 Z1385 91),(R Z5165 u112 112),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u37 Z2294 37),(R (R Z6533 u35 35) u99 99),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨Z3246,Z7679,Z3246,Z3246⟩⟩,⟨⟨Z628,Z4506,Z628,Z628⟩,⟨Z1527,Z5521,Z1527,Z1527⟩,⟨(R u52 Z2553 52),Z6756,(R u52 Z2553 52),(R u52 Z2553 52)⟩,Z3437⟩,⟨⟨(R u82 Z911 82),Z4684,(R u82 Z911 82),(R u82 Z911 82)⟩,⟨(R Z1734 u38 38),(R (R Z5918 u35 35) u99 99),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u120 Z2834 120),Z7058,(R u120 Z2834 120),(R u120 Z2834 120)⟩,Z3754⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z4086,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z1202,(R (R Z4857 u8 8) u72 72),Z1202,Z1202⟩,⟨Z2117,Z6254,Z2117,Z2117⟩,⟨(R u57 Z3118 57),Z7347,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z478,Z4334,Z478,Z478⟩,⟨(R u91 Z1421 91),Z5338,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2342,(R (R Z6578 u35 35) u99 99),Z2342,Z2342⟩,⟨Z3274,Z7721,Z3274,Z3274⟩⟩,⟨⟨(R u6 Z679 6),Z4544,(R u6 Z679 6),(R u6 Z679 6)⟩,⟨Z1549,Z5574,Z1549,Z1549⟩,⟨(R (R Z2645 u99 99) u116 116),Z6819,(R (R Z2645 u99 99) u116 116),(R (R Z2645 u99 99) u116 116)⟩,Z3550⟩,⟨⟨(R u91 Z979 91),(R (R Z4749 u8 8) u72 72),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u108 Z1859 108),Z5990,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u120 Z2900 120),Z7134,(R u120 Z2900 120),(R u120 Z2900 120)⟩,Z3823⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4131,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1254,(R (R (R Z4887 u8 8) u72 72) u112 112),Z1254,Z1254⟩,⟨Z2160,Z6286,Z2160,Z2160⟩,⟨Z3175,(R (R Z7369 u35 35) u99 99),Z3175,Z3175⟩⟩,⟨⟨(R u27 Z524 27),Z4386,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨Z1483,Z5426,Z1483,Z1483⟩,⟨(R Z2381 u112 112),Z6606,(R Z2381 u112 112),(R Z2381 u112 112)⟩,⟨Z3319,Z7758,Z3319,Z3319⟩⟩,⟨⟨Z716,Z4588,Z716,Z716⟩,⟨(R u91 Z1590 91),(R Z5656 u112 112),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u37 Z2714 37),Z6846,(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3616⟩,⟨⟨(R Z1040 u116 116),(R (R Z4784 u8 8) u72 72),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u101 Z1895 101),Z6101,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u121 Z2932 121),Z7166,(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4008 u8 8) u72 72),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u6 Z1111 6),(R (R Z4808 u8 8) u72 72),(R u6 Z1111 6),(R u6 Z1111 6)⟩,⟨(R u37 Z1972 37),Z6158,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u57 Z2955 57),Z7249,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z320,Z4204,Z320,Z320⟩,⟨Z1356,Z5115,Z1356,Z1356⟩,⟨(R u108 Z2265 108),Z6496,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨Z3206,(R (R Z7654 u35 35) u99 99),Z3206,Z3206⟩⟩,⟨⟨(R u80 Z603 80),Z4458,(R u80 Z603 80),(R u80 Z603 80)⟩,⟨Z1514,(R Z5493 u112 112),Z1514,Z1514⟩,⟨Z2449,Z6738,Z2449,Z2449⟩,⟨Z3384,Z7805,Z3384,Z3384⟩⟩,⟨⟨(R u80 Z806 80),(R Z4650 u112 112),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u80 Z1651 80),Z5780,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u120 Z2792 120),Z6882,(R u120 Z2792 120),(R u120 Z2792 120)⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4046 u8 8) u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1180,(R (R Z4837 u8 8) u72 72),Z1180,Z1180⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),Z6210,(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7271,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u65 Z437 65),Z4272,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u91 Z1390 91),Z5191,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u101 Z2310 101),Z6538,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3257,Z7691,Z3257,Z3257⟩⟩,⟨⟨(R Z643 u5 5),Z4516,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1535,Z5536,Z1535,Z1535⟩,⟨(R u82 Z2574 82),Z6762,(R u82 Z2574 82),(R u82 Z2574 82)⟩,Z3447⟩,⟨⟨(R u82 Z930 82),Z4692,(R u82 Z930 82),(R u82 Z930 82)⟩,⟨Z1760,Z5960,Z1760,Z1760⟩,⟨(R u120 Z2840 120),Z7108,(R u120 Z2840 120),(R u120 Z2840 120)⟩,Z3760⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R Z4094 u112 112),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R (R Z1224 u8 8) u56 56),(R (R Z4862 u8 8) u72 72),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u108 Z2144 108),(R (R Z6260 u35 35) u99 99),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u121 Z3138 121),(R (R Z7353 u35 35) u99 99),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z498,(R Z4344 u112 112),Z498,Z498⟩,⟨(R u91 Z1425 91),Z5377,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R Z2351 u38 38),(R (R Z6584 u35 35) u99 99),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3283,(R (R Z7735 u35 35) u99 99),Z3283,Z3283⟩⟩,⟨⟨(R u6 Z689 6),Z4552,(R u6 Z689 6),(R u6 Z689 6)⟩,⟨(R u27 Z1554 27),Z5579,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u52 Z2655 52),Z6824,(R u52 Z2655 52),(R u52 Z2655 52)⟩,Z3566⟩,⟨⟨Z989,(R (R Z4756 u8 8) u72 72),Z989,Z989⟩,⟨(R u37 Z1879 37),Z5997,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u120 (R Z2907 u116 116) 120),(R (R Z7139 u35 35) u99 99),(R u120 (R Z2907 u116 116) 120),(R u120 (R Z2907 u116 116) 120)⟩,Z3833⟩⟩,⟨⟨⟨(R Z167 u8 8),Z4140,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z4901 u8 8) u72 72),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2170,(R (R Z6457 u35 35) u99 99),Z2170,Z2170⟩,⟨Z3181,Z7375,Z3181,Z3181⟩⟩,⟨⟨(R u91 Z550 91),(R Z4396 u112 112),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R Z1498 u85 85),Z5432,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2392,Z6612,Z2392,Z2392⟩,⟨Z3331,(R (R Z7770 u35 35) u99 99),Z3331,Z3331⟩⟩,⟨⟨Z739,Z4602,Z739,Z739⟩,⟨(R u91 Z1597 91),Z5670,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u101 Z2734 101),(R (R Z6851 u35 35) u99 99),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3633⟩,⟨⟨(R u21 Z1051 21),(R (R Z4789 u8 8) u72 72),(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R u101 Z1899 101),Z6108,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u121 Z2936 121),(R (R Z7179 u35 35) u99 99),(R u121 Z2936 121),(R u121 Z2936 121)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4016 u8 8) u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1136,(R (R Z4813 u8 8) u72 72),Z1136,Z1136⟩,⟨(R u101 Z1987 101),Z6170,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨(R u121 Z2975 121),Z7255,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z4218,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u27 Z1377 27),Z5128,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2273 108),(R (R Z6500 u35 35) u99 99),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3210,(R (R Z7659 u35 35) u99 99),Z3210,Z3210⟩⟩,⟨⟨(R u108 Z607 108),Z4468,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1518,Z5506,Z1518,Z1518⟩,⟨(R (R Z2461 u16 16) u44 44),Z6745,(R (R Z2461 u16 16) u44 44),(R (R Z2461 u16 16) u44 44)⟩,⟨Z3390,Z7811,Z3390,Z3390⟩⟩,⟨⟨(R (R u80 (R Z825 u72 72) 80) u112 112),(R Z4662 u112 112),(R (R u80 (R Z825 u72 72) 80) u112 112),(R (R u80 (R Z825 u72 72) 80) u112 112)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z5851 u112 112),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2797,Z7042,Z2797,Z2797⟩,Z3718⟩⟩,⟨⟨⟨Z35,Z4064,Z35,Z35⟩,⟨Z1194,(R (R Z4843 u8 8) u72 72),Z1194,Z1194⟩,⟨(R u57 Z2067 57),Z6226,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R Z3075 u44 44),Z7332,(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨(R u65 Z450 65),Z4304,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u27 Z1395 27),Z5328,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u101 Z2317 101),Z6558,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3262,Z7696,Z3262,Z3262⟩⟩,⟨⟨Z666,Z4524,Z666,Z666⟩,⟨Z1539,Z5545,Z1539,Z1539⟩,⟨(R u82 Z2586 82),Z6769,(R u82 Z2586 82),(R u82 Z2586 82)⟩,Z3517⟩,⟨⟨(R u82 Z934 82),Z4706,(R u82 Z934 82),(R u82 Z934 82)⟩,⟨Z1818,Z5964,Z1818,Z1818⟩,⟨Z2858,Z7113,Z2858,Z2858⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4104,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1232,(R (R Z4867 u8 8) u72 72),Z1232,Z1232⟩,⟨Z2150,Z6269,Z2150,Z2150⟩,⟨(R u121 Z3149 121),Z7359,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z507,Z4358,Z507,Z507⟩,⟨(R u91 Z1429 91),Z5403,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2362,(R (R Z6592 u35 35) u99 99),Z2362,Z2362⟩,⟨Z3297,(R (R Z7740 u35 35) u99 99),Z3297,Z3297⟩⟩,⟨⟨(R u80 Z700 80),(R Z4564 u112 112),(R u80 Z700 80),(R u80 Z700 80)⟩,⟨(R u27 Z1566 27),(R Z5591 u112 112),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u52 Z2662 52),(R (R Z6830 u35 35) u99 99),(R u52 Z2662 52),(R u52 Z2662 52)⟩,Z3575⟩,⟨⟨(R u52 Z1009 52),(R (R Z4765 u8 8) u72 72),(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨(R u37 Z1885 37),Z6006,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u120 (R Z2911 u116 116) 120),(R (R Z7144 u35 35) u99 99),(R u120 (R Z2911 u116 116) 120),(R u120 (R Z2911 u116 116) 120)⟩,Z3858⟩⟩,⟨⟨⟨(R Z189 u72 72),Z4156,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4964,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2197 108),Z6462,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨Z3193,Z7389,Z3193,Z3193⟩⟩,⟨⟨(R u91 Z558 91),Z4418,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1502,Z5452,Z1502,Z1502⟩,⟨Z2420,Z6624,Z2420,Z2420⟩,⟨Z3341,(R (R Z7775 u35 35) u99 99),Z3341,Z3341⟩⟩,⟨⟨(R u80 Z753 80),Z4618,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨Z1608,Z5715,Z1608,Z1608⟩,⟨Z2753,Z6857,Z2753,Z2753⟩,Z3641⟩,⟨⟨(R u21 (R Z1066 u5 5) 21),(R (R Z4794 u8 8) u72 72),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u101 Z1904 101),Z6126,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R u121 Z2940 121),Z7227,(R u121 Z2940 121),(R u121 Z2940 121)⟩,(R (R Z3978 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4026 u8 8) u72 72),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u21 Z1150 21),(R (R Z4823 u8 8) u72 72),(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R u101 Z2000 101),Z6190,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u121 Z2979 121),(R (R Z7260 u35 35) u99 99),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z348 u72 72),Z4244,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u91 Z1381 91),Z5145,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u37 Z2278 37),Z6513,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3233,Z7665,Z3233,Z3233⟩⟩,⟨⟨(R u108 Z611 108),Z4482,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1522,Z5511,Z1522,Z1522⟩,⟨(R u121 Z2529 121),Z6752,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3432,Z7846,Z3432,Z3432⟩⟩,⟨⟨(R (R u80 (R Z829 u72 72) 80) u112 112),(R Z4670 u112 112),(R (R u80 (R Z829 u72 72) 80) u112 112),(R (R u80 (R Z829 u72 72) 80) u112 112)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5882,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2824,Z7048,Z2824,Z2824⟩,Z3743⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4076,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R Z1198 u85 85),(R (R Z4848 u8 8) u72 72),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u121 Z2100 121),Z6248,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R Z3100 u116 116),Z7340,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z466,Z4318,Z466,Z466⟩,⟨(R u27 Z1400 27),(R Z5333 u112 112),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2329,(R (R Z6569 u35 35) u99 99),Z2329,Z2329⟩,⟨Z3267,(R (R Z7702 u35 35) u99 99),Z3267,Z3267⟩⟩,⟨⟨Z671,Z4532,Z671,Z671⟩,⟨Z1545,Z5550,Z1545,Z1545⟩,⟨Z2633,Z6774,Z2633,Z2633⟩,Z3525⟩,⟨⟨(R u91 Z967 91),Z4726,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u52 Z1837 52),Z5982,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u120 Z2893 120),(R (R Z7119 u35 35) u99 99),(R u120 Z2893 120),(R u120 Z2893 120)⟩,Z3814⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4118,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u120 Z1240 120),(R (R Z4882 u8 8) u72 72),(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨(R u108 Z2156 108),Z6276,(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨Z3166,(R (R Z7364 u35 35) u99 99),Z3166,Z3166⟩⟩,⟨⟨Z511,Z4366,Z511,Z511⟩,⟨(R u21 Z1455 21),Z5416,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R Z2377 u112 112),(R (R Z6596 u35 35) u99 99),(R Z2377 u112 112),(R Z2377 u112 112)⟩,⟨(R u120 Z3305 120),Z7747,(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩,⟨⟨Z707,Z4580,Z707,Z707⟩,⟨(R u91 Z1580 91),Z5602,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R (R u52 Z2672 52) u56 56),(R (R Z6839 u35 35) u99 99),(R (R u52 Z2672 52) u56 56),(R (R u52 Z2672 52) u56 56)⟩,Z3604⟩,⟨⟨(R u82 Z1026 82),(R (R Z4776 u8 8) u72 72),(R u82 Z1026 82),(R u82 Z1026 82)⟩,⟨(R u101 Z1891 101),Z6022,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u57 Z2925 57),Z7158,(R u57 Z2925 57),(R u57 Z2925 57)⟩,Z3863⟩⟩,⟨⟨⟨(R Z193 u72 72),Z4178,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R Z1331 u18 18),(R Z5066 u112 112),(R Z1331 u18 18),(R Z1331 u18 18)⟩,⟨(R u108 Z2251 108),Z6473,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨Z3198,(R (R Z7634 u35 35) u99 99),Z3198,Z3198⟩⟩,⟨⟨Z579,Z4430,Z579,Z579⟩,⟨Z1506,Z5462,Z1506,Z1506⟩,⟨(R Z2430 u112 112),Z6666,(R Z2430 u112 112),(R Z2430 u112 112)⟩,⟨Z3359,(R (R Z7786 u35 35) u99 99),Z3359,Z3359⟩⟩,⟨⟨(R u80 Z758 80),Z4628,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R Z1629 u16 16),Z5745,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R (R Z2776 u38 38) u56 56),Z6869,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩,Z3665⟩,⟨⟨(R u21 Z1097 21),(R (R Z4799 u8 8) u72 72),(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R u101 Z1936 101),(R (R Z6134 u35 35) u99 99),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u121 Z2945 121),Z7232,(R u121 Z2945 121),(R u121 Z2945 121)⟩,(R (R Z3988 u8 8) u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31664 ok31664)
