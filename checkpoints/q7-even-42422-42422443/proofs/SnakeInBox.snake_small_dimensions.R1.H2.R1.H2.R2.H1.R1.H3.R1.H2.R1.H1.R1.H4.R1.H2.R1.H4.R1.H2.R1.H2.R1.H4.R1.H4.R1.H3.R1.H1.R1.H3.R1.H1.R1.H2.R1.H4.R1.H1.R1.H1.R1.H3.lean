import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1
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
private def s27208 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359079) (lf 57349) (lf 57349)) (node (lf 1026915284316102818) (lf 7822194192156302082076) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 56630687899719) (lf 87970862596116) (lf 56630687899719) (lf 56630687899719)) (lf 1135037413930598572)) (node (node (lf 945840594210685075) (lf 954848892238331932) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 7315267629) (lf 8486403080700132130846) (lf 7315267629) (lf 7315267629)) (node (lf 14430134419) (lf 129753110380576) (lf 14430134419) (lf 14430134419)) (lf 13872528070710125199416)) (node (node (lf 120409073901723) (lf 1135014320024813612) (lf 120409073901723) (lf 120409073901723)) (node (lf 1482805) (lf 9298167918430513791028) (lf 1482805) (lf 1482805)) (node (lf 53332690034775) (lf 129757271130206) (lf 53332690034775) (lf 53332690034775)) (lf 8658083961)) (node (node (lf 7010483411371519295630) (lf 1035944475614822484) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 8389091357) (lf 6493992581253686394892) (lf 8389091357) (lf 8389091357)) (lf 131407277777095) (lf 3178789))) (node (node (node (lf 2483200005) (lf 3408249) (lf 2483200005) (lf 2483200005)) (node (lf 1384489) (lf 6862999529118679597084) (lf 1384489) (lf 1384489)) (node (lf 876623) (lf 120956211920916) (lf 876623) (lf 876623)) (lf 8657952877)) (node (node (lf 117110136316053) (lf 878297595452440606) (lf 117110136316053) (lf 117110136316053)) (node (lf 1433647) (lf 8412553059507934543912) (lf 1433647) (lf 1433647)) (node (lf 122609976631495) (lf 120957285662756) (lf 122609976631495) (lf 122609976631495)) (lf 16980599003)) (node (node (lf 2214830101) (lf 878304193998700596) (lf 2214830101) (lf 2214830101)) (node (lf 319511) (lf 9372062987713613070400) (lf 319511) (lf 319511)) (node (lf 1843297) (lf 8781713149551467921500) (lf 1843297) (lf 1843297)) (lf 141304359002361)) (node (node (lf 4362346521) (lf 1135030264486920288) (lf 4362346521) (lf 4362346521)) (node (lf 4362592303) (lf 127552744914956) (lf 4362592303) (lf 4362592303)) (lf 66527500754985) (lf 3359023))) (node (node (node (lf 9887797121271134789636) (lf 711652313336627224) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 101716705222821) (lf 8265006121918684200988) (lf 101716705222821) (lf 101716705222821)) (node (lf 1925259) (lf 96767358402586) (lf 1925259) (lf 1925259)) (lf 1666398940121808978)) (node (node (lf 10671546515) (lf 1144021518340046878) (lf 10671546515) (lf 10671546515)) (node (lf 1071953480082833550) (lf 8264925065921484406828) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14832853147) (lf 1441840) (lf 14832853147) (lf 14832853147)) (lf 141304224719069)) (node (node (lf 121506840682645) (lf 1026922978950807610) (lf 121506840682645) (lf 121506840682645)) (node (lf 8120705081) (lf 9372081032898448162936) (lf 8120705081) (lf 8120705081)) (lf 140752589668512) (lf 3227907)) (node (node (lf 1008894837821505688) (lf 1144050654123114616) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 17114325167) (lf 81373390077966) (lf 17114325167) (lf 17114325167)) (lf 136904835899561) (lf 3440961))) (node (node (node (lf 2214715405) (lf 1144021517937393688) (lf 2214715405) (lf 2214715405)) (node (lf 1342130966965354530) (lf 9298167905236374257692) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 6375989263) (lf 9445723842328297963546) (lf 6375989263) (lf 6375989263)) (lf 7852564565)) (node (node (lf 12416393365) (lf 878297596391964716) (lf 12416393365) (lf 12416393365)) (node (lf 4362477613) (lf 9371909854331165917228) (lf 4362477613) (lf 4362477613)) (node (lf 105181121531399715726917660) (lf 129755660517446) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (lf 141304358887647)) (node (node (lf 52228882915343) (lf 1116998270033264704) (lf 52228882915343) (lf 52228882915343)) (node (lf 4228341787) (lf 84671790792716) (lf 4228341787) (lf 4228341787)) (lf 128108474425509) (lf 3178773)) (node (node (lf 88253503491431971867082756) (lf 6346436651858344083484) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 141300197630113) (lf 108861181181966) (lf 141300197630113) (lf 141300197630113)) (lf 16040943843) (lf 3293515)))) (node (node (node (node (lf 286739) (lf 3244397) (lf 286739) (lf 286739)) (node (lf 1368103) (lf 9297933718055750565916) (lf 1368103) (lf 1368103)) (node (lf 127007486189767) (lf 90169885884436) (lf 127007486189767) (lf 127007486189767)) (lf 1135037413527748780)) (node (node (lf 46732801155093) (lf 1008913529384468508) (lf 46732801155093) (lf 46732801155093)) (node (lf 59926403915789) (lf 9371954882630858309662) (lf 59926403915789) (lf 59926403915789)) (node (lf 6241820693) (lf 129753110380576) (lf 6241820693) (lf 6241820693)) (lf 141303956283625)) (node (node (lf 8043618171440365453450) (lf 878307492130979886) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 7852171301) (lf 9298113878533520130106) (lf 7852171301) (lf 7852171301)) (node (lf 52232909938719) (lf 130857453863016) (lf 52232909938719) (lf 52232909938719)) (lf 8658083905)) (node (node (lf 8191210140627843072142) (lf 1144030866671910996) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 4362444829) (lf 8781388846397831544844) (lf 4362444829) (lf 4362444829)) (lf 1071984270166999238) (lf 3227943))) (node (node (node (lf 4764917767) (lf 3506553) (lf 4764917767) (lf 4764917767)) (node (lf 10920724719606218145828) (lf 9297969746852769595420) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1679555) (lf 9445723839029763080212) (lf 1679555) (lf 1679555)) (lf 8657952817)) (node (node (lf 954862087250813074) (lf 864777999202385950) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 4228243471) (lf 8265006128515753967656) (lf 4228243471) (lf 4228243471)) (node (lf 122060220809366) (lf 130852890460196) (lf 122060220809366) (lf 122060220809366)) (lf 17114816699)) (node (node (lf 6241394717) (lf 963877534721294388) (lf 6241394717) (lf 6241394717)) (node (lf 1515671) (lf 9150620998433449492552) (lf 1515671) (lf 1515671)) (node (lf 70925010313249) (lf 9445795942803289505896) (lf 70925010313249) (lf 70925010313249)) (lf 141304358969537)) (node (node (lf 87046201075363972919820312) (lf 1035953271707844708) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 4228341791) (lf 120955675049996) (lf 4228341791) (lf 4228341791)) (lf 66527500738633) (lf 3359031))) (node (node (node (lf 918828892453707914) (lf 878300893584719896) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 128105521160357) (lf 8486403079600620503068) (lf 128105521160357) (lf 128105521160357)) (node (lf 893005) (lf 120956614574106) (lf 893005) (lf 893005)) (lf 2056419)) (node (node (lf 1253401) (lf 878304193193394216) (lf 1253401) (lf 1253401)) (node (lf 1450033) (lf 8264952087519248678956) (lf 1450033) (lf 1450033)) (node (lf 14698569883) (lf 129754184122416) (lf 14698569883) (lf 14698569883)) (lf 1153060609606975708)) (node (node (lf 990879889489084564) (lf 1116999922454822970) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 12953526453) (lf 78074720927756) (lf 12953526453) (lf 12953526453)) (lf 15369789603) (lf 3514795)) (node (node (lf 1335331) (lf 9150395792063801491480) (lf 1335331) (lf 1335331)) (node (lf 4362592289) (lf 84671925010446) (lf 4362592289) (lf 4362592289)) (lf 1117020816129196200) (lf 3195205))) (node (node (node (lf 149536802717708) (lf 878294296783290396) (lf 149536802717708) (lf 149536802717708)) (node (lf 3288702989) (lf 9298185919634883772444) (lf 3288702989) (lf 3288702989)) (node (lf 13893165199) (lf 6493992592248802672672) (lf 13893165199) (lf 13893165199)) (lf 16712114405)) (node (node (lf 32437673631771) (lf 878304193461829676) (lf 32437673631771) (lf 32437673631771)) (node (lf 401449) (lf 9150611975841031946284) (lf 401449) (lf 401449)) (node (lf 139103322218709) (lf 1802332) (lf 139103322218709) (lf 139103322218709)) (lf 140204578824383)) (node (node (lf 122606352326811) (lf 1144019867797536832) (lf 122606352326811) (lf 122606352326811)) (node (lf 16778772667) (lf 8707556834106585333772) (lf 16778772667) (lf 16778772667)) (lf 134705812644005) (lf 3375385)) (node (node (lf 88255274414894044227608580) (lf 7822176177757792567324) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1153027620231053472) (lf 127552879132686) (lf 1153027620231053472) (lf 1153027620231053472)) (lf 68726792478821) (lf 3178845)))) (node (node (node (node (lf 1597579) (lf 3375473) (lf 1597579) (lf 1597579)) (node (lf 88859811084653856798556166) (lf 7822203199355556839452) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1035945575865442498) (lf 8560081965106489327636) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 8523735087)) (node (node (lf 83418980840614172431630340) (lf 1116978478823964700) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 130304007577741) (lf 6862972514117985091624) (lf 130304007577741) (lf 130304007577741)) (node (lf 120960574963860) (lf 8781713116566119088160) (lf 120960574963860) (lf 120960574963860)) (lf 140754200461496)) (node (node (lf 2214830107) (lf 1008913530592428078) (lf 2214830107) (lf 2214830107)) (node (lf 101167217803412) (lf 9150620990736868098106) (lf 101167217803412) (lf 101167217803412)) (node (lf 122610245099679) (lf 140753461313646) (lf 122610245099679) (lf 122610245099679)) (lf 70926889590849)) (node (node (lf 2214846489) (lf 1135024766928781398) (lf 2214846489) (lf 2214846489)) (node (lf 8389042221) (lf 8117360102938608271372) (lf 8389042221) (lf 8389042221)) (lf 1908841) (lf 3457321))) (node (node (node (lf 1638568) (lf 3416479) (lf 1638568) (lf 1638568)) (node (lf 10920940896786848227366) (lf 7822257242551085383708) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 1695939) (lf 87971265249306) (lf 1695939) (lf 1695939)) (lf 8657903665)) (node (node (lf 2080579607) (lf 1008893187278503966) (lf 2080579607) (lf 2080579607)) (node (lf 131403519221927) (lf 9298113868637915480104) (lf 131403519221927) (lf 131403519221927)) (node (lf 1794139) (lf 130852890460196) (lf 1794139) (lf 1794139)) (lf 2072701)) (node (node (lf 6241361933) (lf 1035935128759353396) (lf 6241361933) (lf 6241361933)) (node (lf 104465954029718) (lf 9298167937122211463254) (lf 104465954029718) (lf 104465954029718)) (lf 1585337444088905760) (lf 141304224555201)) (node (node (lf 106113677910169) (lf 1135032463510175844) (lf 106113677910169) (lf 106113677910169)) (node (lf 12953575611) (lf 8191345237617185357836) (lf 12953575611) (lf 12953575611)) (lf 7047028777) (lf 3522871))) (node (node (node (lf 5301985295) (lf 954870333587488792) (lf 5301985295) (lf 5301985295)) (node (lf 15637815465) (lf 8412670146501176623132) (lf 15637815465) (lf 15637815465)) (node (lf 15906611405) (lf 130852219371546) (lf 15906611405) (lf 15906611405)) (lf 2007157)) (node (node (lf 1261038683667218452) (lf 1008913530189774888) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 3288719401) (lf 9297996777246626889772) (lf 3288719401) (lf 3288719401)) (node (lf 53332555817045) (lf 140749300564016) (lf 53332555817045) (lf 53332555817045)) (lf 2089087)) (node (node (lf 1302559) (lf 900827140743299136) (lf 1302559) (lf 1302559)) (node (lf 12953526441) (lf 5682263784414951669772) (lf 12953526441) (lf 12953526441)) (lf 1876069) (lf 3244301)) (node (node (lf 15235063971) (lf 7379409283991684235292) (lf 15235063971) (lf 15235063971)) (node (lf 8657575969) (lf 6493992582353198022670) (lf 8657575969) (lf 8657575969)) (lf 893035) (lf 3342661))) (node (node (node (lf 1812111379) (lf 810733704162213916) (lf 1812111379) (lf 1812111379)) (node (lf 7315234853) (lf 9298275991627431346204) (lf 7315234853) (lf 7315234853)) (node (lf 1071978770998018190) (lf 96767761055776) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 16980549845)) (node (node (lf 10404369013426366930962) (lf 954870334929666092) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 106114751783081) (lf 8265006131814288850990) (lf 106114751783081) (lf 106114751783081)) (node (lf 139103053717661) (lf 1949806) (lf 139103053717661) (lf 139103053717661)) (lf 1153061709118423230)) (node (node (lf 122606352326799) (lf 1117002668079775816) (lf 122606352326799) (lf 122606352326799)) (node (lf 4362559533) (lf 6493974566855176880140) (lf 4362559533) (lf 4362559533)) (lf 1099005867797004452) (lf 3522841)) (node (node (lf 99517413499043) (lf 9150341751067296202780) (lf 99517413499043) (lf 99517413499043)) (node (lf 1728707) (lf 122055320911886) (lf 1728707) (lf 1728707)) (lf 68726792429613) (lf 3293533)))) (node (node (node (node (lf 106663500726410) (lf 3539313) (lf 106663500726410) (lf 106663500726410)) (node (lf 11745419427) (lf 8486285986010308657180) (lf 11745419427) (lf 11745419427)) (node (lf 15570903238) (lf 122055723565076) (lf 15570903238) (lf 15570903238)) (lf 1144045712696983758)) (node (node (lf 99516071190675) (lf 1144021518205829148) (lf 99516071190675) (lf 99516071190675)) (node (lf 1062946280693858444) (lf 7084360464600666636328) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 52232641372183) (lf 8781442902787499622436) (lf 52232641372183) (lf 52232641372183)) (lf 8523849851)) (node (node (lf 1946378253) (lf 1116988374428614702) (lf 1946378253) (lf 1946378253)) (node (lf 466983) (lf 9150593972437638709312) (lf 466983) (lf 466983)) (node (lf 9371954918371161194654) (lf 129757942218856) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 8658034785)) (node (node (lf 6509830175) (lf 1035951072684589152) (lf 6509830175) (lf 6509830175)) (node (lf 11658900736126495326236) (lf 108861046964236) (lf 11658900736126495326236) (lf 11658900736126495326236)) (lf 8121032807) (lf 3244331))) (node (node (node (lf 1171595) (lf 3473791) (lf 1171595) (lf 1171595)) (node (lf 128104447402149) (lf 9297996768450533867548) (lf 128104447402149) (lf 128104447402149)) (node (lf 1794243) (lf 8560009910810986151962) (lf 1794243) (lf 1794243)) (lf 1657395038999347248)) (node (node (lf 84023517438318590189256710) (lf 1035935127282958366) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 131403384938639) (lf 9150611973642008690728) (lf 131403384938639) (lf 131403384938639)) (node (lf 6376087579) (lf 9445777891021384646692) (lf 6376087579) (lf 6376087579)) (lf 141304224768237)) (node (node (lf 86322065875085) (lf 864793392365174842) (lf 86322065875085) (lf 86322065875085)) (node (lf 3825639449) (lf 9372063005305799114848) (lf 3825639449) (lf 3825639449)) (lf 141302345474209) (lf 1157564759124213952)) (node (node (lf 123705863938201) (lf 1135033563021803622) (lf 123705863938201) (lf 123705863938201)) (node (lf 12819325103) (lf 9445732841830971326476) (lf 12819325103) (lf 12819325103)) (lf 136904835915977) (lf 3309885))) (node (node (node (lf 113260302033034) (lf 1026904287253135384) (lf 113260302033034) (lf 113260302033034)) (node (lf 7181131823) (lf 8265105201110486532124) (lf 7181131823) (lf 7181131823)) (node (lf 6375989319) (lf 140747824168986) (lf 6375989319) (lf 6375989319)) (lf 8121131061)) (node (node (lf 10268893333) (lf 1116999921246863400) (lf 10268893333) (lf 10268893333)) (node (lf 401455) (lf 8412616112101741101100) (lf 401455) (lf 401455)) (node (lf 53332555767837) (lf 1622086) (lf 53332555767837) (lf 53332555767837)) (lf 14093889002893577273406)) (node (node (lf 34636831121423) (lf 1008913531800387648) (lf 34636831121423) (lf 34636831121423)) (node (lf 16711622825) (lf 8559955859918876213260) (lf 16711622825) (lf 16711622825)) (lf 7852630117) (lf 3162383)) (node (node (lf 29140078370853) (lf 8412426952121298173980) (lf 29140078370853) (lf 29140078370853)) (node (lf 141300197744801) (lf 96766553096206) (lf 141300197744801) (lf 141300197744801)) (lf 1007723) (lf 3162443))) (node (node (node (lf 10403094675) (lf 864776899690758172) (lf 10403094675) (lf 10403094675)) (node (lf 3288703013) (lf 7379472335485979164702) (lf 3288703013) (lf 3288703013)) (node (lf 14430150867) (lf 1310752) (lf 14430150867) (lf 14430150867)) (lf 16443416757)) (node (node (lf 102814874558611) (lf 1035935128222482476) (lf 102814874558611) (lf 102814874558611)) (node (lf 97318457409704) (lf 8264979113515059462196) (lf 97318457409704) (lf 97318457409704)) (node (lf 9298167940976811278492) (lf 129757136912476) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 70927023841401)) (node (node (lf 105014032031887) (lf 963886881576763476) (lf 105014032031887) (lf 105014032031887)) (node (lf 3959857181) (lf 8560009903114404757516) (lf 3959857181) (lf 3959857181)) (lf 57731273252903) (lf 3293467)) (node (node (lf 125905692598437) (lf 6641602571436743295004) (lf 125905692598437) (lf 125905692598437)) (node (lf 1459212463857270788) (lf 8781713106670514438158) (lf 1459212463857270788) (lf 1459212463857270788)) (lf 139104127590573) (lf 3514795))))) (node (node (node (node (node (lf 155653) (lf 3408231) (lf 155653) (lf 155653)) (node (lf 1026919682362613922) (lf 8264916049926136627228) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 12027736550504854519879) (lf 8117288049742616723476) (lf 12027736550504854519879) (lf 12027736550504854519879)) (lf 1067481769849749676)) (node (node (lf 1220629) (lf 954870333855924252) (lf 1220629) (lf 1220629)) (node (lf 59926672416781) (lf 9298113863140357341214) (lf 59926672416781) (lf 59926672416781)) (node (lf 14698569875) (lf 130852622024736) (lf 14698569875) (lf 14698569875)) (lf 1693423836756607032)) (node (node (lf 6862900449933387776138) (lf 1144021519279570988) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 3825639461) (lf 8265006138411358617658) (lf 3825639461) (lf 3825639461)) (node (lf 69825498701911) (lf 130856782774366) (lf 69825498701911) (lf 69825498701911)) (lf 70927023808609)) (node (node (lf 8191075032088930599054) (lf 1117009268907638868) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 4362510381) (lf 90169349013516) (lf 4362510381) (lf 4362510381)) (lf 131407277777063) (lf 3227941))) (node (node (node (lf 172037) (lf 3424633) (lf 172037) (lf 172037)) (node (lf 26940786663461) (lf 7084360458003596869660) (lf 26940786663461) (lf 26940786663461)) (node (lf 876635) (lf 127553281785876) (lf 876635) (lf 876635)) (lf 7449976881)) (node (node (lf 117110136348821) (lf 878300893987373086) (lf 117110136348821) (lf 117110136348821)) (node (lf 3288719375) (lf 8486340035802906968104) (lf 3288719375) (lf 3288719375)) (node (lf 118211661586583) (lf 122056797306916) (lf 118211661586583) (lf 118211661586583)) (lf 16980598971)) (node (node (lf 51129505521685) (lf 864790093830291508) (lf 51129505521685) (lf 51129505521685)) (node (lf 1396149973103722518) (lf 9372081002112122585152) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 70925010329693) (lf 9445795937305731367006) (lf 70925010329693) (lf 70925010329693)) (lf 141304359002337)) (node (node (lf 6509830169) (lf 1144037459983581280) (lf 6509830169) (lf 6509830169)) (node (lf 4362592287) (lf 129751768203276) (lf 4362592287) (lf 4362592287)) (lf 8121032805) (lf 3440943))) (node (node (node (lf 94568470126730) (lf 878288798956634136) (lf 94568470126730) (lf 94568470126730)) (node (lf 11879653541) (lf 8412580074508629049372) (lf 11879653541) (lf 11879653541)) (node (lf 8634058124478226382986) (lf 8117360110635189665818) (lf 8634058124478226382986) (lf 8634058124478226382986)) (lf 2056437)) (node (node (lf 14429642899) (lf 878296496611885096) (lf 14429642899) (lf 14429642899)) (node (lf 1071961176731410574) (lf 9371729710346070769708) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14967070931) (lf 120958090969136) (lf 14967070931) (lf 14967070931)) (lf 141304224653533)) (node (node (lf 121506840682637) (lf 1026927929907249210) (lf 121506840682637) (lf 121506840682637)) (node (lf 3825541145) (lf 5682236762817187397644) (lf 3825541145) (lf 3825541145)) (lf 140752589652128) (lf 3293443)) (node (node (lf 1008911880453079196) (lf 1144050657881211000) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 17114325151) (lf 81373390077966) (lf 17114325151) (lf 17114325151)) (lf 128108474212521) (lf 3522881))) (node (node (node (lf 3288457229) (lf 711654512359882780) (lf 3288457229) (lf 3288457229)) (node (lf 1417261) (lf 9371954881531346681884) (lf 1417261) (lf 1417261)) (node (lf 7449731087) (lf 8707908122574102265882) (lf 7449731087) (lf 7449731087)) (lf 7852564533)) (node (node (lf 12416458905) (lf 810742500255236140) (lf 12416458905) (lf 12416458905)) (node (lf 401453) (lf 9298167914032467279916) (lf 401453) (lf 401453)) (node (lf 105181121517887267174711324) (lf 130855172161606) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (lf 141304358887615)) (node (node (lf 88521357615255) (lf 1116999922857476160) (lf 88521357615255) (lf 88521357615255)) (node (lf 483355) (lf 8117261023746805940236) (lf 483355) (lf 483355)) (lf 130307497681061) (lf 3227925)) (node (node (lf 88255274414894044227608610) (lf 6420223628153316507676) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 869299194036617376) (lf 1163278) (lf 869299194036617376) (lf 869299194036617376)) (lf 16846282987) (lf 3342667)))) (node (node (node (node (lf 1161947396767268868) (lf 3309933) (lf 1161947396767268868) (lf 1161947396767268868)) (node (lf 3154452519) (lf 9371720694350722990108) (lf 3154452519) (lf 3154452519)) (node (lf 127008023060679) (lf 96766955749396) (lf 127008023060679) (lf 127008023060679)) (lf 1957999)) (node (node (lf 46732801187861) (lf 1026906486276390940) (lf 46732801187861) (lf 46732801187861)) (node (lf 7315234829) (lf 6862963506918730334248) (lf 7315234829) (lf 7315234829)) (node (lf 12544308438262509879316) (lf 8191345248612301635616) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 141303956185273)) (node (node (lf 8043618172539877081226) (lf 900827139535339566) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 11363716797751741415444) (lf 9298167921729048674362) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 69825364418591) (lf 140753058660456) (lf 69825364418591) (lf 69825364418591)) (lf 70927023611969)) (node (node (lf 8191210140077751713934) (lf 1008923977362178134) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8389140525) (lf 7305703363693911605260) (lf 8389140525) (lf 8389140525)) (lf 1071984270166999206) (lf 3375401))) (node (node (node (lf 13490266265) (lf 3539321) (lf 13490266265) (lf 13490266265)) (node (lf 89464347826477860678582308) (lf 9371756723147742019612) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1794253) (lf 9445732846229017837588) (lf 1794253) (lf 1794253)) (lf 8657936489)) (node (node (lf 954862087519248530) (lf 878307491057238046) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 7449468943) (lf 8412616109902717845544) (lf 7449468943) (lf 7449468943)) (node (lf 118211594469526) (lf 140748495257636) (lf 118211594469526) (lf 118211594469526)) (lf 16846250171)) (node (node (lf 1946329101) (lf 1008913530995081268) (lf 1946329101) (lf 1946329101)) (node (lf 1564839) (lf 9150593983432754987092) (lf 1564839) (lf 1564839)) (lf 1585337444088922204) (lf 141304358772929)) (node (node (lf 88521357631641) (lf 1117018061242564708) (lf 88521357631641) (lf 88521357631641)) (node (lf 8523341883) (lf 127552744914956) (lf 8523341883) (lf 8523341883)) (lf 66527500738601) (lf 3408183))) (node (node (node (lf 1171471) (lf 878304192119652376) (lf 1171471) (lf 1171471)) (node (lf 15637749925) (lf 9150485866255372320796) (lf 15637749925) (lf 15637749925)) (node (lf 630797) (lf 122056126218266) (lf 630797) (lf 630797)) (lf 2056403)) (node (node (lf 18143619768341) (lf 878307491728326696) (lf 18143619768341) (lf 18143619768341)) (node (lf 26941189365801) (lf 9297969755648862617644) (lf 26941189365801) (lf 26941189365801)) (node (lf 16846119067) (lf 130853695766576) (lf 16846119067) (lf 16846119067)) (lf 1153060609606910172)) (node (node (lf 990879889489084556) (lf 1135009370007896122) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 12416622761) (lf 8559928838321111941132) (lf 12416622761) (lf 12416622761)) (lf 15504007331) (lf 3547567)) (node (node (lf 303139) (lf 6198817663272125448220) (lf 303139) (lf 303139)) (node (lf 4362543137) (lf 84671925010446) (lf 4362543137) (lf 4362543137)) (lf 1117020815994978472) (lf 3227973))) (node (node (node (lf 149536802865164) (lf 774704907143184412) (lf 149536802865164) (lf 149536802865164)) (node (lf 7315267629) (lf 9371972895929856196636) (lf 7315267629) (lf 7315267629)) (node (lf 16040845519) (lf 90170691190816) (lf 16040845519) (lf 16040845519)) (lf 16712114389)) (node (node (lf 10404224882845128286226) (lf 864785695783780396) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 532529) (lf 9150620983040286703660) (lf 532529) (lf 532529)) (node (lf 123709890928797) (lf 1818718) (lf 123709890928797) (lf 123709890928797)) (lf 140203773386943)) (node (node (lf 88521357582479) (lf 1144021520621748288) (lf 88521357582479) (lf 88521357582479)) (node (lf 137451705688218) (lf 8781343810401557757964) (lf 137451705688218) (lf 137451705688218)) (lf 134706081079461) (lf 3408153)) (node (node (lf 95119098552483) (lf 8264898035527627112476) (lf 95119098552483) (lf 95119098552483)) (node (lf 9445602264933327044768) (lf 129751902421006) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 8389501029) (lf 3195229)))) (node (node (node (node (lf 1335443) (lf 3441009) (lf 1335443) (lf 1335443)) (node (lf 11342766243) (lf 7895990175650529263644) (lf 11342766243) (lf 11342766243)) (node (lf 1646665) (lf 108861583835156) (lf 1646665) (lf 1646665)) (lf 69826438291503)) (node (node (lf 83418980840616371454885892) (lf 1116999920441557020) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 130303739076749) (lf 7084333443002902364200) (lf 130303739076749) (lf 130303739076749)) (node (lf 134154714497172) (lf 96768029491236) (lf 134154714497172) (lf 134154714497172)) (lf 136905574121656)) (node (node (lf 15944730714125) (lf 1026916381881040942) (lf 15944730714125) (lf 15944730714125)) (node (lf 134152768102564) (lf 9298194943326812946490) (lf 134152768102564) (lf 134152768102564)) (node (lf 140202699579551) (lf 127558113624156) (lf 140202699579551) (lf 140202699579551)) (lf 8658067553)) (node (node (lf 35736342749209) (lf 1144031966183538774) (lf 35736342749209) (lf 35736342749209)) (node (lf 8389042205) (lf 8560081960708442816524) (lf 8389042205) (lf 8389042205)) (lf 7047274597) (lf 3522857))) (node (node (node (lf 13423149208) (lf 3359103) (lf 13423149208) (lf 13423149208)) (node (lf 10920940896786848227364) (lf 8264979100320919928860) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 1794255) (lf 87971265249306) (lf 1794255) (lf 1794255)) (lf 1657395038999380072)) (node (node (lf 5838675991) (lf 1008913529518686238) (lf 5838675991) (lf 5838675991)) (node (lf 105015240155279) (lf 8412724196293774934056) (lf 105015240155279) (lf 105015240155279)) (node (lf 6376104027) (lf 8781641061171104284708) (lf 6376104027) (lf 6376104027)) (lf 8658067565)) (node (node (lf 88521223397525) (lf 1116999922052169780) (lf 88521223397525) (lf 88521223397525)) (node (lf 1515577) (lf 9298185957018279116896) (lf 1515577) (lf 1515577)) (lf 141302345490653) (lf 141303956119745)) (node (node (lf 123705863954585) (lf 1144039659006836836) (lf 123705863954585) (lf 123705863954585)) (node (lf 12953575599) (lf 8560280119092047478796) (lf 12953575599) (lf 12953575599)) (lf 136904835916005) (lf 3178813))) (node (node (node (lf 9961593105864873598982) (lf 963877532842246168) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 15637881001) (lf 9150539909450900865052) (lf 15637881001) (lf 15637881001)) (node (lf 14832738445) (lf 140747824168986) (lf 14832738445) (lf 14832738445)) (lf 8389599349)) (node (node (lf 1261038684137005078) (lf 1026913083346157608) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 3288719401) (lf 7379562415175108132908) (lf 3288719401) (lf 3288719401)) (node (lf 68725718605853) (lf 8191345257408394657840) (lf 68725718605853) (lf 68725718605853)) (lf 70927023726687)) (node (node (lf 18144022454287) (lf 954870336271843392) (lf 18144022454287) (lf 18144022454287)) (node (lf 12953526425) (lf 5903624713299868942348) (lf 12953526425) (lf 12953526425)) (lf 7315693667) (lf 3260685)) (node (node (lf 15235080355) (lf 7822131141761518780444) (lf 15235080355) (lf 15235080355)) (node (lf 96718788228421268019740704) (lf 90169483231246) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 8255299691) (lf 3162439))) (node (node (node (lf 5570256915) (lf 878300893853155356) (lf 5570256915) (lf 5570256915)) (node (lf 368653) (lf 9372062967922403770396) (lf 368653) (lf 368653)) (node (lf 5839167571) (lf 96767761055776) (lf 5839167571) (lf 5839167571)) (lf 16980549813)) (node (node (lf 87421711769747) (lf 1008913530458210348) (lf 87421711769747) (lf 87421711769747)) (node (lf 106114751766697) (lf 9298167915131978907694) (lf 106114751766697) (lf 106114751766697)) (node (lf 9298167940976811344076) (lf 2097280) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 1153061708313116862)) (node (node (lf 122608365609119) (lf 1117002671837872200) (lf 122608365609119) (lf 122608365609119)) (node (lf 4362559517) (lf 87970325725196) (lf 4362559517) (lf 4362559517)) (lf 1099008066820260004) (lf 3162395)) (node (node (lf 125905692565667) (lf 9297915703657241051164) (lf 125905692565667) (lf 125905692565667)) (node (lf 1859779) (lf 140747018862606) (lf 1859779) (lf 1859779)) (lf 110016824868412175078228012) (lf 3342685)))) (node (node (node (node (lf 1409392645) (lf 3391859) (lf 1409392645) (lf 1409392645)) (node (lf 15503515811) (lf 9150368772665060474908) (lf 15503515811) (lf 15503515811)) (node (lf 647245) (lf 127553281785876) (lf 647245) (lf 647245)) (lf 1076488969238724782)) (node (node (lf 99516339626131) (lf 878294296917508126) (lf 99516339626131) (lf 99516339626131)) (node (lf 129754184654988) (lf 7084387486198430908456) (lf 129754184654988) (lf 129754184654988)) (node (lf 1540282755446358086) (lf 108862657576996) (lf 1540282755446358086) (lf 1540282755446358086)) (lf 8523833403)) (node (node (lf 51129237069837) (lf 1116999921649516590) (lf 51129237069837) (lf 51129237069837)) (node (lf 466967) (lf 9298167925027583557696) (lf 466967) (lf 466967)) (node (lf 9371954918371161129118) (lf 140753058660456) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 8658034753)) (node (node (lf 53330676293663) (lf 1117015862219309152) (lf 53330676293663) (lf 53330676293663)) (node (lf 11658900736126092673052) (lf 1146892) (lf 11658900736126092673052) (lf 11658900736126092673052)) (lf 7047274569) (lf 3260715))) (node (node (node (lf 1269899) (lf 3539327) (lf 1269899) (lf 1269899)) (node (lf 11879653543) (lf 9371783744745506291740) (lf 11879653543) (lf 11879653543)) (node (lf 1925315) (lf 8707583863400931000346) (lf 1925315) (lf 1925315)) (lf 1657395038865129520)) (node (node (lf 10268893331) (lf 1116999920575774750) (lf 10268893331) (lf 10268893331)) (node (lf 131404458745999) (lf 9150620980841263448104) (lf 131404458745999) (lf 131404458745999)) (node (lf 14967087323) (lf 8781713118765142343716) (lf 14967087323) (lf 14967087323)) (lf 141304224768221)) (node (node (lf 121506572230805) (lf 878307492936286266) (lf 121506572230805) (lf 121506572230805)) (node (lf 8120639541) (lf 9150621013826612281444) (lf 8120639541) (lf 8120639541)) (lf 140752589668572) (lf 1157564758855778496)) (node (node (lf 123708011454621) (lf 1144040762276560998) (lf 123708011454621) (lf 123708011454621)) (node (lf 12819325087) (lf 8781695091172493295628) (lf 12819325087) (lf 12819325087)) (lf 136904835915945) (lf 3326269))) (node (node (node (lf 113261375774858) (lf 1035935126880305176) (lf 113261375774858) (lf 113261375774858)) (node (lf 1342104577880981538) (lf 9371909845535072895004) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 7449731143) (lf 8191345245313766752282) (lf 7449731143) (lf 7449731143)) (lf 8389566565)) (node (node (lf 10805780631) (lf 1135014319756378152) (lf 10805780631) (lf 10805780631)) (node (lf 35737416605737) (lf 9150485875051465343020) (lf 35737416605737) (lf 35737416605737)) (node (lf 68725987057693) (lf 120959567364166) (lf 68725987057693) (lf 68725987057693)) (lf 14093889002892771967038)) (node (node (lf 52229017165839) (lf 1026926277485690944) (lf 52229017165839) (lf 52229017165839)) (node (lf 16711622809) (lf 5903651734897633214476) (lf 16711622809) (lf 16711622809)) (lf 7315693605) (lf 3211535)) (node (node (lf 55528357437477) (lf 9150296715071022415900) (lf 55528357437477) (lf 55528357437477)) (node (lf 106115288670369) (lf 96766553096206) (lf 106115288670369) (lf 106115288670369)) (lf 16040960235) (lf 3195211))) (node (node (node (lf 14161191059) (lf 878307490923020316) (lf 14161191059) (lf 14161191059)) (node (lf 26941055082509) (lf 7895981169550786134046) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698586323) (lf 120957017227296) (lf 14698586323) (lf 14698586323)) (lf 9298276040562678857908)) (node (node (lf 120407060603027) (lf 1116987274916986924) (lf 120407060603027) (lf 120407060603027)) (node (lf 105564995961004) (lf 9297996781644673400884) (lf 105564995961004) (lf 105564995961004)) (node (lf 9298154428528259072156) (lf 130856648556636) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 8658083965)) (node (node (lf 122606218076303) (lf 1008922874092453972) (lf 122606218076303) (lf 122606218076303)) (node (lf 8389091381) (lf 8707583855704349605900) (lf 8389091381) (lf 8389091381)) (lf 13208364209916567371814) (lf 3326235)) (node (node (lf 125906229469349) (lf 6862963500321660567580) (lf 125906229469349) (lf 125906229469349)) (node (lf 1459221259950292996) (lf 84672327663636) (lf 1459221259950292996) (lf 1459221259950292996)) (lf 130307497500845) (lf 3539297))))) (node (node (node (node (node (lf 286725) (lf 3424615) (lf 286725) (lf 286725)) (node (lf 1026919682631049378) (lf 8412490002516081475612) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 12027664488512367419398) (lf 8560009907512451268628) (lf 12027664488512367419398) (lf 12027664488512367419398)) (lf 1135037413930401964)) (node (node (lf 29139004497941) (lf 963877533110681628) (lf 29139004497941) (lf 29139004497941)) (node (lf 3020201997) (lf 9150593953745941037086) (lf 3020201997) (lf 3020201997)) (node (lf 8043744303020015894674) (lf 140748226822176) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 1693419988130267192)) (node (node (lf 8043492070650799079562) (lf 878300895061114926) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 3825639445) (lf 9298023806540972556346) (lf 3825639445) (lf 3825639445)) (node (lf 53332690001951) (lf 140752387571806) (lf 53332690001951) (lf 53332690001951)) (lf 70927023808577)) (node (node (lf 8191210140627843104918) (lf 1135023663659057236) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4362510365) (lf 90169349013516) (lf 4362510365) (lf 4362510365)) (lf 131407143526599) (lf 3309861))) (node (node (node (lf 303109) (lf 3449251) (lf 303109) (lf 303109)) (node (lf 57727649128485) (lf 7822230220953321111580) (lf 57727649128485) (lf 57727649128485)) (node (lf 1486246157188972620) (lf 140747421515796) (lf 1486246157188972620) (lf 1486246157188972620)) (lf 8657952873)) (node (node (lf 810733705035423890) (lf 837756401438113822) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 7449485359) (lf 9150422822457658785832) (lf 7449485359) (lf 7449485359)) (node (lf 122609976533143) (lf 127554355527716) (lf 122609976533143) (lf 122609976533143)) (lf 17114816747)) (node (node (lf 2214830093) (lf 878307492533633076) (lf 2214830093) (lf 2214830093)) (node (lf 1564857) (lf 8486529204579442917448) (lf 1564857) (lf 1564857)) (node (lf 53332690051105) (lf 9445804944504986124382) (lf 53332690051105) (lf 53332690051105)) (lf 141304359002305)) (node (node (lf 53330676293657) (lf 1144037463741677664) (lf 53330676293657) (lf 53330676293657)) (node (lf 8523358271) (lf 130851279847436) (lf 8523358271) (lf 8523358271)) (lf 7047258185) (lf 3391797))) (node (node (node (lf 112160656171146) (lf 878294296514854936) (lf 112160656171146) (lf 112160656171146)) (node (lf 128104984289445) (lf 9150449837458353291292) (lf 128104984289445) (lf 128104984289445)) (node (lf 1679437) (lf 108861986488346) (lf 1679437) (lf 1679437)) (lf 2007267)) (node (node (lf 14429708439) (lf 878297596123529256) (lf 14429708439) (lf 14429708439)) (node (lf 8781505959783715618958) (lf 6862999537914772619308) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16846151899) (lf 122057602613296) (lf 16846151899) (lf 16846151899)) (lf 139104664527069)) (node (node (lf 121506572181645) (lf 1035935129162006586) (lf 121506572181645) (lf 121506572181645)) (node (lf 8120639529) (lf 6051171644292049518604) (lf 8120639529) (lf 8120639529)) (lf 6913040483) (lf 3318163)) (node (node (lf 1008911880453079192) (lf 1144052856904466556) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 9371810785588751483038) (lf 8117234003248553295886) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 136904835670185) (lf 3547567))) (node (node (node (lf 3288604687) (lf 878288799225069596) (lf 3288604687) (lf 3288604687)) (node (lf 3288703013) (lf 8486529180390187106332) (lf 3288703013) (lf 3288703013)) (node (lf 14966972615) (lf 9445777885523826507802) (lf 14966972615) (lf 14966972615)) (lf 7852433461)) (node (node (lf 828750302635278484) (lf 878300894926897196) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 4362477609) (lf 9371954890327439704108) (lf 4362477609) (lf 4362477609)) (node (lf 105181121531399715324264476) (lf 140750776959046) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (lf 141304358756543)) (node (node (lf 88521357615247) (lf 1135012668542779456) (lf 88521357615247) (lf 88521357615247)) (node (lf 138001528610971) (lf 8191048000041778364428) (lf 138001528610971) (lf 138001528610971)) (lf 134706081112293) (lf 3277077)) (node (node (lf 88255274378863047984037892) (lf 6862945485923151052828) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1153027620231119024) (lf 120955809267726) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 1941613) (lf 3391829)))) (node (node (node (node (lf 1204363) (lf 3342701) (lf 1204363) (lf 1204363)) (node (lf 6912548903) (lf 6862972507520915324956) (lf 6912548903) (lf 6912548903)) (node (lf 963883583378350274) (lf 96766955749396) (lf 963883583378350274) (lf 963883583378350274)) (lf 8523735143)) (node (node (lf 83417800140907063963435012) (lf 1026927927893983260) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 97318390243469) (lf 8486276985408123666472) (lf 97318390243469) (lf 97318390243469)) (node (lf 121510330785941) (lf 8560280130087163756576) (lf 121510330785941) (lf 121510330785941)) (lf 140754200461544)) (node (node (lf 1286173) (lf 954870335063883822) (lf 1286173) (lf 1286173)) (node (lf 101716973625493) (lf 8486529196882861523002) (lf 101716973625493) (lf 101716973625493)) (node (lf 140202833862871) (lf 130857722298476) (lf 140202833862871) (lf 140202833862871)) (lf 8658067577)) (node (node (lf 1318945) (lf 1026938375871692886) (lf 1318945) (lf 1318945)) (node (lf 8389140509) (lf 96766418878476) (lf 8389140509) (lf 8389140509)) (lf 1044962122311188646) (lf 3408169))) (node (node (node (lf 1376408) (lf 3187075) (lf 1376408) (lf 1376408)) (node (lf 10920940892388331929636) (lf 7084387479601361141788) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 1925325) (lf 9445804903823055896596) (lf 1925325) (lf 1925325)) (lf 7315726385)) (node (node (lf 954862087519273109) (lf 954870333990141982) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 91277957943850287122137102) (lf 9150485872852442087464) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 122060220711062) (lf 127554355527716) (lf 122060220711062) (lf 122060220711062)) (lf 16846119099)) (node (node (lf 51129237020685) (lf 1026919680415924276) (lf 51129237020685) (lf 51129237020685)) (node (lf 1564823) (lf 9298185950421209350228) (lf 1564823) (lf 1564823)) (lf 12987084341976450695200) (lf 141304224751841)) (node (node (lf 106113677910173) (lf 1117018065000661092) (lf 106113677910173) (lf 106113677910173)) (node (lf 8523341871) (lf 130851279847436) (lf 8523341871) (lf 8523341871)) (lf 8121032777) (lf 3424567))) (node (node (node (lf 3154370575) (lf 864774700667502616) (lf 3154370575) (lf 3154370575)) (node (lf 12416589993) (lf 9298059818845317169180) (lf 12416589993) (lf 12416589993)) (node (lf 7315628109) (lf 127553684439066) (lf 7315628109) (lf 7315628109)) (lf 1859795)) (node (node (lf 1261025489527685140) (lf 954870334661230632) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 35737416622125) (lf 7084387488397454164012) (lf 35737416622125) (lf 35737416622125)) (node (lf 9224371956933029675162) (lf 120958090969136) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 1139548161054703836)) (node (node (lf 990878240020267148) (lf 1135014320964337722) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12416622745) (lf 8707502790911056789516) (lf 12416622745) (lf 12416622745)) (lf 15772442787) (lf 3383707)) (node (node (lf 319523) (lf 6420178592157042720796) (lf 319523) (lf 319523)) (node (lf 4362477601) (lf 87970459942926) (lf 4362477601) (lf 4362477601)) (lf 1925227) (lf 3260741))) (node (node (node (lf 1204243) (lf 878296495806578716) (lf 1204243) (lf 1204243)) (node (lf 368677) (lf 9150620974244193681436) (lf 368677) (lf 368677)) (node (lf 14966972559) (lf 8707601881097975398432) (lf 14966972559) (lf 14966972559)) (lf 16712114357)) (node (node (lf 10404368998033204142098) (lf 878307491996762156) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 97318524526761) (lf 8264952088618760306734) (lf 97318524526761) (lf 97318524526761)) (node (lf 139103322218701) (lf 1900648) (lf 139103322218701) (lf 139103322218701)) (lf 1153061709118554334)) (node (node (lf 122606352326807) (lf 1026930679290298440) (lf 122606352326807) (lf 122606352326807)) (node (lf 16778748058) (lf 9445426597056309575692) (lf 16778748058) (lf 16778748058)) (lf 1099008067021611234) (lf 3424537)) (node (node (lf 99517145063587) (lf 8412471988117571960860) (lf 99517145063587) (lf 99517145063587)) (node (lf 1153027619828400288) (lf 130851414065166) (lf 1153027619828400288) (lf 1153027619828400288)) (lf 7315693613) (lf 3244381)))) (node (node (node (node (lf 1597587) (lf 3457393) (lf 1597587) (lf 1597587)) (node (lf 11745435815) (lf 8264925057125391384604) (lf 11745435815) (lf 11745435815)) (node (lf 7047028807) (lf 1212436) (lf 7047028807) (lf 7047028807)) (lf 131407411994799)) (node (node (lf 83418980840616371656237060) (lf 1134992877333479452) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 96768634421388) (lf 8264925063722461151272) (lf 96768634421388) (lf 96768634421388)) (node (lf 1098999269653364884) (lf 8117360116132747804708) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 140754200363192)) (node (node (lf 1946378261) (lf 1026927929101942830) (lf 1946378261) (lf 1946378261)) (node (lf 134152768102548) (lf 9298276008120105762874) (lf 134152768102548) (lf 134152768102548)) (node (lf 9371954918371161194702) (lf 140752253354076) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 8658067521)) (node (node (lf 53328528793625) (lf 1026943869671735392) (lf 53328528793625) (lf 53328528793625)) (node (lf 8388976669) (lf 8707655913298387664908) (lf 8388976669) (lf 8388976669)) (lf 66527500755045) (lf 3162411))) (node (node (node (lf 13423149208) (lf 3383707) (lf 13423149208) (lf 13423149208)) (node (lf 97318121824421) (lf 8412553052910864777244) (lf 97318121824421) (lf 97318121824421)) (node (lf 1925327) (lf 8117288053041151606810) (lf 1925327) (lf 1925327)) (lf 13577380159482921549872)) (node (node (lf 5838659603) (lf 1026907585788018718) (lf 5838659603) (lf 5838659603)) (node (lf 131404458762415) (lf 9298167911833444024360) (lf 131404458762415) (lf 131404458762415)) (node (lf 6241869851) (lf 8781650068370359042084) (lf 6241869851) (lf 6241869851)) (lf 8658067549)) (node (node (lf 88521223397517) (lf 1135014320561684532) (lf 88521223397517) (lf 88521223397517)) (node (lf 4362543157) (lf 9298194964217533874272) (lf 4362543157) (lf 4362543157)) (lf 123710025212065) (lf 1157564759124410592)) (node (node (lf 123708011454623) (lf 1144039662764933220) (lf 123708011454623) (lf 123708011454623)) (node (lf 12953575583) (lf 8707854071681992327180) (lf 12953575583) (lf 12953575583)) (lf 128108608659657) (lf 3244349))) (node (node (node (lf 113811198828687) (lf 1008889888743620632) (lf 113811198828687) (lf 113811198828687)) (node (lf 8560118009301034123428) (lf 9298113862040845713436) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 15906480269) (lf 122056126218266) (lf 15906480269) (lf 15906480269)) (lf 8121131109)) (node (node (lf 1261038684137005076) (lf 1026927928699289640) (lf 1261038684137005076) (lf 1261038684137005076)) (node (lf 4362477615) (lf 8265006130714777223212) (lf 4362477615) (lf 4362477615)) (node (lf 53332555767885) (lf 8781695110963702595632) (lf 53332555767885) (lf 53332555767885)) (lf 14093889002893577404510)) (node (node (lf 52229017165851) (lf 963877535526600768) (lf 52229017165851) (lf 52229017165851)) (node (lf 16711688377) (lf 81373255860236) (lf 16711688377) (lf 16711688377)) (lf 7315726437) (lf 3293453)) (node (node (lf 124255955353763) (lf 7895918118056491204636) (lf 124255955353763) (lf 124255955353763)) (node (lf 106115691323553) (lf 8560027918612425900046) (lf 106115691323553) (lf 106115691323553)) (lf 909419) (lf 3211591))) (node (node (node (lf 10109185061857406386195) (lf 837755301926486044) (lf 10109185061857406386195) (lf 10109185061857406386195)) (node (lf 892973) (lf 9372080982320913285148) (lf 892973) (lf 892973)) (node (lf 6107603027) (lf 8781442900588476366880) (lf 6107603027) (lf 6107603027)) (lf 16443547861)) (node (node (lf 102815008792731) (lf 1026915282369413164) (lf 102815008792731) (lf 102815008792731)) (node (lf 864788446912544936) (lf 9150611976940543574062) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 8265136760400524181660) (lf 122060555403356) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 1148555359906676926)) (node (node (lf 87421577519247) (lf 1135017070347386952) (lf 87421577519247) (lf 87421577519247)) (node (lf 8389140539) (lf 87970325725196) (lf 8389140539) (lf 8389140539)) (lf 1099008067021611172) (lf 3244315)) (node (node (lf 125906229436579) (lf 9371702679952213475356) (lf 125906229436579) (lf 125906229436579)) (node (lf 6778691657) (lf 8707908115977032499214) (lf 6778691657) (lf 6778691657)) (lf 139104127639725) (lf 3318163)))) (node (node (node (node (lf 2483134469) (lf 3252619) (lf 2483134469) (lf 2483134469)) (node (lf 15503581351) (lf 9297942725255005323292) (lf 15503581351) (lf 15503581351)) (node (lf 876621) (lf 130851816718356) (lf 876621) (lf 876621)) (lf 1144045712696787118)) (node (node (lf 99516339658901) (lf 774706006654812190) (lf 99516339658901) (lf 99516339658901)) (node (lf 129753983254668) (lf 7822257249148155150376) (lf 129753983254668) (lf 129753983254668)) (node (lf 1540282755446358038) (lf 8781541981979301953572) (lf 1540282755446358038) (lf 1540282755446358038)) (lf 17114833147)) (node (node (lf 6241361947) (lf 1135014320159031342) (lf 6241361947) (lf 6241361947)) (node (lf 516135) (lf 9371954901322555981888) (lf 516135) (lf 516135)) (node (lf 9371954918370892693662) (lf 130857722298476) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 70926620958785)) (node (node (lf 4362346525) (lf 1117015865977405536) (lf 4362346525) (lf 4362346525)) (node (lf 1564735) (lf 120955675049996) (lf 1564735) (lf 1564735)) (lf 7047274537) (lf 3309867))) (node (node (node (lf 1155085) (lf 702645114081869848) (lf 1155085) (lf 1155085)) (node (lf 128104984289447) (lf 7379562406379015110684) (lf 128104984289447) (lf 128104984289447)) (node (lf 1925339) (lf 8781370839695903424538) (lf 1925339) (lf 1925339)) (lf 1007733)) (node (node (lf 10671562903) (lf 1135014319085289502) (lf 10671562903) (lf 10671562903)) (node (lf 855780697969049742) (lf 7084333445201925619756) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14832853203) (lf 9445804912619148918820) (lf 14832853203) (lf 14832853203)) (lf 139105067180253)) (node (node (lf 121506572230797) (lf 954870335869190202) (lf 121506572230797) (lf 121506572230797)) (node (lf 4362543145) (lf 9298276031209849946212) (lf 4362543145) (lf 4362543145)) (lf 123709958095008) (lf 1157563659344150720)) (node (node (lf 123708011454617) (lf 1135043454868357240) (lf 123708011454617) (lf 123708011454617)) (node (lf 17114325179) (lf 9445777877827245113356) (lf 17114325179) (lf 17114325179)) (lf 128108608430249) (lf 3350935))) (node (node (node (lf 927837191354310794) (lf 1116999920173121560) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 1342130966160048162) (lf 8412724189696705167388) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 5302181903) (lf 8560280126788628873242) (lf 5302181903) (lf 5302181903)) (lf 8389566549)) (node (node (lf 10805780629) (lf 1144021519011135528) (lf 10805780629) (lf 10805780629)) (node (lf 3288703017) (lf 9298113870836938735660) (lf 3288703017) (lf 3288703017)) (node (lf 68725718556701) (lf 122059079008326) (lf 68725718556701) (lf 68725718556701)) (lf 141304358985967)) (node (node (lf 17044242358287) (lf 1026927930309902400) (lf 17044242358287) (lf 17044242358287)) (node (lf 1531963) (lf 6051225687487578062860) (lf 1531963) (lf 1531963)) (lf 107598678076773038304280612) (lf 3457297)) (node (node (lf 55528894308389) (lf 9297870667660967264284) (lf 55528894308389) (lf 55528894308389)) (node (lf 141300197695665) (lf 8117360104038119899150) (lf 141300197695665) (lf 141300197695665)) (lf 15906726115) (lf 3244363))) (node (node (node (lf 10403111059) (lf 900805696709787676) (lf 10403111059) (lf 10403111059)) (node (lf 59926672416805) (lf 8264916051025648255006) (lf 59926672416805) (lf 59926672416805)) (node (lf 14295916691) (lf 122056528871456) (lf 14295916691) (lf 14295916691)) (lf 2039929)) (node (node (lf 102815008776339) (lf 1116999921515298860) (lf 102815008776339) (lf 102815008776339)) (node (lf 105564995961000) (lf 8265006135112823734324) (lf 105564995961000) (lf 105564995961000)) (node (lf 9298167940976408625308) (lf 140752253354076) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 70927023841377)) (node (node (lf 122606218043535) (lf 1008922877850550356) (lf 122606218043535) (lf 122606218043535)) (node (lf 3959791645) (lf 8781370831999322030092) (lf 3959791645) (lf 3959791645)) (lf 13208337187768711561254) (lf 3211553)) (node (node (lf 125906229502117) (lf 7084324429206577840156) (lf 125906229502117) (lf 125906229502117)) (node (lf 1459221260487196676) (lf 84672327663636) (lf 1459221260487196676) (lf 1459221260487196676)) (lf 139104127393965) (lf 3391845))))) (node (node (node (node (node (lf 286727) (lf 3178861) (lf 286727) (lf 286727)) (node (lf 1026919682631073957) (lf 9150359765465805717532) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 12027736546106405347334) (lf 8707583860102396117012) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 9298226494919463764140)) (node (node (lf 46731190542357) (lf 1008892087766876188) (lf 46731190542357) (lf 46731190542357)) (node (lf 7315234853) (lf 9298167906335885885470) (lf 7315234853) (lf 7315234853)) (node (lf 1744981) (lf 122056528871456) (lf 1744981) (lf 1744981)) (lf 1693423836756508728)) (node (node (lf 8043618172539944263818) (lf 878304193596047406) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 3557072917) (lf 8265096210403906191418) (lf 3557072917) (lf 3557072917)) (node (lf 69825498701855) (lf 129757942218856) (lf 69825498701855) (lf 69825498701855)) (lf 8658083937)) (node (node (lf 8191210140627843104910) (lf 1135023667417153620) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8389140533) (lf 8707601870102859120652) (lf 8389140533) (lf 8389140533)) (lf 131407143297191) (lf 3326245))) (node (node (node (lf 4764852231) (lf 3473785) (lf 4764852231) (lf 4764852231)) (node (lf 57728185999397) (lf 8264952078723155656732) (lf 57728185999397) (lf 57728185999397)) (node (lf 1695949) (lf 8560280123490093989908) (lf 1695949) (lf 1695949)) (lf 7449944113)) (node (node (lf 954848893111279762) (lf 878304192522305566) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 61026184060943) (lf 9297996775047603634216) (lf 61026184060943) (lf 61026184060943)) (node (lf 122060220809414) (lf 129753378816036) (lf 122060220809414) (lf 122060220809414)) (lf 17114816731)) (node (node (lf 51129505521677) (lf 954870335466537012) (lf 51129505521677) (lf 51129505521677)) (node (lf 1515687) (lf 9150611991234194735176) (lf 1515687) (lf 1515687)) (node (lf 70925010329633) (lf 8781713156148537688168) (lf 70925010329633) (lf 70925010329633)) (lf 141304358969569)) (node (node (lf 6510092321) (lf 1035953267949748324) (lf 6510092321) (lf 6510092321)) (node (lf 4228341807) (lf 140746884644876) (lf 4228341807) (lf 4228341807)) (lf 7047258153) (lf 3473717))) (node (node (node (lf 112161729912970) (lf 878297595049787416) (lf 112161729912970) (lf 112161729912970)) (node (lf 12416524453) (lf 9298023790048298139676) (lf 12416524453) (lf 12416524453)) (node (lf 761933) (lf 1261594) (lf 761933) (lf 761933)) (lf 2007251)) (node (node (lf 963857191877664914) (lf 878300894658461736) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 1071961176664227982) (lf 7084360466799689891884) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14967070875) (lf 127555160834096) (lf 14967070875) (lf 14967070875)) (lf 1153060609606975724)) (node (node (lf 720662262378037388) (lf 1116994971498381370) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 8120639513) (lf 78074720927756) (lf 8120639513) (lf 8120639513)) (lf 15504023779) (lf 3326211)) (node (node (lf 1008911880453062808) (lf 7822194189957278826520) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 1581121) (lf 5903651735997144842254) (lf 1581121) (lf 1581121)) (lf 1117020816129425576) (lf 3178821))) (node (node (node (lf 3288604685) (lf 756690508633669660) (lf 3288604685) (lf 3288604685)) (node (lf 401453) (lf 9150611967044938924060) (lf 401453) (lf 401453)) (node (lf 16040714439) (lf 9445804907121590779930) (lf 16040714439) (lf 16040714439)) (lf 16980582645)) (node (node (lf 1269787) (lf 837764098019508268) (lf 1269787) (lf 1269787)) (node (lf 4362477609) (lf 8486529189186280128556) (lf 4362477609) (lf 4362477609)) (node (lf 139103322218715) (lf 122059079008326) (lf 139103322218715) (lf 139103322218715)) (lf 140204578824415)) (node (node (lf 105014166282395) (lf 1135014321366990912) (lf 105014166282395) (lf 105014166282395)) (node (lf 12752216218) (lf 8559982881516640485388) (lf 12752216218) (lf 12752216218)) (lf 130307766132901) (lf 3227927)) (node (node (lf 88255274414894044026257412) (lf 7084306414808068325404) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1153027620231119008) (lf 122055320911886) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 7315742821) (lf 3359063)))) (node (node (node (node (lf 1335435) (lf 3285391) (lf 1335435) (lf 1335435)) (node (lf 6912598055) (lf 7379481341585722294300) (lf 6912598055) (lf 6912598055)) (node (lf 1035941177416278210) (lf 8117360107336654782484) (lf 1035941177416278210) (lf 1035941177416278210)) (lf 7449927727)) (node (node (lf 83418980732527781374738436) (lf 1035935127148740636) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 130304007577765) (lf 9150359772062875484200) (lf 130304007577765) (lf 130304007577765)) (node (lf 134155184283858) (lf 8707854082677108604960) (lf 134155184283858) (lf 134155184283858)) (lf 1153058410180968632)) (node (node (lf 18143888236565) (lf 963877534318641198) (lf 18143888236565) (lf 18143888236565)) (node (lf 134702322458773) (lf 9150611983537613340730) (lf 134702322458773) (lf 134702322458773)) (node (lf 140202833862815) (lf 140753327095916) (lf 140202833862815) (lf 140202833862815)) (lf 70926889590881)) (node (node (lf 2214846493) (lf 1117010368419266646) (lf 2214846493) (lf 2214846493)) (node (lf 3557138461) (lf 96766418878476) (lf 3557138461) (lf 3557138461)) (lf 1071983720075411622) (lf 3424553))) (node (node (node (lf 1638552) (lf 3219847) (lf 1638552) (lf 1638552)) (node (lf 10920940896786378440740) (lf 7379535384781250838556) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 1679499) (lf 6493974574551758274586) (lf 1679499) (lf 1679499)) (lf 8657936433)) (node (node (lf 1237015) (lf 963877533244899358) (lf 1237015) (lf 1237015)) (node (lf 97318524477583) (lf 8412670153098246389800) (lf 97318524477583) (lf 97318524477583)) (node (lf 999917328870719638) (lf 129753378816036) (lf 999917328870719638) (lf 999917328870719638)) (lf 9372081034554964132026)) (node (node (lf 6241361941) (lf 1026927929504596020) (lf 6241361941) (lf 6241361941)) (node (lf 1368215) (lf 9298276022413756923988) (lf 1368215) (lf 1368215)) (lf 1585337444088922144) (lf 141304224751809)) (node (node (lf 123705863954589) (lf 1135032459752079460) (lf 123705863954589) (lf 123705863954589)) (node (lf 8523341855) (lf 140746884644876) (lf 8523341855) (lf 8523341855)) (lf 8121032745) (lf 3473719))) (node (node (node (lf 5301854223) (lf 878307490654584856) (lf 5301854223) (lf 5301854223)) (node (lf 128105521225897) (lf 8265096193911231774748) (lf 128105521225897) (lf 128105521225897)) (node (lf 6241755149) (lf 129752707727386) (lf 6241755149) (lf 6241755149)) (lf 137455329886418)) (node (node (lf 10330428900450345598996) (lf 963877533915988008) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 3288719405) (lf 9150422824656682041388) (lf 3288719405) (lf 3288719405)) (node (lf 1810525) (lf 130853695766576) (lf 1810525) (lf 1810525)) (lf 1153060609204256988)) (node (node (lf 990879889489035404) (lf 1144021520219095098) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 16711622837) (lf 9445372553860781031436) (lf 16711622837) (lf 16711622837)) (lf 8634112179769926238370) (lf 3178765)) (node (node (lf 11208532131) (lf 6862900449926877265948) (lf 11208532131) (lf 11208532131)) (node (lf 8657575985) (lf 87970459942926) (lf 8657575985) (lf 8657575985)) (lf 7449976939) (lf 3293509))) (node (node (node (lf 1543675923) (lf 878297595318222876) (lf 1543675923) (lf 1543675923)) (node (lf 3020201997) (lf 9298194926834138529820) (lf 3020201997) (lf 3020201997)) (node (lf 16040714383) (lf 8781388857392947822624) (lf 16040714383) (lf 16040714383)) (lf 16980549861)) (node (node (lf 10404369013426501156891) (lf 900827139401121836) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 106114751783085) (lf 8264979110216524578862) (lf 106114751783085) (lf 106114751783085)) (node (lf 139103322218653) (lf 1933420) (lf 139103322218653) (lf 139103322218653)) (lf 1153061709118554302)) (node (node (lf 105014166282383) (lf 1035937878545055816) (lf 105014166282383) (lf 105014166282383)) (node (lf 4362559541) (lf 6051252709085342334988) (lf 4362559541) (lf 4362559541)) (lf 1062977070778040484) (lf 3490073)) (node (node (lf 125905424130211) (lf 8486258964412544385052) (lf 125905424130211) (lf 125905424130211)) (node (lf 1630403) (lf 120955809267726) (lf 1630403) (lf 1630403)) (lf 8389500973) (lf 3277149)))) (node (node (node (node (lf 1597603) (lf 3482023) (lf 1597603) (lf 1597603)) (node (lf 15503532199) (lf 8412499009715336232988) (lf 15503532199) (lf 15503532199)) (node (lf 15638012103) (lf 120956211920916) (lf 15638012103) (lf 15638012103)) (lf 140203773452463)) (node (node (lf 86321931657363) (lf 1135014318951071772) (lf 86321931657363) (lf 86321931657363)) (node (lf 129754184655012) (lf 8412499016312405999656) (lf 129754184655012) (lf 129754184655012)) (node (lf 134155184283796) (lf 8707655926492527198244) (lf 134155184283796) (lf 134155184283796)) (lf 2056315)) (node (node (lf 51129237069845) (lf 1035935128356700206) (lf 51129237069845) (lf 51129237069845)) (node (lf 134152566636692) (lf 8265096213702441074752) (lf 134152566636692) (lf 134152566636692)) (node (lf 8265145767599913156766) (lf 140752387571806) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 70926889394241)) (node (node (lf 4362346527) (lf 1026943873429831776) (lf 4362346527) (lf 4362346527)) (node (lf 11658630516849915559964) (lf 8781442889593360089100) (lf 11658630516849915559964) (lf 11658630516849915559964)) (lf 57731273498665) (lf 3195179))) (node (node (node (lf 1155211) (lf 3441023) (lf 1155211) (lf 1155211)) (node (lf 11342766245) (lf 9150422815860589019164) (lf 11342766245) (lf 11342766245)) (node (lf 1695883) (lf 8191075029336124031002) (lf 1695883) (lf 1695883)) (lf 1657385143260479536)) (node (node (lf 5838725143) (lf 1026927928028200990) (lf 5838725143) (lf 5838725143)) (node (lf 131403519221903) (lf 8486529186987256873000) (lf 131403519221903) (lf 131403519221903)) (node (lf 8255168603) (lf 8781695104366632828964) (lf 8255168603) (lf 8255168603)) (lf 8389501021)) (node (node (lf 121506840682651) (lf 1144021519816441908) (lf 121506840682651) (lf 121506840682651)) (node (lf 3825639465) (lf 9298276029010826690656) (lf 3825639465) (lf 3825639465)) (lf 141302345490593) (lf 1157564759124410560)) (node (node (lf 106113677893785) (lf 1117019164512288870) (lf 106113677893785) (lf 106113677893785)) (node (lf 17114341567) (lf 9445723834631716569100) (lf 17114341567) (lf 17114341567)) (lf 128108608659625) (lf 3277117))) (node (node (node (lf 95668115988618) (lf 1008913529116033048) (lf 95668115988618) (lf 95668115988618)) (node (lf 3959808045) (lf 9371900838335818137628) (lf 3959808045) (lf 3959808045)) (node (lf 1695823) (lf 127553684439066) (lf 1695823) (lf 1695823)) (lf 8121131093)) (node (node (lf 88520954929301) (lf 1035935127954047016) (lf 88520954929301) (lf 88520954929301)) (node (lf 4362477615) (lf 9298023798844391161900) (lf 4362477615) (lf 4362477615)) (node (lf 68725987057749) (lf 8781713125362212110384) (lf 68725987057749) (lf 68725987057749)) (lf 14093889002893577404478)) (node (node (lf 52229017165847) (lf 1008911878976176192) (lf 52229017165847) (lf 52229017165847)) (node (lf 12416524441) (lf 8117234002149041668108) (lf 12416524441) (lf 12416524441)) (lf 7047258149) (lf 3326221)) (node (node (lf 1351717) (lf 8264852999531353325596) (lf 1351717) (lf 1351717)) (node (lf 141300197744817) (lf 8707601871202370748430) (lf 141300197744817) (lf 141300197744817)) (lf 876643) (lf 3342663))) (node (node (node (lf 10134659219) (lf 878304192388087836) (lf 10134659219) (lf 10134659219)) (node (lf 7315234829) (lf 6420223629252828135454) (lf 7315234829) (lf 7315234829)) (node (lf 5839151123) (lf 108862389141536) (lf 5839151123) (lf 5839151123)) (lf 16443547829)) (node (node (lf 120407194837147) (lf 1026927928967725100) (lf 120407194837147) (lf 120407194837147)) (node (lf 864788446912544936) (lf 7084387492795500675124) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 9298167940976811344028) (lf 127558113624156) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 2105473)) (node (node (lf 122606218076311) (lf 1144024269602144328) (lf 122606218076311) (lf 122606218076311)) (node (lf 3959857197) (lf 8117288045344570212364) (lf 3959857197) (lf 3959857197)) (lf 1892455) (lf 3277083)) (node (node (lf 99517413531813) (lf 6420241642551826022428) (lf 99517413531813) (lf 99517413531813)) (node (lf 1459221260487196744) (lf 8781695092272004923406) (lf 1459221260487196744) (lf 1459221260487196744)) (lf 139104127590605) (lf 3490145)))) (node (node (node (node (lf 106501) (lf 3375481) (lf 106501) (lf 106501)) (node (lf 1035923583082487970) (lf 9371729701549977747484) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 745551) (lf 140747421515796) (lf 745551) (lf 745551)) (lf 7449976937)) (node (node (lf 117108525703317) (lf 878296495940796446) (lf 117108525703317) (lf 117108525703317)) (node (lf 1062946280693858444) (lf 8264979106917989695528) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1540278906820018198) (lf 1343524) (lf 1540278906820018198) (lf 1540278906820018198)) (lf 16980599019)) (node (node (lf 18143888187405) (lf 1144021519413788718) (lf 18143888187405) (lf 18143888187405)) (node (lf 516119) (lf 9298276011418640646208) (lf 516119) (lf 516119)) (node (lf 9371950412022486253726) (lf 9445732885811436437596) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 8657838145)) (node (node (lf 6509830173) (lf 1135030260728823904) (lf 6509830173) (lf 6509830173)) (node (lf 4362592315) (lf 122055186694156) (lf 4362592315) (lf 4362592315)) (lf 66527500755017) (lf 3326251))) (node (node (node (lf 3020136461) (lf 878287699444989976) (lf 3020136461) (lf 3020136461)) (node (lf 15637749927) (lf 7822284264148849655836) (lf 15637749927) (lf 15637749927)) (node (lf 1794187) (lf 90170288537626) (lf 1794187) (lf 1794187)) (lf 958563)) (node (node (lf 14429659287) (lf 1144001176099864606) (lf 14429659287) (lf 14429659287)) (node (lf 1071961176731410598) (lf 7822203208151649861676) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 16846135515) (lf 108863462883376) (lf 16846135515) (lf 16846135515)) (lf 141304224719085)) (node (node (lf 88521223348365) (lf 1008913531397734458) (lf 88521223348365) (lf 88521223348365)) (node (lf 4362543129) (lf 9298276032309361573990) (lf 4362543129) (lf 4362543129)) (lf 1153045214564941984) (lf 3162371)) (node (node (lf 864779649745649816) (lf 1135043458626453624) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 12819226783) (lf 5682263785514463297550) (lf 12819226783) (lf 12819226783)) (lf 136904835899593) (lf 3375425))) (node (node (node (lf 927837191354310794) (lf 1135014318682636312) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 1342130966965370924) (lf 9150593952646429409308) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 7449862223) (lf 8707854079378573721626) (lf 7449862223) (lf 7449862223)) (lf 8389566517)) (node (node (lf 101715631349909) (lf 783720902490964012) (lf 101715631349909) (lf 101715631349909)) (node (lf 4362477613) (lf 8265105209906579554348) (lf 4362477613) (lf 4362477613)) (node (lf 105180088500219139439820828) (lf 127556637229126) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (lf 141304358985951)) (node (node (lf 34636696870927) (lf 1035935129564659776) (lf 34636696870927) (lf 34636696870927)) (node (lf 516155) (lf 6493947545257412608012) (lf 516155) (lf 516155)) (lf 130307766132963) (lf 3391763)) (node (node (lf 55528894341157) (lf 9371657643955939688476) (lf 55528894341157) (lf 55528894341157)) (node (lf 141300197695649) (lf 8781442890692871716878) (lf 141300197695649) (lf 141300197695649)) (lf 16846266603) (lf 3260747))) (node (node (node (lf 14161240211) (lf 900827138327379996) (lf 14161240211) (lf 14161240211)) (node (lf 3288702989) (lf 9371720695450234617886) (lf 3288702989) (lf 3288702989)) (node (lf 14698602707) (lf 127554087092256) (lf 14698602707) (lf 14698602707)) (lf 1693423836756607080)) (node (node (lf 120407194820755) (lf 1135001673426501676) (lf 120407194820755) (lf 120407194820755)) (node (lf 105564995944616) (lf 9298023803242437673012) (lf 105564995944616) (lf 105564995944616)) (node (lf 1826911) (lf 127558247841886) (lf 1826911) (lf 1826911)) (lf 70927023841345)) (node (node (lf 122608365592719) (lf 1026937276360065108) (lf 122608365592719) (lf 122608365592719)) (node (lf 8389091373) (lf 9445453618654073847820) (lf 8389091373) (lf 8389091373)) (lf 131407277777123) (lf 3277089)) (node (node (lf 810742502202319010) (lf 7379472334386467536924) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 1630279) (lf 8117261028144852451348) (lf 1630279) (lf 1630279)) (lf 1135037413930598604) (lf 3457381))))))
set_option maxRecDepth 524288 in
private def p27208 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x39ee22c8e7a9cf3116c73c8ba49cff2d1c73ec067179939ee5cf806718f939e60338c829cef1b8473b4e1d817a387273bc7390e6a0d541f1817f0576146c21e861c9ceb0cb41f14e738cf6193a738c215057d39be39c873506aa0f8a736c0930ec720743b147738ee639ae41687c69c2b12ec70a4e698bc617843274e6782e23882732cce10d6e336a02ec03900b9398e71983630f361ddc0774e619c3e0cc4345873c9cbf05c471347e599c6117c66e476b8ed61f9272ecb9900c62f82710c5371c41396e375851a9cb31b8430e4e578cce1b3272ac6a306d1394e1f9864e9c7f31dc09081291c7d39461a983e29c9f0d8c71983990f2a20b43d94e4d88ae38b2725c52309c139261a883e49c6710847194e479ae6201a722c0e10661390e63b80671731390601c8e2702ca311408e81151c7f336c6c78c129c7b107c6ff4e3b81ba00ba71ccc77022231123dbc80f0f6d1d5e3de87568eff203c3bf4e37905e1faa71ac421054238ce1b1825e9c6312ec37085330a3538be22b8e269c5b00dc02c4e2b807638a603c86ce9c4f00e402c4e2588a600e4711c14300891dde40787769c431b8428d4e1f87b20f7c1984e1d806200bc1ab80e49c3705ac0b7833090170834696451d8fea202a28cc51d0866146270cc0c309511ea61de87a89c2f0c54189836703e201e400c4e058d321bec30886d6937b02744cdc34d0629259601d8e128e2f25944b0871513791c4670287110e2e266a70ac53509f11f8e3f184249c270eec1b34e11807237c2707c3b707c9383601d8e0b86c631026efcddf10ea0dfc4354ddf87020e544734957857a087430c48b186a621561a8802c909b10fc21b851b03361452419cddf106506961ad8d5c833700ec01c83b5018a06020cac19512ae22c442a4195832a066c4264195834a0652704c03b007222fe1948325030122961cf83a5114a25a445f4e07906a20ca702c71112c1380e25c816101d938060dd83e89bff01c407647c9905e1f226fec0ed1a921d3a6fdc5c50e1537e623c84aa90831d5c3de87d08337066c42048b1832606944584df7877e0af26fac03b1b3d37ce10b858c9be30ecc6f84db786b236da6f8c21505e20af26ecc5c10d1d27064e08707133536be1e0861a8e0b36bc38d871912ad125e38284969aa71c646ec47e78cae12743428ddf0fcd1c761918d530f151c16382871c9bdf04bc5b14969877a25a26f6c69d0dd937ae38d88789bd300ec01b81bb028d37566ea80d09bcf13bc0dd8de09bcb0d246f1c6730629378601d80370295377e41a881e92cb1c3438d89649ba70d146e94d3d9b9e08c23c8c8170f21268e01d80390a1e060a4b4c03b1a791c764b4871d134537763e08823904a208a6edc66f0d91376638089a28f4701343d148a984060a720cac1951151375e0698dd58e9220a2382c7030e0a255a6e2c03b1b89374e1188dd18d0a373e3c88817104d37361a483149b970e3c1bb88749b931e9441047119b92267c38889569b931c3c38e8964830f02f41da81808307060c1968186986f0d8c61b47c38ce61b223a5c74b0f85371e2a3856c8edb20943b64dc587620d9a6e1c083019d37063348dbd064e1a3a6dfc66d069e1a3a3b5c8310ed51da66d287689b7b151c2c647a590621e923d4c6a90de11d363a687a9064536ee3e0878f904a1e3a400c835100136e63b688250f8136de333868e902b205c40a4db58d3a193a6d9c2b1066136c634e86c89b5f258438f899a8edf031c19847498e921dba6d6c6a90c9d238e47181db03b224b2471c8f503ba238a6d4c0371b5236ae1378271172936a601b8da7992e09dc5c047178e2e26f26d2c8350fcd0b0e34e86ee85830b0419582c29b4705040e34a9b9536023a6d0c1cf043d2a6e3e68765901e1d92367c4c102091b2e36786430d952a664f38a9906f22a6a6cfc6a306d936763348d848aeb19c4366456f8436152c2c543ed8ade19142ba43e987da0c941f44d9b86b219ac3494d998e560edc3784d97827e365601b80449b270f741eb83309b2300dc1498455008d202640487cb903a1f2a6c7c453028a01126c6c3550d291e8e15683230f4620943d6440f87de103a385c3590d29125e4e0899b0e162582248c4910c8e125a6c5c6430c96123a6c4c28d008d361e0608d409b0b0d643494d838142124a6c0c35b0d2935fe1ad86929afb00e402d4d7b843a35e62a3858a9aef19a43464d758072016402d8031005e03141df83571a8135ce41687949ae30d241f34d6f8ea635b640787ee9ad711242ad802507f535a6337864e8e8b1d143ce4d678bb6110a6b2c02507f6079c6b1c7cf0f0b1fd43c24d618986193a6a3c3bf06611e5e6a387969abf131c2214d5d8cce1a426adc025044a155c0f24d5984a200c26abc35704a935561a983ea8fa720b43e94d53906a1ea26a8c2430061353e3ca882d0e9d353612580309a8b0f0c34e8d448eb320b43ac4d4b81b60cc26a4c82d0ee5351e417875a8ff31d443c1c81d0f051fde3fc87f6893b11cc24e452d89b2067c2964d458a1e1c8c3784d43812e00626a0c217066134fe1de8d3d8d520daa02fc46f00bd34ee0f780189a730d4c0db80e49a6f185c69ac21d0b1d2aee2c985a7157534ce10b858a9a63164c2a2855c9a5f02fc254423d849e08f41984d2d8a8a15ea695c1eb0031272619a833f1391) (q (ReplayFast.packedGroup 6 0x3a363cf87e29d0f10f430c4e85853a0bfa6c4c1d11b1139ee1f081c49cf304cc7144e77882600c2735c25105f9399e155825c9ccb073c00c4e63896a03ba730c12d00360102418c1331061397e2c38da09cb712241fe4e4f8dc21ce2726c0db1049390e25a8e4180e203c271fc24305fd38c6121802c9c5301e40824e21856e35f270cc8251c31037e25c881681af035c06f83309c330cc415882fc9bfb119c2064d898ac215fc2a74d838a121d9a41ac46900b920c603c80a6905f160c10f482d84c60bfa2c0c581081d209611d824d066120762348e26902f006c6fe47ff88de3a823fec46b1c411fd62378e668fc311ac72d47df84ca36aa3eec6791b051f6e01b8d888f8b04cc71447bd88d638c23c9c7c50f251dc63e287708ebf20943af400b8f7a002a3ddc7bd0f751e7e3de879e8f0f1ef43c3477b8f7a1dea3d5c82f0f551f6640b87fe8ebb205c3ae46419062190203ac83100e91ee641887fc8f4320d43d047af8fea1ee2108c81d042102e640e80b88e8320743a04767905a1d9a39fc82d0e7d10963ef84248f5b1f7421247ab8fb610923c4c7e108491d9e3ec842486471ebc191475f8f5a0c8a3a3c7ab064508463c4821081731d9c05c40758ebe01d2005c74700151d0e3a1800a8e831d04005473f8e7e002a702c03b0072060a6ecc3ad1c0937062408e1886b30d646ec45b38b663702367c03b0d9d041e01d8106820700ec081410980760422085c03b0215015e01c805680bf00e402f441187de10424e4c3411391041601d8104890b0fc42424049806e0122021c037008510361f7840c8a9f0fcc2a74047806e011a02dc46f00b522961d188a49b3b17046ce4dfd822601c46fe80409c7b161c10f4e39861a0292719c46708851f9625f87e49c5f038c126802c9c5300e47144e23884e10cc27a4ce1855e0cc266ec0dd005930c61ea82b505f92d8e01b84531c451086128803488371adc2704045808a106c75384591a0218bc682441b808a099c22b841b16c630c422c8e2f02a2059462284211c820d8c20f82d71d091086022841b16c630c422c8e2f02ca311422b815104ce2e6408c84209863099c717815102ca312c6188e2519ea047466e82d7083f107c7314c319896099c5cf811905d63372124c24906612d8e20d80450f3a115c3588c310a72016c719845919c218b45b18cde9c67016c680862d19fe2d8e713816f02d6398202dc0390572016a20dc0450f3a099c22b8b631862106c22c8c7d19ea34041e681290c5a33fc73d8e4d02a233746be817502f2116415c833104a600b401880e10826203c60c4cdd9d2a312a3f5c66f0d991df61a483530149106e618879d04ce115c20f841b19ba31dc6708cdb0a4a0f34316812909c2337c3f5882f0efa019c5cc8e2d02a206a40648d7d005a0efc15c82531c72363e0ba83309863399422c8cf50d6e34025b1ce2f02a2011413380391c66116463e8e7b1b1e114c60c8c3116c6312a618c121186138ce717815104ce00e47218d8f08a638fc6098c3116c63112618c4571c791f9625e864e8f3b1f9422c845b1a05011622b8e5f008a33bc3178cf2808b115c022879d00b23ad23cec4571c9e099c0228e6b02a205fc0bd817d1cee148461883cd0f3a39e46be82b91d191e7620f8e8706c603bc3bc87f50f3a0b647194e8798921adc6274c319d6e30c273bce6b02f6054422b8e4f04ce0b2473b86b118620f347434e8d879a099c20f841b09c21fc43f587f5105e1ee43be8399035203240168363189e18b4198825318993a1e74a8c469cf331247468e849863107c75c8c3105ae398a735ce4d04ce0114164829b1c5e05fc0bd814b05d60ba475889fc9c9f0114735845b19f6320c6868129079a0a0435b8e791c9a05440bd8e9518a138d61298330808b00e422b8e351c6205ec727810d1d02114c0224e819d0204947434e8196e604646184e4f8a66115c71a86e1059239dc718817d02f605fc0a882670072393c2298d7d008e0ae414b8331048e3a02741c7450ef1393e35882eb1d720b640338e4f16c138d6754845b08ae320c6868e35022201646284e3588b638bc0bd8c5102a20a0401c84571cf2363c71a8e828f630c8c3e287b09d5314cc16484571cd638c41338e7702a205ec3588e399c723aa272bc7391cae1cea75cce9518613ade64086b718f53ad675a811d025230c275acc7b02223122759c01301513ac64f0835107c53abe2e585c90a8e163a756c6890e793aae38c8e8e9d5331dc62283cd1d293a9e670862f19c939ae670862319c5016601c817b00b1316e1f88442901f008c20f841b0912138c1fc87ef8fde203c3e64b6598b62ec408e8b6498b704640988c5a9c53059471447959cd61e52752c325057d3a8e054814c9d431b8c15d861c9d3f395427c4c3587760daa5b1c13d00892d6e5ad8125022204a45b14b5b986a04c408e8b5a986b2ddc08c8c34900b20944024e9d838607041a983e49d370d4c0164e99848e3a5e070802c90371a2c39b46419036190274ac3631d0b107c74244218842107c1b180ef0ef21fd43ce8d7d0542097a749c13900f202aa748c0bd077e0602747c36318a53a361b18c489d1703c400482609d1300dc6c74e8782222d82742c39901de35243d94e3d9c7a38d63bc87f50f3a38d46be4e8388b6314471e8c1c9d0300b41ad83530e75) (ReplayFast.packedGroup 6 0x113420d50118896007c1fc500f87660afa806c0c50951402e2b386009f57090417f431b86723eaa06ac0b70939033606a831b0199402619d8682a00f3744115448b88e6122a802c3b72001400e3d3830a9c6716ac6e94a4387de38ca51eca3d147e0fd4521500186a60f9a7ffc0bf09553ff63dc88209b9337241854ffb87760da27fcc01304053f6e22e8fda9d5b195c3414bf58a1e0f0c3794bd597ea2f542aa8bd697eb155c2ad8bf4969b0e241c7837d15ed2b3613a8b4c93f32b3456389f906de27f2563cacd06e60de45634adb851e3ea256bcad90b462b6a566c9fb158a0e145664ad18d823ab2565cff915ae2b2c1b78ad09ff33fe4566837b158d3fe61ba838715893fde05b87e69feb02ec00c4d6387f6358c0f44ff38f0a3fc63aa80409fdf030c00c4fed8b0a10427f5cba31992018c5f54fe984fe0a1464b4aad804e11740294a27944e28cc1bd8a6095572ab45554fe7887a3f9621585fe9ed319647b44fe39046204a7f0c5b90d253e067c080a6955b16b42d885a515712aae55585a70b5e2c9a555caad0b462aaa27ec027080d13de27b842b09f93f7e05e802e986b1a8c61a4d57805e00c410a8d5689cb35b42724fa382123e8c0824fdd826e1b3a7edc02708093f6626381690a2d390e721809306f6138a7ebc6b709c5045e25a81168fdf1fbc271404f80a2013c20f47f38f761fca7eac74f0081137e1fc87ef09bd3f4e0b18eea9fa303741ea83db1e1a01dc7754fcf88aa365275ecebd02093f3620c80349f97174413045e98bd20ff27e4c02f006202f44124fc789723dba754cea91af93ef619e8fbc9eb711547ad4fc588de35f27e1c6430d21182632a867e8c03180421686089b331a742868d988ff7034c29787710ff53f0626381069f7f006410c83309f7b08c46ddcdbb07a5351e10e8d468d3f1a7c35084429f770eb436b4fb9857605bc02e4fb7854a097a2c0c4170b01050e229814309e9361639d87390cce36127dac6590d093ece1d8836a9f6306ec1f34faf8d321b5a7d6c67313793eae04480ce986b03d461a4fa98bb618127d3c69d0de1392e2598e4a9f4b12ec23584429f3b0f0c37a47a78f221e9a7afcf5f1c5115761158f9d0ab93e8e1dd8e549f4310f43014f9f826e130427a4f9d8f721e327cdc43d09e93e662f683fa9d8714cc7614f97827238a27cac36902153b0e2358ec29f2704cc0b48e289e1f1824301869f1e1d3e461228f8f851e0bfa7c6c6c30a7213e421e85fe9f170f8417f47878f0e203203ac0750e8d3e2672a810a83cb072c0f24f87804a155c6ad8d6307f53e1626381889f07176c30e4f778cee3dda7c0c07706613b5e76b80f09ecf00947b34f6f8ba21f8c3bd879f1edd3dfe6b181e49efb3d447bdc17d1c4d3dbe7b780ec9e7700942ad83fc80073dac0018f3a9ef304e46ca4f7783fa0c4a7bace2d077e35f20bfc46d02fe38b27b9c5d104b93dc60a48d949ed7111c7b583f89aeb11a46ba4f6f8012097209ec453027a36527b6c44709123b8c7b5c7ef1d9d3da619d86809ecf3bbc6b18d5a9ecb11241fc4f638d520ef43774f61878e0bf27afc3bb02113b8e0118ee29ebb11b40bd8e2c9eb70a440234e1d9c3a00ba7accf51104a3a5a7abce97066138d611f8e349e7712d479d85251a923a527aac4b91ea7117c3b34f499e9238c26bac40d1aea103a7a8ce2719c235f27a7c4191aa13c4e78980409e9b0ae415d83309e9705f40bf83309e93389c6be80e101b233861df8ce09e8f12042554ecf8a4a3b3a7a2c13b1e8701e40844f418886042435583689e7f12842424f3d83ea006279dc155097203b279cc5d504b93cde2378e269e6b05e46c74f3380f238a427d8f31821205e472a4f2f877a1aa41b44f2d8e9a1e2c1184f2987de3ca2795c0d90661357e01d8d5e8b03119c2c0404988aa0a4c0244f298bb638ca793c45505220122792c7650ea53c8e3b187749e4309bc0204f058cda3c1274fce9f02113c7e0528679014d3c760b8846d1c4d3c6e2378f1980b63c5e70d8e269e2b14e427c4e2188de3882789c84107f53c462ef8f0f8bba193a786c0a5014e19e41894e0380e2044c7014f0b83fe08042b583148123004c03681ff06020242784c26f1ccf17540e58e669e0f1f9432785df08853bfe01c846f0bb6159c77f4f05869e1a42781c07b09093c0600982009dff362477c4efd82ca017277dc4c90c9d200e40187b90ab93be622885ff18b71b1435e87e518b6193a77bc3b91ca937fe0898dfe9deb176c14786029dc7111c7714ef388de38b2778c4691af93bbe20a8ee49ddb05447534eeb904a00b2774c4511dcf1b0c2ff4ee58aae0fea771c48907f13b4e1478ed29db33b642ff4ee18d3a1bd276fc3bd0d521bd276ec7210d913b6e21384350c053b6635884e29daf1ddc2124ed58bb6180a769c24305f230c41588ed19a9600b2767c4b309bd352e0718d4a9d9b12940634ecb8ace180a764c6710d913aee75d81169d8f0a340214ec5849600b2743c55b039617cc723825c8ffb1ff43708e869d871b8428a411780e2045c07646ad8d5a30d2760c3311d7f030400c4ebd82ce04241b48e550c96190c24984fa8bd317a42714ebb8ee6396a75cc1cb04b9357e2358d5e9d6f17443d54eb1869a0c4a047c0c9011d3aa62138d949d4f0a8402b4ea19d1a097274ac7e909bd))) (q (q (ReplayFast.packedGroup 6 0x10bc2ff836b0076367c4a08b8f1c190dae0c38441085e0dac1c48607001e080447a803b1b3e250442c895b114a0ddc49648598076367c4a0837111e90e260c38441085e17fc0c3828f1bea25041c4895b0dfe26ac452892d06f2222c6f388590d860f846f048a586921c7242cc03b1d56265238ec67306251bfe39783551ab90e266fa894106de2274496436b830e11042178603030e1104217803b05e6256c2ff90531b3e24b41b78940830f0dac0c3838912b61c740cb81a1116a21645eb86fe8e3b0dac63c46ff9226110421b8197034e22d44ca89a3136618743088cf0871300e46f88913006e37144a0838905e60a6a1c4c25711e908a604e80e4832302740a3418786d6061c0c8895b0e3a22d445288a9030e06444ad8389135e065c469833d05ca00dc14e81d706ea25044b489a71366244c37f820b07a61f043c78228871337d44a0802d1f5a0e22454c36b11c51c7601b836b030e003c0c8895b0e3a22a2471c037030e003c454471d9c1225944a0802d017a039404e838986e6222a0c8c8d3007600dc00780390712075c1018dc50536250416482ef1226082c1d38191116a0ed40c080af017a21641a1871d202d06466e28941009a238c0c88199031e36a442c48e3807600e43b0c363178d061e469803b001e00e4100802d159a1d840c388b48ec323d401d80370072238c3b08b6f168a054c5ae48e391ea238c1378e910332063c6d4c995111602746f44acd91ea36e400782011b5200b44ad82f5159a2f5c45a819704de3a4601b827116f52f5e01d80391d212b3647a800f04022b343b0c0390ec2018413b8bd68ec309dc636436b806e0dac14d800f0ec2090c44e82028ec30e241b5c8f506d6256c3b088f5070624b2804c65920112b3601b8b8304e22e8a458c24304010dae01b803911622b3447a836b04ea3faa1b5c8f506d6265401d83e11b8a25041bf8e8f135e1c646ae89aa959b2b3445a81b120c12b3601d803920aa0bbc1798913005a371402681b712822f24074888a86d70dac56681bd20c34184016504589de1b2a566cacd208a0daa830c0370536090c14e504592b6414c496836f128237d41c389ae959b0dac82a82fd005a256c0dc888b134e0dcc4a049a7807641121c4c03705390dae00788f51b720dac100802d1b5206f417f436b91ea00dc01c8389116a0dac0dd8df1159a222a1b5c8f51b72269c1b582fa934f00dc01c8feb04ee41821b5c95b11ea36e40c68039042a41944d99067134e418c163860b06d60cd41a0833f125a26ac42c85bb0cda35fa833c441086e00e42bb8619058e418e1dc9062a0cb23d44ad896920c70dc44a0438991ea06d40d7838912b50dae01d83a50e120f4c3df8e070dae1a5c34d836b1281418601b8b8c87130e24445505f8d321b62566c913007e01345664b8f85b20bac1748b8ea0bb0ee430e5055806e0a6a708c00f1e0a1c2c1014db9859e0b7c16e8b8f9226256c70888d2913b227482a40f19ae6352412f825b084600240784b859b7203323b0c037113a1d84133826d171e38c45c2505b8ff2079a5fec11902562ff282cc8670b5e22420cdc03b0072060c21f843703361cc43928514a0af0cbc1634d538d361b6262ac15b18a927066a989c0a02b1a6c28386d88d2719b4349475f8ebe4052702c3b507cd06560c68e05032936ee19e8dbb0455411e1a783148d270d3c3494deb869e19b418948e7888210bc147860491bf37ac448489d84e6411c3b09057113a414c016489d913a0d8c473489d807625941b3889d0772013446f5057a08e1d8401d803906c600b41a5905311ce37141b3836d11d60ee432188df06260b547188bdaa0a711042178037069607dc14e83130cee19cc2ff504d8cf2028c6e650478076311a3b0c76120a6411a4bdc985133e13744bd504781ba31e2743c2710baa0aac743504587720d9a643c03b006e41125f8cc87179e05545f84c8782c2054c6435045828e06e4826476180722f8c8298c79208a0324180803b20aa018c60a8c471982006c0388113011a1d843b28d490ea61f347018ceb20ae113c6748535208e221a82bc00f0082098c1378c9f04860804018855108260fea82ac0371735414e01b905300c22e6a829c03917c5411601b80390a42411463c90519736413e0308be2a08b411401d8037013a4136823814ca0972f8c824c0631981411e04e843f085e0d3418a8fad0cf213ca822c43f085e0d3406e904509ea19e418a504599d20d342488de3130b411426c84db1309411644084d711291eb63e587aca0870fbc1f88ffe9c1f0d543948e0e9fbf059409a8d95084e389a70ec3bf005e00c47ef8e1d01c20854198504180623f7c71a503f8cd635fa81ec4b506c640947418fb6a0770cbc15f503986ae0cc281bcdfb1b0200b281ac64f1cd20fcc7d25029879e40a27dbc5d51f6d0c461a68310a067075400c503181d6064c1cb4e7980f239e426486cf205f3c7c24780a6a05b1d14784502b849a08ec70d8056a0531ad41cc47798ef2409e3a28260a04b0d8c08e80f0a04701f40b18104a0430d2c188501f846e073c0ff501d80ee0364054501b8ad6158c3274fa188563e8280cc33b0615405e1a182288f630ea43d8457d8a8a15f280ac8370db1404e2b3845505263b52212c5d104ea0d8c21287890eee1d1407880091f95106e09485250966) (ReplayFast.packedGroup 6 0xf8c1e682e91531000e0be80030c2a097463c461588de3dd402d8ef300723a2430a90bb08522dbc74bc3311c6a3a5a5b7c3290182434c8194615a1960364762425d800605f47e282a11de611bc12e90bd083f33ac60a8b6f19d109761258ec5017a03941a6835b06a642fc09e853d04ba1f3c20f8c1484bb09ac2e884490a3a1d1412e81c9040615442f9862f0d621adc39e8cfc883f3b8c6744003800618b463f40039f8a0a840be8ef308de107c001861502720a5c0214615a17e43047d840039d1211bc7ba805b1de6112401c8e9921960b6c06090af203a4194243810d0c5a33fc67b80031899107e86b8151089209ac3168cff16de33dc229813d1b2a3134086841f1f8d05f663c846f1eea016c7798615211a3bcc0be846f1eea016c19890c71d2d42360be90a9066203840168221089209ac3168ca50396433a30ac6150b02423286bc62d183542363168cec8c2b42347ae8ef302a2185485e8c15188e045c67446159de605f47ae81511f8a0a8423784490072092c76280e5182a311c1ad834d004609ac087811719d2114c25d86150aa20d8c1fd80f10f8d4236237908c9c73038471c50d5839e080a869c64d0c8a123c189901ca14342fc09c90a11b2940ee196903a8c2b080c00b84430c2a171a868c02f1d8a1062867c55b12c943361da83e292af12e44ab50cb88de3bcc02d8e99217d3a961938ea4a19307247b9407d80fa0062863c46d02fe3dec71a50c59b9e1a02861c0e1013a02646ca84291f7d43066be90bf042a0ca412a502183ee408285fcf75030a38b285ec45321770a5c0234ee5804a3b92846c419211942be0f681f700323e6621480468197036403b80a68173091c11b833080df01bc01480cb093202e254ac2a12169000600380011f32097216dd0a91d3242ba166c2db059a2a5285cc0bd066142de06c8077018d42d62e882711d7142ce6b580250ab609f43e750b1896a047421250af9f620612856c3b9057d42a60be90a89d333a6479a509b848e426a855c01303fd42a674c8330a14f0aec41a50a583923f2a13ec27d0ba21d143c281e505a63ae23c3c7870be5428e0048092a14301e401c8429085600647cb81cf1e69427e2098b9b211a11bc6778cf10c4633024b4c9690fd2106a74ac9690966149409184891d29092611c8248a13b01f408545838b06368284dc30d03fd0556133811106c63edc7418154a13314742f9509782221092767c12309123b3a84ac4c1020d2b3640e8acd1de103ce0c280f30031424e68390918c463422847cba1082a2e62846ce2d1c3a35f27a2c4c11e89422e092812b180142261038de505fd421e120830d040d4216635855718fd420e092813118f540960a79025029542066b78040a0ff10ac21e8604a0fb20740b58f50a0f705940835079826204ac601447988f2123a3b9c2b302de015a1edcfed0069045e7718773022d093e1ed824f05fd41de77188411bf141d62ab907383962592602cc8d025a30127accfed1de20acc2348fb11eb13fb612682511de20acc157881d08d20fbc7108ff1082215bc7f65071883200c279cc1cb1e713c1e2288f069cdb109c7364f3180f23cc4714506f84de327a836c26f194941ae1378c08a0d312e43b34f53896617547a95067896a12cc6254f7d88da3df20aac4b902aa03ba832c0c1017a02923d0ce2702ea3d42156c78b0f420ab2696c4c11a59418e098804080b311b402c506182ca389a7f9c2470059356e225801f04f63fcc6ad4efb89963bea82ac46d02e2017281ec01703fd40be29d81c2a04b01e408550198762395280bc6770625405632186490ae13fc606283309fdb00e475f88249fc31d147f84fb98cde15c27dac25100593ec606c802c9f2702f47a84f8d817a03926f3c0c31bcd259601289649cf304cc73c4ebb80463aea743c4491d0d2d36133903c958f2d345634f7f88a23e323fec46b0ff938ae1478e2a9edb12d4812497b821a25ea708cd771c210dae386836a9e770d247d84eef804a3bba765c28f1d95396e0118e5a92b70ed44ad48d38b26234a27ec45d09f9354e1d58d529e4b196480c4f1b88ce3fb276bc66b1fc13aae2248f3a9d230cec7da4e6188de3ee26fcc44f1cc1202e2cb880a834b1cb40d24d89817e37e22f0c5e11b110d6633483589cdb10d43024e658baa0982715c45104a2159c1038ef50402073c0e886010d8638ac729c4170b1e3c142e34e2b9c5600ca27cc4c1026e13e2715c1a50b9538261d982c49beb09bc7504de9890e20c26f3c0bf094640ba418c0dd106136be6d786189bc3059c1ea81c29b7315943274da98a8e16dc6994d2d80f2042471483bb01ba408c7754c879cda1d425ebc4131ab12f1e09d8e2a971f3c940464b6f82463db25aec02f1c9a00c25a2c0dd1c612b361df82be93670d6c34849af82de38d24d5c0dd005a091c78d49a78f061e624d1c0990031139e273844289c312cc270499587e2394a4b4c4b308b21d9a356c4c71f25040608086ac92cb3dfc1fd495b836240024abc3630baa3b5a4a0c079020524b61f78e64922700ec01b8b5a81ab141406a48f58cf202844cd48e3813a321a469c20f0c1e34b2426c43f086e21340d8851a916b19542d588a9868a1a02343c3450b5e1a1a445c3ab2029216622084370072255c16043898f0a1d0a1b5c6530b5e1a020c3c1870882)) (q (ReplayFast.packedGroup 6 0x97c4068c9f1c760a0c65180db01c62b446c288250dc6134a568c3e105fa36cc2694283982a007c22585370a7233ac6748ad108c237e409684890505328e01a824d04760f8473d8d851946134e30f8cf085070a0c2694ca387862d762338ff108192036676841519b1097e2098d5080a3147412f880d04ee007c2258c4f07f62d7429b853919d21f3c3a285d109a6014423090b519452d7600f844b189e0fec3e88757008204341f0903f038e070c06e8b5d19d241dc60a4b5d803e112c62783fb0fa21d5c020810d0bca00f45ae86c11afe1cec1e188251d092f0e0958c1a901b09dc00f844b0bca097c28e8bd507f61f443ab83e10082203429c813117c9203608681c701ba04ac5e0425f8a3a0f8400f844b048638fc17e82630542097c1f08e3f04860bf41508263003e112c2e885e9189a2f0c67b85391b4604dc6f08c1b038e15444068b5c9787112c00f8e3f04c6090c17e82a10bd2313483b8bc31bd2306a6f0c2431b4604dc0e38de101c6352c7e390d484bf15541fd87cf0fa21d143ab80410ba2097c1c08808901b1ac42f990b3101940fe81f81c69cbf0ac472f4f339e660fea5aecb5d09ed36ce6188db2a07f02f40e14b5da07e1cf2568ceab106333a43acc489182914763ac83e104a2179401e8e8489a71f3c3e387d10a3a1d9c3ab85f309a601023acc75908260914018482d9df6042a3acc24507c220b44188b5d07c239ac1508245082e14e46d18ad1003e112c3ac8041025630523acc01f08961d543a787510e8a1d643e58f7307f6072466c855104062ab44cd81511cf53f5672a8f2f0e713d962bb84fc906309141f0882d07c2007c2258e6b054220c46744417882e00c2418d0771786121c60a85e91062311a5e1c01f08963d925aec24507c220b45e18fd50a720f845688245003e112c7358da305422d7419283bf062a070c08680410eaa1d443a287cb07f61544864820296bb0f8429c8da31cd62b4412282c7064e073c5ae8315040615442df873d0d6217444044fd5978614e412283e1003e112c7358c3105420ac42f48d4b179604dc0e34da381ba368a5e1c24507c220b45e14f659eca3cce3e8875720c52f0e12283e1003e112c17e82a117de41dc09880410ea21f2c7b28487178617a44188bca9d33156c6b587cf0f0a1d1454aca9505fa08840f240d781ae3e02407c55b0be517a61b1811901e23f52141c4230ea635b43a887cb089217a209dc13b09823cca001c003198105be3e88757024a0102001ccef21523c74001844b050633ac4078c1502de11bc713815102ca037c623480f9d3238ec209880e9eab044c7aa8fd4a18f306c62680df19fd42ce3ab812b0081386e7a18f1d1c3542a6001909580ce31e2734c43d090a39a2270c52509c134661b180f0995f34642ab8caea0f741846204fd7826e42527dbc48909663f5a75dc137098241ea2e9c5d31a11338e1f981d10031313e2ad85551949174e20a8ce2896f174c25b87668ed719bc2b9448b90661b5a067c0cf0ed6122a566c34906611eb62ab8964822f1f2c7724045839e07442c740039982000c0b78cee8007000c02d846f008a104c01780e31e2d03ce25a8eba808b000c02280f317363f7c6278c410c463142079c045000603cc7ef8c4f1882045c8598c3e822f3f7c3d68e25189212cc78e8c4a81e701140018b6101db11bc8304045998203cc0018b9b01da207467784491c4a045c25a811d0089045e3118cfa81e72e6c77980ed99de000c0b880ed022e03cc7db416f8c4633c208bccc102a2000c5cd8e2519de03b40b78acd022e016c0b58297008604fc85490d6959b42cc650480fa166327a076c0032186000c5cd816b02e2054467784491c4a03b425a811d101e2b341938e1aa187016c2378f431e2d40d603d848e935714d425d87e0901f01146658cbf08b61092022c04508491eb67128c490892174435b87ad13562fea3d6cee3025e203c3d64fb7889233146498ccb08be40d2076c449198633d467d84b90b9e117c3c487e30e8a1dec0768c17027e010c13183631f6d03b6038811501d943060048ea0a17f185c2e350358972173c81a50bd861a02b2857c55704da2592854cd4b1c6a00b2850c4191c75427e0fb80aca1230a942ea81cb1d4142362ab826520e540ee6f28202a06b1eb46b542c38e4a0b0a819c1651fb93f1e47a83150ce613da70dc03907de11a4778881d02de386c7df821d1b8210427cbcf4321a200b423482371e2d3d0e0718ff29d4b0ecc1f24e9999ba037411b824721a2386c40e480988920fec40485f28f770e6c3dd87d096df173c22d87668f57173c22d87aa95333d4c3e34803876e1bca3cec7f307351b9e35d86c1206913967718489024613943e644578b0e104220fcf3f0c9d09763e787451d7105f637386ae82f304e47a140558a8a200c2bd40039982427c6778b9b00060154079c623216632a202ac25d000611240798c7920763b141258ea501ca00c420b81790f3a4284213843300aa36547cb810d153105e681d8ec504963a9407280391eba05fc15f90c304320f8c0be83cd1a860ba446540f398f235f412e8ec500ae11b401c8ea9086203cc22b810d0006112420f81791533188c6288d030972109220fc0bd06620614070813d083d0976001825c81e70cbc19581cf01e518561f7841884bb18b4848417d86ce) (ReplayFast.packedGroup 6 0x47c7f04d4f997a1644778880c997b0f6c2098d510896007c7108bd7101a3bc47ac82a1178f306c63f8ca51a1241b408f80411a9e3ce25e1c52919e9292e84580410eaa1d146788f39193d292602b82fd017a1f5e1a980e487b7104c6ac83da8d9f042c0a6451d949216645254499808217a41b187550e9e01343a28d4901d703ac07780090846098223ec04d1cc5108608c812518750f267c28108812b090c1038e310602025211ac241046a0cc2005cced001615645f142839ae63ae2127c0611801002e20182830016038c60a906f20ee33a2071c28f16dd002e2018be304a2112c00f8e2b08a2002c139812b0082327c3aa87510e8a1f2c1fd855103963c2467885db0b0217fc66c86b1004e10845e387408017100c2288e2b17c60944141844b003e32f4604824f0396038c02087550ea21d143e58f0907f630742a885db0bfe1ac428e81370015038e228801f021a04645fd84c1001615942fc84fb092611f432581091ff61b3a005c4c108a23dfc24c806d082e00b460980e3004e2f0c00585c70fae3d92127ce2b181232f4128844b003e093c17c83c90aa2157c2b283fb0fca1f3c3e887450eae0104086811917f6408c6338e6718390f26228824f0c020be417f86c307aa0f2265ece2b20d52f1e260813700da12625b7c2450ace42248054553864e154a141c28319d92b460308c7e8eff3ac4053428397c60a0c2acc06118f1154e19282c68a13199c364450180f204cc08444218896007c2108c4689a7112c00f813121021ad4725447588a23d145e383bb08e912de0bb833089330414084816708eb0da472a85df0bfd106e21e84fa880b03747188fd08807000467743cb87620bf21e4ced50c020b1c6ae821d0b8d073635c864e80030004028844b003e09dc0e68e21197a049402087510f960fec2aa8cec839b09dc000844b003e073409280410ea21f2c1fd855500c22fa20e6c27700020144225801f007a31fc2aa83fb0f9e1f443a28757008204348458e81210601e45e38f4500760d741dd81cd049a209406c82431e190736018841907de429400c41a986b6039209dc2f905fe0ecc6c99000800304ec568825100a2112c00f8dff1c4238c420b80c921160a2c02087550e9e1d443a987450f961dfc1fd83f90ab2154c6788cd909a62dbc22d847518f2311c02c8ceb096e190400085090932073428081a8839b0f1c1e583c905fa1d1c15081cc8003116c00f844b051601043a787d3080a0004201413b95a2112c00f82771a4a37fc01c8e3101c2049402087550ea61d146b6813b09a63d247be8431083601e400c81c9039e3dcc79a8ea68837312420d8c4a82772b4400f844b04ee34946ff812500821d443e583f9090e3d24213813b09a6311a000c5d10ea21f2c3aa87450c1e0002269c01f089601043a78d490eaa1d142f48eed09a539ae78286910cd2080a6ffd04f1a4937a61988c6705fa368e1db861c95a309dc225801f1a4a049402087510f962b42692c05118f1319e1588c66997b31fc30f8c8299733d648384c67856a0cc2618cf931c4d30b6084807f0c9d2f0e6ae86910cd613ea269c3631f960024075425d8e5a3c12028c05109a609741edc41307b5134e5eb825d80a2097465c8ef11e9e30c40288cb900ae05940a8825d1c423c74269801f089632dc5e183fb1a4a319c3e3902b0972352466e8dff185932e612e80511bd20144150825d1c42134c65c8c3187c209dc12e80511c42007c6188da29973007c2258cb707f61f3c3a28cbd04ee187c65c425d80a2097402b8e991d8a06c47354e9984a209742f2803d04bd0976028825d1d8a3a1615787731a9509762698277054209442f2803d04ba0f84742425d8ba232ac12e8d6a997b42d465e41cd839a3dca70dc1310232312265cce1b197139ee26684429863007c2258bc307c2313c1fd87cf0c3e30c270dcd6b0f2b1e5479c43db901a11a41ed80e320f937a66a88f970832036c70d4de1868a401a6d9c55b1011134e0288e2109a5368e74c8ca8996f156c2aa8cb89083112c6fc88411cb518ae2ad8555196d0a26230876680a301441448cf30c5633b2144cbd705112f0e30f86211a150a26028801f08962f0c13b82890aaa0fec3e887571b460102144c28919d9328e2528410812b032404a4bc3968a0a24028801f0896328c13b8c4f07f61f443ab80411786368e095862b183d2f0e00f844b04ee313c1fd87d10eae2f0c0204d2d8262309a651c0510512007c2258277189e0fec3e887570082043465181190262314c6968cfc99470a2400f844b04ee313c1fd87d10eae0104651810d1fa1328e3158289003e112c13b8c4f07f61f3c618c7450f0a2a546564c298c4218ac684428984ee0a223ddc12b026230a2144c28900a233ca144c289050609443dd4ad19ad6327a3ddc5e5007a1acc74283c7193e30546b5812b060e1eea28ec42117f50a26028828919e6134e3108cf08513091400f844b09a633cc3598289021a04ac08c8c151a5a311a144c2450512311c09b84c1204600b41228c3101c6352c6d9858289a7007c2258cf30d6633a483b813100821d4c6b68e4b19d6305414486ad188d108608c828887330374210428980821d543d785e906c60a847b083988507094466e425f853a0be2028c05104be0a242098d51193d097e028851d17c633b42aa83e10826)))) (q (q (ReplayFast.packedGroup 6 0x26aa76dc28f20150dae1a2836a9cb7111c72d4ed580763d02050c0791ebe0282767c2a308c205847b74eb9856a0f5417a4c058496105a524c55f149116160e8858518093ac609f8ec69d4f0894223908c9d3310d42ff428b85163fa2745c127057d32be6278cae9d0b0ecc1df81c496831c6c5a04b1f8e021c2437d8b1e96831c545a04ae78e1a2b9a68dc3bf1fe13036666848918192b9e2d68d1a95b30bc41a88ea487fb007c1fe80408b3f2b9c56c859f15d1399622a8c9c9cb3111c7674e4f8d863c52726d0251f8138ae80a85fe9bff103c6d480309beb14dc7274d8f86c603c43d983969ad7086c2a5858c9a9f09948484d1d806a002a5dfc0851e492ce62d78f68958f02fc2058f470b1a086c00c477786aa19a4399869088f706f480083e907660be2185c33901120c2a050c49100f238e401d8d8b08f6028406c83310172073c10180190cea265223dc49100f2362c78f848f08f61dda516c12b177d27e64fc8ac7145a28841b88a22945b0e0c1bb8a2c963b2c7468e8b190e122ce268ec7070e3e2c8258ec71b0e321c0458e4d05817a389a613ccf30a4633a2602c5dd0a9d049e6be83bf1c4d047e08f8c0516f1047e0938bb3023e309a093c123024e2d62680c4510d863ea2061c48101860202549c66b0d211e7e17582d915251dee3bd879f1d1511f66a4847d01e133e62358e5899c30a3c1228567040d32f6112908c997711546cb4cb98bb611447d24cb581ba124a659c2550059329601a8002993b04d46ca4c6f897613ea631c5f90ae52ffe3c181e0978f072c53cc02114f12eb62288f28967f0adc23785db0c352a66523837b14592a56215810a94931594783452599fa149468247b7886613ea3cdc44b14911dde1b481088ea30d347e343fd87fa1d421fcc26d15290236183807106c60fe43cc879b0ec61ddc3db903101192a561b183f890130d14115477986c6318a3b9c01d1e4118ae2ea81cb1be916c62d285b103c9187e47281dd11ed02360108121060e0232256c0bf09590fe60e58e64856712e408a8363049b072c2ea826d0ef2390208bc12b060e416c02040978fb62eb201ac117012e38c407080d9006a1f6c2138f50812f045c7ac83f91c4200d47448773167e187c04b82b318de32ec64e8cb30ba211245ff824d1efa25a465a42b3804a025c08b80350ee62cfc30f83f91c422ffc11082b30c5635ac3e7878504e20792159ce891a42349c0e58447215d025e08b80350ee62cfc30f8e21196200d459f88091ad61f3c3a287850ab6009408b8251005a03847d887731efa3d4421384311b2a011c09c809704c60acc02b8185076a2a52404c117006a1dcc59f861f178d1dce66e813f1d520bb4021461f806a20243b98a990c3e32925ffccb9022d2a666b587c70892045c7448cb9049a3df454c8f530c3e33fa54cc61f19ed20261fc8ca70ee6045c65c824d07f200d47448cf91a0e3df42238ee5153234023b9c035022e094401680e11f623df47a884270862365404b813905661dcc02b42b380720acc7df4773822e09447d887730309045e08b8035193e1f6c2138e2d051a3b1c71880bd048634e417f41179c42202408b841300623fb412885d2822f20247108bff0892156c60e81cb04e2045a5ffc809178f0fe47108d1c9013202459fc413006209447f6880c90132cfc224880896df11b47bd4b3f87f233ba404cd6b0f9e1d142e7855b004a072c1388fcb1aca0dec4044ad387e610a421d86051f72180a1fec7cb07f929e618381e69493111c5ce4035806a2e6a4b2c11116f11dce1598057076a0bf21fcc03507b73d6c5cd4117860e359201ac11707b600d420c8fed0ee63bc41578ed087b7045c7da82511d0a015c0d882fc82df04640988bfe822f05bc13989650486045c1fc8e31006a0a3c5b782af07b525965248117054200d471084191eb22592524c251022e0acc1578a4914973ec47ab4a499c42045c15089658896007c52543fba02e1c7430043f99c620acc1578fb11c890f6e20c881d017a04ea0e9d0430a29045e139811702df0f6c2014117822e35f421a84271de200d47658418822f3bc401a8a49022e00f41fc825f005a03846be846d1de23ec42568039086210d4219842700ae0f6c225801f05fa0ed41f3818500f200640b781d287f30f6c0008c89022e00b40708d7d08da3bc465c8fb1095a00e421884350866109c02b803507b60004225801f1c420b2417e83b507ce061403c801903a61f443ab89650081074e1fd83f90aa2121c2ff84850d7e1ae479a81d30c9d25960e480790dee16440868f310212363c2ff835d1dbe082410d85510b7e0fec3e7874512ca3994637496592ca359419b823107261e4c41588191ed218d459f860d1681045e7788035022e29261288418822f2924016403584e6356401a803120560bc4176824d0ee635441ed80010896007c72681171c4e06fc08680410ea21f2c1fd85511db632ba08bc16b19c100d613980351ab235441ed844b022e088417682f1197a2b4c0cb8e1d14f1045e710844b07b635446ac80350542007c65c8bc70896007c84580410ea2045c64f47958f2a3b9201ac2731ab235441ed80350442327c225907519d900d66ac8cb9149200d265ecc6b210a41ca1edc3db08263544225801f1c4232f42c88d4f0542203464f906f18f233c47ac8f39182a) (q (ReplayFast.packedGroup 6 0x27bc546837d154523ee32488fb14b2074c33b89bd140929661d9821d1599281647d82ef0c92164407e834d140a2964575859d151d296652c859d14da0df45884a5993e20df45524a0598ce35ea47dc13b031e03f41a6897b14b2281433b8315013223ec4a389491e7923ee1a680fd031e04ec4bd8a59140a19dc18a8099150223ec47e8f3c95430f240c04a97876a0f544a08b5a950325ec12b837d1435296609d818f03e207f40c389ad14ce268c09d80fd161e37941c08b3c845306dc1144a05961e2bd412b8ae88c93090c0c7413b831e090c09d43fb8b2616942d18b2882770fec0c7813b03e21aac4d186488d5715442d186aa8c9319244e0c34d01c904ee0c785510402073c324813a92f7027469c48e396d204445bd416f82de238c5a8811d16ad238e08a8dee82df04ac0b748b19a96073c4584649836e06c41ea83fb0aa2063c07e834d03a62b340e78649086210cc36d8019020e1eee18a8647010119260c7855103a60f54566821d05f20a3c0d881cf1556104c47a81b71d8e0f840de83fb0b220d3406e882f062a37943a886470c8619143778589125a102c0408fd90c9227543dd8d231a3e3d2461547bb8c4a340a324c4030b3e15545da459f825e2d521fdc551031e23d41a6800f006e10bc21f88e30426080414782ef03a60fec18a8de50c8613ec48981bd07aa0f844bd8acd105e1bbc4e087bb176d0fee4718441087e10bc21b818f0b2223d41a6830f01ba244c27a84fb0e624004363832b0c9237a42c5418f913a063a109c8910b56219a0c7c34d06261914188809d114a37ac80b859101fa084c56683b507660f542cf8263031e296450283fb161a0df453243fb87f616845508257152d0fee587825715e9063e1a683130c8a0c4404e8deb202e164452c83fb0056063c28ec51d0b3616b459d451d964e1664592418f98da164c2d2851d031e2a022cfc34d062619146f590170622164455c82f300562b5c52c859f0b2616a45754ab986220d3418986451bd6405c2c881d314b316341f786d58a96268a109c311069a405c6f580990626191436a82130db6074a2cbca6d0b2e27c251dca33146e1c0c51d4a05940a0dfc1ca89e50b5628da502ca0506fa27cc2d58a70940b2c4c2cb8aa687930f2408147a194d228d41bf8a048db7086c4d146d5865620940e9801707de164410e882f0b111aae46c85a71359097e6ca825e81fb0d341d880fd1eca0c4a0e9cab715762ae459d410187de268a07ec1d31b8a0d341d88369066238a41f18ed514b20d9c07e8643062a24b410482350d5619247978e5502023c4447a89a3043e10c421484fb0c3a3d841a683e3085210c411a82c911ea18742c48ecb0daa1b6c7b78f590f42194c7be8dd311991e861ca88fc8db710c411a82c9069a07f43d0818909fe3dbc7ac86db1306270c4d6891b09ba18442f58d208db7194c7be88cd13121b6c4864f7d89ba33a236dc3450db51b561f18235055f16e401841d3869a0ec41b483310412190c18a8e2907c608d435586970c923cbc72a8ed514b2040416490011e22371447a821d05de0abc76382011346062421884290c0a13ec2b6859103a613fc37b87331ede1b547acc98711b63d644df46d58daa260c47e84dd007e2ea236ac6530cfe374c40f88dd11ae381c30686d49edf21a44418897112619746e94ed59eca26f2714c1b1036e29667b783b114b238a41b34a59886610e42158ed493ab27547be8a590a16298a7bec5070a0a296a4eac9d713aa140c4ef4f7b855e015a7b9c6a31f653dbe1a683b1062a3d963218368905f087c417858720e13d862c885889ebf102c2554f498d6e04bc2448a549e670d3418a867711613c460e783309c8f3cf480b4d8f81ba39e26b3cdaf1f4d34a63468d770cce17fa62ac46f00b600bc01881271a0a40e25ffc1f71a51084e10980188a93152400c4bf18caa168c34046db8c221c041d6868110661b6a3dac1cb06c6363c1cb82d117fe1ed2352c6a50dd92f2e00f8f32858b0854162455f807211bc6b341e9885a3e6a0f1cbf1186631545e541cd839a3c4435f85650c01073630186050aca157c0e6400583d200140f14797955a1e5c12d45f396020dbc58d42618ba2072c2f98e4704c136ce0128db29cf7190c7a4454d802e075432686490a9a39ea7acc6571ba52ae62ce8ab89eaf168c6d5cdab0d012ade2d785990b462ada636c5550aae31b27a9c5931e8d3d2632485728b7716ec6f94f478c1a3b827a0cee11e63182c69a4f219b82006278ac6110b5e36ac59c4f078d363bb63088ee18dae18e431fc815107115ee307863910262014411857b0c7e1a02632c36318c90f2e1b383b90795152e10d854b03a93b561b3836900f2132c76a4e6382c20a8c731417382da05cc05c4db99b7217fa54dc3b507c9044e038802302262a6c8084e8388a6365202fc2bb00bd398e7318e8304b5393e40288129b573f8c31c4da784160b441184d2986961c7265bccb71a51346e10a8d1a95ef168c3044ae5876a06d40c44ae187823b8256fc1f71bd529fe1c8837f15ed29f66d58da694f729ec56f8a7d0a162b9253dcae114f6140c53f4ae18a0a141c5704afb86e20e2c1c18afa87fb112c1fe458388a2393a11cc2390b05055e0d690cc80df055c03740f3888e03ca2c2c5630b09199603c8f5e8617199418549ab82e6) (ReplayFast.packedGroup 6 0x2a8e68e8bbc93cb27944584a9593aa14640058bb8949b22c41db89e581ba40024e8c70d15e9132e489829112b60d3423d83130c8a191c80b88a51bd6238c6ca811f082604ec4f28649159a0f5401a802b0996274420b8e5315d615047ff846b1bd210f428f49e592b60cac7bd9001037a27443868ae893a3002c5a7491388f637ac45888e3023e224c44889131436047c471847b1bd6256c4ed8291009a03f451b8d95031e104c09d836313a1244e04c82ef0766244a4e8c0351a3a2d0a4b2c9d116f111ee4b281d711620264471811f02760b2447a889d08f607d40fd801910d2220c526865714b23784106888e88f725940eb88b111c6047c148813b059203f447a8a95005611ec1d98aa313ca28444f18657068a374411949e593ca28bc54b865514a1279612b89e4954727845008a2f13ed11ee23d8acc952b22740eb809905920bcc17781f1003229364378869145e220a4b2c8b1061e0a441a689650d2616fc2e286910b72364c0e7847b05de087a4b2c0fd023e238c4588a371126227404c834d134607c4503825714360ecc7df48b1831e0d3418a8647010219dc336829111c63794188811f02760b2447a802b01ca0f544588d4b03e208247b7889d0031238e0c781b7013a05240a383110793114c3ed418f852203f41e4802b11c626f404e867706220a343ed818f1e022a52471cd951d8e10ac0bc8310879303f41e48099013a25040d8803514090f261a683c901c9153e5688ba0899700d468e8b4a87930d3418a86770cda190c3238de50622047c148841301fa06f41ea81b1036e0f847eb82351f821bc42b08d2f04c627545758d1f177241dc615411f827603f41a6810d09960f2447189650a9e0c4418a818f0daa047c33b83d5046a15822a7c54f11c52596265894b821a010a471c4cb021a010c4714913869a20947df82f891c704ec1e48965037a1de406e89648ef304343a8816e8dab0d3455745619282040c780831088f7073c1004437885210e427a43c9869a094436a8677062a405c2b081f5099610dc08688f507921f944d18429132a13d427d86bb08f5108621088e287930d3412886d50cee0c5480b80990996043407e834d05f20ecc06e83c88dab132c36a85c71bd6080478281cf1b251b5658784cb821a132c0de87790daa03743a847799d8e037418846d581fa04ec148841305de132c0d88aa3021a3f5c0838941086610ac02e8d9500161b540978b9c8dab167c5ab44cb821a03f41a684cb08561b54084809901c91b56265842905e610dc086813b069a1de45ad8a4d1d8e0c4480b8deb0daa171a3bcc4cb085210dc2298451069a03944d181f10539132e08688f509961de46ca8b5b09f610e4265877905e610dc086813b11ea0d3427b84bb01ca36544d1809912ca07c47238deb0a82252c2e34779869a03942a7c10d01fa0d3404c87788997043407e834d0ce61c746f2828f0132153c7a2810909961b322a7c10d069a1c7476381f112260a3c0fe8de50ce610dc47a8b5b09ea07a421c86a10fca1b1c2a7894b8db6364a489cde5086e1cc44d1895b200210c421c9043076e147c2a04437821a0a4409d80fd11ea0d3401c800d086e00dc01d842f087e252c8298ab3037a2814489896509f619cc38e81a50e6207f414790010a82171c36383b70a3e192c7af4ab3807600dc21f842f11ea043427a8b5b01ba00ec01b816e9297043407e88ff11ea0a4421f842f007600dc6f2894b0e6200ac23d494b821a13d44a54aa381ba05ba54bc20b1bc128be1058809068a195c6e849d196962a8c5b34779928204240d88a2f1409106e216841a852304ec07e88f5156619cc33686771aa20c4404c809d05223d14744877913a20bcc4ff87a107ea28c65008a3106fe29524e8ce8909ee06f42e589d08ef313dc0de896504a2172a148cd51062202747e88ae71aa20c4404e8099156619dc3368673027603f447a834d05220f5c588429192b640044a0832b076e2a5c17985cb13a23654148842d149a109c6f48aeb0ef232dc51a4a9787660edc1ce82c900862a5c4ff8ab90f412b9e0de8b1107ae150a4e8c035140a25044b28b1107662b9c4e84b11904a00c2573c2c9073a0edc1eb8ab914ce2b9c5344aaf8ea206f40724a0f81ba0c524e8c035141e274468e8aae961f296417c4965961e25945b34b0f8232049461c4b0d87de203443f4af594e21c0453a4aeb95d21c4c37d8a6295d329c438c8a6095af39a430e4a4d949a30e408e8c8c8ef331946148778957730e45bc8aa186c62a8255cc3f514a6284452b8a310e023c1a559c34d1aa20c4a557c04d16952a8e1b18153139d2a8613989fa949b04a40888c5c87933b1c1e4413b8b221a4c09d43c996b604241e48a2f88663d424ffca4d145e0dfc4ff4a8f8b0e176c23386490c3929b653685af0b3227ba536c9f10b3a29b2502c3b51541252e06e8b5a91ff377c47f894b06fa225247dc4850d5e193a324c3b71599063e4ad8d93039e3cca09dca0511f6192409d818f05f207c40fe81871546268c69c813b0c9223ec0c78a0505f207f41a681f1030e2a8c4d18a8f06292a8e2d788d4951f063c187813b0c9223ec50282f903fa2a3447a89c1037a0f843a885af155e2acc38c84d91a292a362d789ec9503026467189a307de1632502c8fb0c9203f41778a5903a619dc4de85af0b32))) (q (q (ReplayFast.packedGroup 6 0x1c400d8b8f1bf112b627f84ad13a917c6169834d08f608a4024819103d22b341da8649023e03f447a866d1bd60c540f881f70d22387c34984170c1212b44ea85f08c1321344f245f189ee17c46458bb100ce334a2f8c9e5130a221a169c34d08f63ddc1148049032207a456683b5073a0a44324811f01fa23d40de83e90dee1ccc2f882d31422273450f8a1b142e198431f89e31152207c703905f1f5e13fc285860b0c1a284c50c8d2f095a193420585cb0b150b4e1a688f5073a3ddc2f882d314d629445338dd912961bf2169c34d073a3ddc2f8865b0c1229cc31f89f504160d1445482d31a7918fe0fb82948c1317ac3088dd91072205416c86348be328e453a8a1d14d229c434d86110dae20dc411860888f708a4024819103d20a44324811f01fa1e842a8896511fe11ec0de83e90c021bdc4bd863f0be209cc5ca463f941618446ec85eb0c7e18d223dc8f51462259427b847b12f6135c5c88aa1188525ee51c825714111476381851c91ff03f40f482290092064414882d912c91e861148049032207a407e87a101fa08a4024819111fe192447a834d0cee0c5480b81f513c925965068a1d06fe27da4a5c6570cba29c237ec8330cfd06460db8190809325ec0244561868a082c11740499d060122245c69b091501761a28eac809307a4566839d0522192447a834d0dfa19cc7d6871d00921b2c36686f70e621cbc34b856100ba122e5318a15149e297c4f586570c22122c0f145619f5a2ffc02141e38b5e22a202ec6fd1f5a0d3438e80490d961cbc3988acd1c3e08a40f483b5073a0a4432480fd069a1c743398fad00921b3434b86cb0dee3654021842709963ddc5ff805d0ec2078c4e689df0ac227642d18eec8ec328dc4ed89c103321d8237ec1e9159a0ed41488649023e252c1f481b7037a23d44b28a4f1422295452b86fd13ad25961f481b7037a259478289d314e229d450e8a6113fe1c0c0268d1720aa2fca4e9cf0513a6298c50a8a5f0df2275e16c8cd093a7135c68a870f8e1e1bf4539496593be27744eb86fd09ae34524a5c2290f7607a456683b5073a0a44324811f01fa23d437b8e1f083625944a58a4d13a627344ef89dd0d36197454a867f13b637ac349824b139618441698ee0952b277c53bc81f1c0e3762526c229159a387c20d82911d520d340f483b5073a19245268a1d143e1bdc6ca80431eee285c0f184ff0996417c39988371436208c57b4a4d8452387c20d82911d5201345f1494b9f9e010c43b894b052d27fe53089dd0a0e29d24b2c591069a08a45668e1f083607a41da8291023e3aa43498965202e09547e789ff142e27644f68a0585a2280e0268bda93ff16445ea89c10b56278c02689ca9383276c0268a1a92cb259470f88f5006e192407e89c103e227924e0c2290836010a4b2ce1f1381252e01b801903e2010a20dc09d029108a656683b501fa0d3420d843d0451106e56683b501fa0d3420d842b045308a408347b7998e1d465f4806518fd106e1a682290835158617482d914ed147633f88331aa5108652f8a5d0b5627aa20dc0fd159a0ed41a68941062a19dc47a8de503d2047c2ff8d9505361e84518856107ea00ac4ff41e9959a0ed407e834d021a07a40de841b128203921fdc3fb0a39106e47a81e9023e06f41f48731021a1084216834d0c920a446ca841a88430d3447a811f0c920a440f481bd07d21cc420d810d0842252c7bb859f1d06280a2cfc4550bfd10861a688f5023e192414881e9037a0fa4398841b1296047c210834d11ea03f408f8649052207a40de83e90e62106c01b81f113ca0392210c5e5052d106e0868b5b0836167c30e84211dd23ddc22886048b3f109c3db41e9821a2b341da82910c92047c07e88f50b3e0fa43a8894112ca2d6c27b81e91c461b0c30e842188422814526862316be04946174a4d96d6049461e4a05822204645b8862316f9280e5018129023a30ea501cc8f0222317a4f2c30f0132268c67184390876410c47d496581fa2b341da810d0ea225042cf8e891d691d464e0859f959a0ed4148811f01fa037408687510b3e3654215810712271de460b81151891238e607811518851de6097811d17f5167e08687510ef2041c2198efd116204c42cf48b1975222c4031812b181d22c60958bc48bd3303c0958b908997109c215851a85230d3408f825f87660f8c0d881d5857a3cdc15f41c9869a0c4418989a30c8a07520c7c2730bd104ee0d883b50309047e458829104be10b4214842f084e0d344d1811f062600ac0f881cf0c920be41d98a590c3200d4163411f84be10bc21488b1134607241a6818f0f76391c148844511c6104c09d83010cda0c3c08f84550086098c179854b0b8e132c656411f91620c3c07e88e3031e1eec1a6825f084e0a447a889650cda10bc21489a31c8e047c209813b005603742a585c712251eee1a680990f7527466138cea92cb06c450244cb995e359223dca3314c20dfc50144418df2298a12fc34d08f622c447a9017114a37ac04c88e31b2a063c08f8291082604ec16480fd09960f846c98209006a00ac50289130b8e296410d8f6f04be268c22085fe922700d468e896488af119c22b44cb92b60d3423d83130c8e23d44528deb11c6365408f8291082604ec48984cb009629344e889e507aa00ac55184171ffe2a542a08c6f0a85) (ReplayFast.packedGroup 6 0x22424f876901a108be33181dd200608ba21ec6a51bda18121fdc02f006208fc6a543a989d2123a180c5d508b61f8a169c26f20e90a662f2829885a32c7c5a08b22852306d471342698ca6158437c824f8f2620ac45442298c361bba10dcb55049e2f02109c6af132907a621486050ae507260ed8cac8323000c7f5411f97022f440308c68820309ac53e40fd84d229f2073c7e511f501762238e9480930d3408f804906560f8c02e80dd046e0c4202ec34d023e012419583e303d20d3408f804906560f8c109834d023e012419583e3036e06f447a84f702020f9437b818d01fa064410d80e716162c5455384d900b9039e080834d023e012419583e3036e06c407e84dd01ce072455240e78cba040426e834d023e012419583e50dee0f8c0db81b1037a063407e8229153e039c16c82e30a622a4454587f714b23ddc4148ab70cfd08a626e834d023e012419583e3036e06c407e81c985d2039e0e480e701ba238a10dc101070206441a6811f00920cac1f286f707c606c40de820904362cdc55a89a1150e267c32b8345075208a436d8b350b4222a440f882710021d343c880b716620a4418981d7045d0a46323867709562ccc1ff857c84530d141a68311062a075c33b8b330b5622d44138791045d0176168805c843704040c8811f069a012419583e301ba03f408f834d00920cac1f181b1036e06f447a84f71226136408384330856389c6ca88b08393310c4a081070bd210ac6ca419182020d3408f804906560f9437b83e3036e06c410480fd11ea06445978b0915062ac4074834506fa2b747bb8b2d0b5622d4413879105d208ac0eb8311128231020c8c34d023e012419583e3036e06f447a84f7020203f40c88381160d0646080811f01fa23d40c884db039106461c08a9c82030d3408f804906560f9437b83e3036e03f447a819104520404358821b14a627a432988a9104e2054174863b146217ac7bb8a5084370d3408f804906560f8c0db81bd11ea040435884f7045206441f286f7031a252c14884d70436135c33f82d190521fdc29842918412297c4f581e305d20d1469e421b93e207261748cc2820308a40c8834d023e012419583e3036e06c40de83e501fa23d410d810105221c746f28725039e02640e4892d095a268c43b88831132222416888928523082447a8897143a295444a8a7113e608644a589a305d20c440eb8de082030d3408f804906560f8c0db83e501fa23d452c81011439086e1a6832b07c606dc0d883e511ea0a8402b82910202277450289f28203086c0db81b1037a3794392889d0db6040443b88831132222444984ad05a3195c28e4291869a0cac1f183e50dee06dc10481e914e227cc537834505a215ea114c34d023e012419583e3042719b450741c9865621646d041918b221a4c0c8834d023e012419583e3036e06c40de88f50426296402b81c903d303746f241c9884213dc180829113c627cc4e589e909ae01345f74191869a047c024832b07c619dc507404985a6164434982d3045201240c887bb03d2047c0e48591069a095401581fb03da0fec20485a91126224400c4409911a061c00c43fb90fa21fc00c42918b5629a450b89d914a2135c02682908603294c5388a1b138227c426b829185a22f72109c2130b2e299a109c21313da16544f742138b4216ac53241c985a608a4024819103d20a441a681c90cee0c0480b41c983d208a4024819105a629b42c8834d04260fec18986450b1a0fbc0e443fb83d208a4024819105a6084c5558a6d0b222b341da82910c920d341fd83150daa19142c5858d08ce102c30e843d0a3e03940de83d913a210821fdc3fb05a6164411487bb0522192407e88f50811084e109818688130c3c4f28ce3002e35ac2b78ac708122b5a1fdc2d3045201240c881e90522047c1a686730e3a379423d830107f610840f4822900920644169834d0e3a37941488673060211041fdc59103da00ac1fd889d150111061488acd03d208a4024819105a619cc1a6871d1bca0c041da80fd00ae03743b085a315190c062c881fb14da36f42a3858b151e371a169c229009206440f48acd073a0a4432488f5069a0b4c339848b0602110437b863d0be2195c53984f5143517c65088a5709eb184416c8ee089171cbc3484301823e0b4c23d8229009206440f48acd076a0a4432480fd0602110470f86f7069a1c7433988f50c7e015c1ce87b70496105c24585f118fa132c28c84ab0c96193423f87e109ea163c36685670b8d18fe2568835180a1eda304c6111f75122e519848b14c517c60cc89cf0a3a277a220c11f05a611046f2447b837a1cc41f4430183d208a4024819105a6379408f8a5f06021bdc220c0dd07d10c060f48acd076a08a402481910c9229cc07e8a370d360a4450d82d3073a3bb451b830104ce281a180c9db14e6141c50d8bff0c7d0b4e1148049032207a456683b50c9203f447a834d08f63ddc16985f1060228d44ec8a6b14a2299c52e850712961472180c5f105a608a4024819103d22b341da864901fa23d437e830114761824387844114bd1bf632a866114a518fe16889f50a3a27c2180c5f10c920b4c08f830101ba1cd41f446098c7e29d2180c2290092064447a82d309ee11ec13181e9159a0d34064830101ca0f64304463f93fe298428e8a708c1331645d78c251a2a)) (q (ReplayFast.packedGroup 6 0xfbc1bf82ef0c3616cc2ff859d06fe0bcc555829c86ff13cc1bf4a398e262692279c59d1e0a29ba1bfc59d06aa12b421c80151bd628e4797837f036e06b40858a93087210a400a84f286ff12b42ce8deb14723cbc1bf44f3815213cc0a64a3992060e4449b4a2d82de21b22cec59d072b1c34679437f86fe21b41c088e886ff0e541bf88768fbb03a40268a2d16851676173896319e6167425689c319e6224c52b87a91a7e0e044a4459d8376295a256ccf3095a16723bbc25712911bee053816e842710ec21c83b1042519ae1f887dc8cc31e446d3459d8e021bec4df44ad99e6005c256859d092619ac7828a391b1a1ddc4d883f50cc225d251cc6fb19e519866fd85b904061982335c6fb130d198636884310876186467986fb136224d446d89b903ba1834658459d8df61c1c4d044ad85ce33cc37d896685cf33cc17386d114710b9e1e38cf3146a2c1c4e28cf307e60fc41f784ad06b219a42d988db1b5a26e457a833d05ce08344a6859d14ea26cc1cf899110be02cc79644ad960e33cc4d88af50926261c33083f512ea40dc6fd85910b72236c78289b9067a0b9c10689350a8a0774115855d156a1e2a249c3f1002a12b43358a9315660d3c2494b0992ee26d41fa8988960f1c546794ab387e213ac55947618cf21252042c761124e02144284ac795a22b1a57ac7150e3e26823d4c439002a04243d4810495d319c41f8848e95cf1c7c4ce4ad7946a33ca568c71f0e122692537c01714de0812519c71f14652b361c388c6958f1c1c4b54a7587e20fbc53a4ab987e607640ed893513622ade33b8572956b2004310880a956719ac24749f79b5a27da558c3f30ada15cc2e0903c9163065c4584493814a124a557c67107e2124a555c01706aa39aa509c0170cde284a553c43b08622a961d98da295472524386894c954317ac47b4a9f885236523d4c50f0f512826800802c8d571aac5044a9d836e00b2148c43105212a664da870113592a564998701126d0c664c18701131108ce1f79070845b08cc18c822c8c3f187c0ec81db125d10064b38cf307e20fbc51a85b30e261bec4af895912d6100453a8954952337ac49a43a98ce20ea2284c43b08520fcc00884310d46316c2844a8f85d62422546c43b085210c430d85b70bfd2a2e3808a838dfe2362540c3f307de257c6f988ca94fb0fcc1f789a91be6235253ac50d094d29ce4db85a31351273621d83f308620fbc4e649958d3a2652538c6690ae129be1ac81fe94db26dc38089ba94d71c644b14a69887610a430282ef1469299621483f307e240f42b88f0e94bb16d40184a5988620bbc6be4a57949a267438689a094ab225c3868892949f10e400a81ab0d9d29363898719137d2926481870111f928de51b87090e36270a51dc701123d28e63848715138928de4b5870112c528d651a89670e1a258a51ac71b0e2a26fa519c71b133928c6518870d0e2a224c0dd89629463225c4df81bb0e36259a50fcf4711f10fae1a883ea943710e421890430a3d28662cc859d11b1285e10b858e942719cc1014a119eb60fa2507c3071ac52836492837b1275282e275809f0921282646a85af1359281e1b8836f11c9281650288e907222532502c37706f62402004c00903c11ed61a288fe81e30d8c0e587b505ca0b540f080f10f0127fe27f84ae93ef0dbc4a649f59e0a02a24f7c6570cfd165608a8447004616524f3c66f0ad9279643d893b0702259a0f8c1f100311a0e05983471baa1a0a4f1ca9906de0e1c51c49dd82561dca4edc03b09822eb2056c0ad206a02924ecc5671755275e03f901a92cb0c9c18a901e82c7058c84e44e5888e1392092c965024a04a40908b5693a7111c3f78e5a939f1cbc27b49cd865616346d7454987e615224e5c33f170a0f4a4e0c6931b3602a24d7c571051e15b24b8c1870b4a168c4b8499f917e38124c2cc85026a2e9a324c3570c911b1e34e86670e421b1a27ac3ad09e925ee19d8bf092cb41e45a9812f16ed252e35186cc84ef09dc6404941a136004c71c48ffa18a08ca03ec03b00f923ee1a983b309ae0cc405f851e91eb0d0c32a85ab0d090fae1d982f107d5238e0cc88b1809a2f3244ec3b110f90c6e059831a8fd717e43f5489589e215d2443c2d507420f4a43fc35105e60f9243ec1b71ca121661a882f307c521361a483e2906b0ecc17783e28ff70c6418e83d31bba22d2189c1f706251f8e1a083d31bba2fc23efc60f11a6393c31c47a1841a08c23b4cdd70d091d86045808710911c7630c821d0c391c3e6b5858d07e6006237ec3a104160cf479646db8bb6186209dc0bd0275040608080fd81fa1f7c5c346d5882a3a9a347c4b91d9d1936219855e8c93085426b464582d626ba31fc329064a062228ec6570a0614722f8c0bd07863502219c4bd087e10cc52445e987c6394442a45a98ce2123a2cbc6b90d7e26522cac071096a122477187c70f9a35243b28d6d1c8507962ab81e48a231444806458b8caa38ca188c09d062115f61da81888af7131c082441d8e521bba141c41d05061e022b0cff501c9151e70e8e268a63176c29e8cf90a8513b617482eb13cd033e05985410a76063426780ce89cf13b427344f786aa1a3a26dc3bf1d81135e1df90b8895b19ac4d9449f83461fea069c0b301a5122e336904681eb03d4709444185e60fa2068c0b308e6) (ReplayFast.packedGroup 6 0x6a617f80550e4e06a41d283a3118203d41c6889883530b2402a86f70852005c00a8fbd031a067400581a907963de45d1829d0bd6080c4de840887b70fcc0e4805504661a241f887391b5a16ac1f981c900aa08cc34483f11b5a24ec4f2837b07b624922d5c0550d120dd41c3838d124221dc1edcdeb137a38c21d6c3ad11960724119802d006210a41ed87db1b2a0c4456643db806a104c2c8800b17350eb61ed8031082608cc0168035039201542c886f70e661cac46c88dd0d320eb42d5841d09ea17bc46282ef118516ae02a86f708521f6c6ca804706220bbc46388c514ee3da21d6c1c907b6015439588dd0d3208cc2c886f7059210ec214860505de0eb446243db805a08cc0188413006a072402a859111a216ac1ee83e100160f6c63c8cef1736066435b889b19d23a247c645bb8bd634322d5c055087610a439e85bf0bfe23542f58cee869f231c1c388ca855f40740c441db87e629c20e4c8db055e26c41a781db0392169c65641c983b60abc4d881c9137e236c0ee86931269076e2c8834f055e26c446d843b085216ac48080470c0e076c01884130bda34745c345ab869e0abc4d881c9137e236c2d581dd152116ae1a782af136207244df88db00622a4416485ab0f161e3440087b90cc60fcc1f885b91372234c698880b123a188430682ef19e627144b3868913ed16ae2c8822c869f07244df8017055e080c336834f11b6075c10085ab0d221bdc2c883f307e2193c34b82c90b76259c17e85f10ba627122f8c6f707e60fbc69b8f2f0e4e26e44a689a1041a0e7c0d38dba8ba70fcc1f783a51dc23d1c3058d35137116ee37b82c905de1ca448e89c5075b0eb477645ab839226fc00b82af0d26080a1d3c3ef0c1e174c2018bba855f07244df843b08520fcc33482af135e0c8e302856c855f0abc0e489bf0b7e3532157c1c9137e19a41f985710b7e00c20e4c8db05920d140e482af0dee0c8c48e820b05fa0be42d783dd1eee24d469e8b3886470abc46d83450cfa0b241f983ef0b5e0c8c17787371a6e26e41068d3d11b616bc37b83450d023da432b8935130e19ac016432391b616bc15786f703920d14164843b08520fcc480860506460e9c0f4865111fd0e9e15788db085210ec3028901064616bc37b8345059240f41d389870cae23fa1d3c66b1c610abe0e488db068a19f416483f307e20fbc67982e7095a259c4e283b7055e0bbc69b8a5714d224044dc85af041a0c8c404879310560e9c81e86771e7636b444b837d12990e9e21d83f303d21944342432383ae2ae2157c91d095a27141578f63129a0e9c1738967076e1bcc46d820b19e60d1433e8a5717ea14342d788bd132202dc33083228393236c16489b103922474105858a8393236c4d885ab0cfa0b241f983ef03921bdc45a8827102a16ec104820d1372163c69b860b0e6e18d417785ed120116ee4d888db0cfa16ac0e486f7116a209c3c88345059208c20e4c9b111b60fcc00b83ef05ce12b44b389c505de34dc2e389010402072208bc021022d0e56097839484270edc10945b38a422b1a2cec669156115761ab85f08a8b0e2c53f45118e122d0205dc0bb0f7513de398904484730ae411c44f38cce273a16dc47f0a210b0e1db82c280ab1ac402a410f99ba0b6a046c10f011913ae00d8f5489bf117c4ab4117850a045a200c44709bd0e562268fb6855f015446d82e712ce182c21d842908620fbc15785e50c0a17fc177891d0c3616cc4df83450b5e0b2431b88130f1e369a157c2af00aa0e5448e82e712ce12b44e284011c4239dc2018b47009a22f40da850f0a81100602a82e712ce12b44e283b7153e06ec504439580aa0b9c4b382ef0852011c02a89010062104c201827517450abe02a82e712ce33cc21d84291342293415782f105de18141ca8669006216fc27b43959202236c00b89b1040217b40ed8ca6855f33cc02a89a1149a10ec218861b06fe10a41f785b30bfe0aba1bfc3f307de16ea157c05507de16cc4d888db0b4e0abc00b8dbf1a0e080c627408b83ba26d202ac39519e60dfc02a84ad08020edc04583e71e5e0d244a4837b126513762188353186110760058ba288031c344e1437f80aa0d5404584ad07ce0edc1d88f05126e0dec4a740d18c3e235446381df1185033e105820d122d01561738cf3019e2b5c173837f124a197c67980d112a240dc6fd85bf0b2216e4465895d12be0cdc0ee820d0bd615142ae862900a9034617384ad12d629d44aa849312a60fd44ae83590cd2100446589b3066e0344427437f9e0a2b5a0d9c3f1014613ac3b0408b85ce33cc1bf808b019f1c4c4ac408b895a0b9c1bf896b0b3a124c53a895312aa197404581b9109e06cc29a8f05124a0ce404480ce836706e4249801513ea124c4a981b9109e33cc782892501121ad4610408b86fe0b9c2ce849312a610e42148431002a21ec27d84dd083a3c144d98d810366249405586690b22389c6ca808b12ba2f145ab83f500c6002c607441d90f6254c00a884f014e021c610437f8b3a12b421c842906fe124c0dd84fb037600540de80a70852365421c81b5020a05bc245889910e634fc1bd887686ff1674256837f076e0ec4109894f0cda0dec49b437f86fe16741aa83e486ff0dfc7cc8a9f05e62a721bfccf3095a28e41ea859d06aa0dfc7e1841c86ff167421d84290862))))) (q (q (q (ReplayFast.packedGroup 6 0x19dc2d28613064626ea309c50f064622e416c86110b5701345ef45a5923e246c48b89050c1a3ebc2cc88331ed10fee1a883fb123e0f8c285c43908520fc400a83ef0a6e14e40dd81b5094e365443781051142243c2858b6487f710c421d861d1afa0fea1edcbdf07b631d21fdc3510a1e0c8c16c89bb0c222f7c02688b9036a0f8a1edc061172d0c8e16c85a483b717040ed431386260edc17386e3077a0f0c2188d7d01ce174c1918909123a0dd448343238a1e0c8c0268bdf0c1e26e41ed895e864722f44558375114d0c4e073843b07e610c41f785ab00aa1bdc30987290626182c30d86dd042e16342c885b7151a0c8c16c891b122a17ac57b8fe30c650c8e02a86f707e60fc431c8cc90c9e204c2f58651104619fc4d643138b560154309872907f61bd476f86430a1e187c48d8917120e1664191835105c60c4c470456580ca018c5b9431386f60c4c48243fb8a1e039c2d580550c261ca42188d7d0dbe187c48d89170b3215946658bed05c6019403188e119060fec5d24565886235f4073843b08520fcc1f8865317b22fa432786230aca2faa329c351086235f407383230c460b8c03188e10ca60fec1f14653887610a41f983f1174236e47f545658aca17fa1fdc4291b2a365c09a90211f6624141bd890686470d440738cc707c6039c21d842907f6092c2e18c930bfe0c8c48a4637971a0184638462185560a945ec461f886235f4073860785b2332c1558bd88a1f0fcc1f78a168a1b00541f784190c0e38d4015850f0a1a031a30ac2170b7a1632309c5d30b59181e1f7873d0b8a10622e9c2d9151d16ee16c890e8b5b039c66045ab81ce247416c8cc08b4b183c665459b92b2244445888b2818b10e41f8843107de129c25580c50a3515f604486828a9f085480745058676372480444dd940a2392256c3f107de0314257441d8cbe194c49943dd8a8e35f21e5c42910fa36521d7c6131f750eb61d681a1034625621d6c84f034e215a1d3ce8b05810dae6be81271ce10c8e2ad8cc885cf0b9c02a89668623015425689c485db0e1c4b1422f936225741c3892e83b710ec21483f303b619a40fc8322839324c41c3895e81cf039c0e483ef07e616446f9824304420bb430a822e85db16442cd85ad0b4a26dc0ed8a7c845f16444b785990b2625cc0ed896c8393039c128843b085207242ff8d07086210ec1f783f301ce37cc11782ed0c3635f417981c9085217fc18889b11352257448a860f17ee013445b83a70852365407a837512850c461f783f301ce37cc21485eb137224741d387db189d08be0e4843b085217fc683822984522a8448042298bde17b44d841c981ce10ec21483f308620fbc0e486f705ce01542568967138a0bcc17883b70c0a08a46f9856d0c36190c3774229887610c412285b71cf608a210fc54f17d1072610f80e707e60fbc6ce8311039226bc328841907de0fcc6f9880d12e608bc4b741c9887610a430281c886230944073422f85920bcc176895112160d0430786811fc618d210fc0e704a217940e4c24307d906a63058fae828b068c3b440e7805a072402a81a907c20eb411985910dee10e4218904301ce1ccc394851509ba08bc0a289a5131622cc1d7850b20be20dc3c780550e660b2411681d71bd624ac19b8391046223cc10582ef122105160a2821e845f02f42be421f915e23042818cea828b066463e85070a0a264a073c1a90392015411980e70e6a13741f083dd075a16441b5899d0622051448d821f11c622ec7c680bd0062020c02485b5126626b419b822e843f246c1f0843b002e10c430d89b7043e183c6c98c83017a066445d4145839206a41198591087610a41f983ef05de34dc0238605028a23f2188c3ad04160834188891a86d70b240e482330b2201541d680e70e6a06a426e83e10b760824105820d1b2602f418888a11222066463c4311839206a41198591087610a41f983ef05de34dc023860511f205162e485ef08261072073c1c904660eb40d4803500aa0f842c880310826002c39583d707ba0b2421d8429002e039c7c680bd03022b947bc8533173a1adc20e85ff0c0a16d4177821f0289039e0e48233075a06a402a872b2086164437b82c901ce0cbc10480490b76263c4e188bb12661a6405b83af0a160cdc3af40e7839208cc1d681a9006a01542c8803108261cac164843b0852039c0a282ef0c0a16ac20e414588760fcc21883ef0c3a0dac2c785d281cf08cc0e483ad035201541f09043087210c4395851f0a7a0b242c8843b08520fcc00a83ef0fb636540238145027a0c4450582ef1a720f2c30e80af0b1e039c06786510c0e16ec48d88bb126625246ec83370f6220ea2ddc3450b75181e6e989c28ba7015437b86390ba6247c2f8c60f1375174e02a86f70d3213d4306891686d7204c40888231c0e0dac48d8dd9138516ae2c880550dee17bc2f5889f120623dc1d786990b6a287a1c6c38706ea24820d4c1a90466072402a83ef07e60bf439b8d37075a1644164838d1e5e0cf41ba85ab129216ee1188dcf06d516ae10683db86ea25121c6c96312be0d141b5820d1a790b1e411878f06d608c410689b6835300c40e4805504660eb417e83db0e4e0fcc1f886890c9e10ec21c86af077216442148431082616fc2dc8035005a17fc30c82c7065e08240d4895f12d6257414ec60d0b75) (q (ReplayFast.packedGroup 6 0xfb440f8e0719e602bc21d84310e5606a42da861904aa033a0d4c31d04120fbc4bb81a91d5d0fb611781db03d20a741d383eb083a33cc057873d0e6a0edc01685911152209c3c8834501ce02bc2188353046208241988d0514ba08241a280cf1b56182c70443eb845e07a414e83a7068a164449a8975167216d441389b90f221e821d3c5910dee015449a89750cb216d44dc820d1ba50c460de8d54842707a4117859103b602bc073821311b624d44df829d12ea16d44dc820d10121e343c987a510563da437b8a3514ae0fa40de8a31177e217a109c22f0b22076c0578055083a1bdc18880af01ce084c1c9837b04be0dfe43488c9076208a643e802c8427015437b81db083a084c0f4822f0b220a743da833700aa1bdc2c889730b6a26dc106822b0f26206431a837b0c1a252479789c2842702bc0ed822f0b2208a4109429d815e39da114c229053a10741c98311918e1ed4499429d91b624d44df86590f6908a608686f70d66295c18887a9053a24d2109c1db01ce084c679822914a9084e0f480e7045e16440ed80af0dee0dfc2b4802d042608b43c9882b074e24d47b489be874f10743da893311260dec1c38949113a258a109c25f10d2084c43e438d803e3c4a1bfc0e7192507a605780e7087610a400b85ff040607a21a7c6590a090d1e05782e911b50c4e17482d911890b9e1748868853b0de469f8aa284bf0d3c46d42339432235c2d789b6845f02bc119422999e60b9c7008a5683b702bc0ed8669006200b42df8d7e83d307a414f822901a2325a0f4c0e7015e005c101843b085217fc85d41db815e005c101843b085217fc0738297015e005c101843b085217fc11480d1194d06d621d8011086200541f7871d0e1e186208fc2e905d6232a057c0e7053a0854057822f03d2047c12f83b3036a07e42f5892f07260dec1bf894301ea07520dac29d04be0ecc1a8811f03d208bc057805501ce10a4023822903b60c4c39a8055087200541f185ef037606f40da8539014a0414516431384520ecc02a842907e60fc41f78d370e561adc1f185ef11f223f426e85991b5a34fc2b486751f3e33da12fc1e9045e02bc12f85ef068d097e08f822f015e07e4189425588620e9a08fc1e9045e1794057829d042a039c2188255053e08a40ed83ed0b86094c01786491c4e097c02a8737023e0f046a5411f8bca0a7c1a38281050e047a12ac22f0bca039c21490ba83d308bc12a81e886ff005c00a85eb08110c8e1f98ab683d310ec1f9822903f619dc0f44255845e179414e80e7085207dc8108adf053e365c7448f791b2a106c01782550766213212ac0af00aa0a7439b873d0782143429e422f887610a411785ff0c0a09541a58f7684ab10a421d822f015e015412a85ff03b61cdc7978322868f23b41c388e4845f08bc073829707f50c8e1c68a0c84ab08bc0578055053a0854073842907e60fc421883510766095419181911b2a011c1e5815707c600bc7138b631b2e06ec2e285c31c12124481087350dba39ca191c29d042a039c1a88255076610ec21485ff0c0a170c01783cb052908be214843b045e07e4302804701ce0642117c0af068e0c8c21d84290bfe075c14e821501ce10c428583fb03ee08bc1bf8daf07d508be02a83f307de1cdc69b8145045d142e00182c087f710a40238190868f10ec21485ff053a039c0018df08647092c218829d0c92389c10a80e7057a2734160422f845e196c02a86f70646257c4b189251a623ff44bd432393920c8c1c389328647196c02a86f70d020e1c41389310fb234c2189c22903ee17ac117414594e6164c2cc89ac815f0a741fd80e7062616b417589670a16383c4df802b10be0d1c1f783f31a6e26e42cc83b306a208541f88331064602bc36e872b0c9e268432881448a170a742d682eb12ce0ecc189821501ce00bc1e5802f18aa352c2b28be287f70a742d682eb12ce0ecc218843b06260854073842907e60fbc30c858d0b6e17fc10a83eb80060af2191c3c119e6295c53a8215002a0b9c1f58351037a06d43b74313853a039c21d842907e60fbc69a89b9062618344e283c1058a0c8c2ff8002864710c4073829d07e60fbc69a89b9062618344e283c1058a389c10a832305c60bac480896703f20d4412a85c320810c8e21880e7053a0fcc1f78d3513720c4c30689c507820b1471381db137e166419189750b861062191c4132082331a189c0e719960c4c14e821501ce10e4218801505c60bac4808967215a07e41a88e0904aa389c2e18157005e04247a5813a86270a7410a80e706260bac807896686270a741f983ef1a6a26e44d88593087610a42ff80e719ae33542ad824b19310a7621d84310626187428783110dee0c8c0ed83fb086210ec189861d0a1e0c8c0ed829c875f1844665429d887610a42ff84310c3a35f407383af0c3e245c14e8914875f10c421d861d0c0e247a191c313062210c421d861d0a1e039c21487370e6a0c8c2ff85a5075e26ec48f89b505b2183c30943af8dee10c46be83af122e2454285860d0bd62fe466b806519210ebe34c83af13520b6430886138bd6335a1d7c3af106e201446989ad0b3213d22d2c3110dee0fee48e89b913620b642c987de864710c421d83130c3a143c07383fb123a0c8c4dc43fb86261cd437b8431087618742878d7d01ce0fec1ce8213076a) (ReplayFast.packedGroup 6 0x1cc46798701011626547488a2f03aa208451d890303b31e941d982ef06160c4443041d5932a1c041f983f106ee253c057c6a30c9d022e3988cf307e6075c45280af011619bc2b989950bf22a540ec8a48815f075c1f9893303ba07644d688fd0cde318a000c0f500aa025c3988cf3044213cc0da800103ae2294057866f011624cc0ee89ac8117075c452873119e60d14380808b076e3e9c6a28d9909fe07340ee88b71fee26320e6c8a31fee24a2045c08b152902be0eb83f3132a15c454a81dd1531000602a80f504420ba404b873109e606d467980af000106d61f983f104661aac10b866f1b69000602a87311cee13cc6798429195a284c4ca89c3036a085c536860d19aa1f6c5dd8055132a06d439884310002002c6938127052229646b88a64815f0ba411085af0cae32b45098995042e29b41068de0812f03d41748055045e025c2d783450cae02bc0e688ff00aa03d4174822f012e02bc0f18217039a195c1f981d7114a3ee417481d51352077449841e381ea025c32b805505d208bc05781cd03c6209c40a85af07e618ec2f2823f03ae1dac117805501ea025c2d782e9015e073432b8221068a36ac30583f307de171c2c782091ba508fe17485af0cae1ed2114c1dd11fd07363808719134902be32b85af04421c94161899519e619bc3398a130e32265c49581dd195a42fc0574097845e03d4174822100aa025c39282c3132a19bc3398a130d5626b449981dd195a324c85f8e2112362f4c02688bb12b600b204bc22f133a03d4174822100aa0fcc1f889c30e0e33cc04b82170b2207340a18d690b95085e1f983ef036a16220e6c0f505d208bc4ce89c30e0e33cc02a8221012e0fcc1f885910b6a26b40a1864f0ce6284c49981dd193d050e1f983ef0d2e1a8c27a894912360eac7a040979386015421d842907e610c430c8233136e18346658d090b2e17242e38d0d082619bc00080970ae503d621d83f308620fbc07a86f7039a050c10b82f10c3609446f94217954e39220a1c6f700aa0b0c28782170452153c51d825f090e1bdc10b8229087210a411f8d951c020fa40a18d9705b2303211fc431054235f433e850f00aa0b0c11f8a49053617e40a282950496342211fc2cf17be2e5c1ed9019009a00fc12b88a7035a21da114c67d00aa0b0c17982f11492406451d82570e02253a10bc055085208a41798047042e4064178850f058608fc48d891f122e36dc3068245049d08fe28782c3047e097e30885f0842f23f46db85c50b82085a11fc24f048a08fa127c27304da2e2211fc4f30eed08be37f80548453143c02a82c306a210c475283e51afa0ed437f89b71386246c45d860d05b216aa10bc8f707ea23ba0e6c0f5039a234402a8719150507360e688dd076e03d437b802d03b706f480041cd81ea2a2c02a40f580aa33cc39287310e5e076c2c881cd11ba234446c89ef10521fdc07a818d0a5e039e0738507113503d602a8cf303b607342c8872511ba10ec21880f50c32235c3068cf081eb33cc39788d913de209c40a872511ba0fcc1f780f5059218e430586111a6a231207accf30e4a23741f983ef01ea34d44628313075d03d6679873111a21cbc46c89ef104e20543928487087610c400a860b154e187431c82e3118620d4426835301ea211405481a3011230020e6c05519e61c9421d843106a209440e682170a1e2a9c30e83e306a210c478b82bc839b08a402a8cf30e5e1cc424384290862005412588a5039a389c78e8165036206b425680a91b2a10dc0b78873112620fc44286590af907361258cf304520f6402a8725086210ec30c82510b2210a4162822f008e39540e6810112062384474869b09e9073621483f1039908be12883d900aa1c94218843b0c320b1402a824b07b209442c8872f0e621c942148297052a39543618d97018a30342dd82d91236244448f851d120d08a602a8cf30e4a10c421d861904a20d44114824b047e382411782318b2e0a5a117c0550e6210a4023859702020f8c47988e1076a238c44f422988620daa109c997133a24ac32a850483b70154679872f0e4a10a41f9843107de06d42c481db07c20f5c109885905e2011c6be821f0486051456989e684270fbc1f981b50b12237411988d70c1a34220edc05519e61cbc39283ef07e606d42c48cf303b605140f49093198d07a62cb805483b701541f9866f0b2e15b20eac345041a1684127823081cf13fc28184ad119d01560738055198107260fe83228353254c0ce8882819f21440d08952815f267454b891080ab015405780e7087610a408f834706920ba4171831311860ecc7bb884d0bfe033c464838104520b9a067c42906ce327414d405580aa0ba40578055068e03d41c982e706f6047c073843b0862232418983b1019d03d617488c6819f3cbc07a8e2703aa1c741604055815e039c02a88db118e033c1c9837b06fd033e057825f00ab076c06789bf12660bb40ed80cf045e07a414e89730b6a26dc073843b086201544e186190c1a333a02ac1db019e084c49981d911fa08bc0f4829d12e616d419b89bf03ae16441db80e700aa1bdc05782c7102600b431d83cb0531033e117859103b607a414e83a707d6107445488270f220d140578231041a033c01885b50391033e1178591068a039c0ed81e9053a0e9c1f5841d1152209c3c882310412))) (q (q (ReplayFast.packedGroup 6 0x4218801116b621ec44481a718e20b542b2886f0a8e2f3a008c05501ba2ba40b788311105000602a843b087210a41f98017002210c400a808b1b2a02c4042832d07620ed408480e9007e0a5414d85f918b600040e0804904060374015824b02de2c32000c01107e610ec0428431085201540458d95076202c401f829b18b6005421c8109000211ec0cf403f810a03a41ec8cf30116005421c83b102120edc05884291b2a000402a803f08f600bc0168dfb033e13a418c419f95d2005437d8882807f021407483b1076a10c4093832d016210a40458d95000201541f881c1009200fc3388cb481d3022c00a8439010a0ec408483b7076a10c419680b10852365402a83f107de0fa4398822b0b2e146c0c884af04ea23a44368a7b11e6067c61b403f802a10e40848883115a02ac49e88f10fba03a401f890d16be37c416e88cc810b02c402a80850e620c4442a83e4810b02c42f48429011636540008055086207344be8883086e07544c480850362286c71381da810b00540538de5010a305c0988b5483ab022c0e684370002220c05880550e4a3e9c1f28e9d02d2078c48941cd839a075471d41e3802a1df20eac055011600541f780dd014a00b4452824b083107365578054827710e400a86a30d7604245ad40b180aa02c41eb83e10e5e10a40458d95039a2164018841302762dcc2018d1d0bf21aaa09dc4290116365402a80b10e4a1cc439783e107ae073442c82ef03aa067c09d41d58062104c218843b0c3a26944ce88d1122216bc3088d1d1749073602a80b10e62022c00081cd111225f4479867107e60fc41be864f0d4624fa0e6c05501621cc41eb83e10852022c6ca81cd10da082409dc0010116220c05880550e621c9421c8431002a0fbc0d18199107e21946c485151f4604ea0e6c439085200540cf8b731d023a7c84140b1816233cc0e6822f0e0e1c044ce41cd816201540e68671132a33cc4d287190dfe270a0e6c0b119e6000402a897d0e0e1c644c489830203199c4ca40b18116000402a80b10376262444183b70f5204044938f7306f224f20ddc05501eb0fc41d440b199e61c0402a80f501621b2a07ac00100aa13a407a40b180aa10ec21483f3002210c462d84290116365400080550872005405889831106069428480a7021205ba058cae900a9022e02a83f1002a02c40e681bb09de13dc0458a11047e3cec80085a9015106ee0e681bb01620154000897d09e208343658a11047e093a0e6c1bb00aa00041f8873103c625f20ddc0b100aa08b40ea81cd03760fa439288611206068c1718c70837708cc0f48055016206ec119823f03aa093e42a83e6847f10ec21c842907e6004421883b1076a316c8124233839a0154000823f04660f5c1db86cb09e2262211fc1d510a908ce0e680b100aa00041f883e70e4a078c4c441cd80aa0fc40f18055000208cc0e68cf2846700040ea8851034608b447881bb01620154104cb730b2e09da0eac0b100aa00047d6820d124e08cc4c4823f0dee1cbc4c190090412207c70381d4847f26242908439086200544ad90010a3622b41d881990a0e042c61b893c84671c94802422d837602c402a8001045a08cc1a98fad106a08fc37b87250e5e0834189824f1311083604f820c849f2334493890d1e2a260a11fc23300aa02c40dd80010872256c80083b1076e40942788209131108ce02a80b1037600b4116c44105e608ae2cb829a837701541f8822d1d1216a421480470162015400081bb04561bdc397898304120ed40ea8859106e2334411868684131b44290843908620822116c5210162000402a843908623794106892703761b4411586f70e5e260c804881f1c0e0754104c8ad0a3606642838c7c83ab30d449e8d5309fe140c2568978837702c402a800113121c946798a110e321b1c4c140b180aa000421481bb036e06b41048d97041a25f442881d51bca249c19c88ad016225f4283822b0dee127a115c70719e5083633880d6841301540dd8001041225f4278805500022ba44be4209837610c40d68e2700aa000421c83f103aa1b4428d81e303b722b4383850719e62e7c5f383e100c633120eac00100aa07548268673132a26220eac055035a06dc0c6800103b61bdc392872f126e07544e18771105640220f1c67109e2123a0edccf300aa000438c86ff1306270c338899483ab262446088610ce2035c05883391b85073638180f58dfe260a06bc3f109e2125204bc0d90091000602a86ff0001022e02a8731037613bc27b8a11029d0006000859101ea0ba402a80970e62022c06b81cd12660cdc0ea81d903b621720ecc30b0f4e08b20eac3f307de0cac1ce83b3154e0ed41db891b0b1e22ec105825f009a0ab411541cd81ea015404b8221090e04041968049005904066f28731002a3cec6b881bd014d035e02a80f5012e0ba439880010b22022c6798487068a195c3808101039a19cc6f28349132a28bc6f08a3b04120ecc79d80d71ae107363988937076e3e9c6a28d9909fe0732080c055012e1cc4679870101ea0ba400085910116088421d842907e60fbc0ea866f1426171c0ec82630c0613dc0808d37071e2262080c42904c6011c17c810083b31644398822103b20edc1618fa71b3242fc27f86571d2228bc6f0881f121e0c846d2849c83b333cc4818e91145e20840ec8a3a83ab) (ReplayFast.packedGroup 6 0x256421c8431018a14540458cea814f015436586f700021b34333900912c5022634d83ab0da2222c36c80a7115500fe000895900aa10a40088d9508621a8c61a8ef71c4e22ac4848199009a2f3c09a836c802b00544958089016233cc0f4805500021a8c0708e56802b1c7c0d38055085200446ca8cf303d2005434e86cd007e0cd4070836f00aa10a400880471b2a33cc0f4869d0d9a19443f588950e42069c1758949127a250c75685a30fc620a46d583a10fee182c483852f09fe2b82070c001077a3f5201fc055007e0e8c1cf88a3186a2482059c21504a901ae1b78948802b33cc0f4801500aa00440d3803d07e60fbc34b86a3033e01ac19a836f05d6253c1e987bf1c0e182436b89070c16183469a894480d7069c49b82eb020220e43ae806a802b33cc0008e568023015400882c9016233cc00081e907e6005472b86a30d2e1cec33383ef01c225ac49d83ab02ee164427a8ee11e8e242430580b282ef25ac1f982170ada257c7a9895c827724dc080c3f307de182436b89050c16183469a893081c3004400a80b119e600040f480551cae1a8c07081a7002202c467981e919de34945cd40e180aa0b240588cf300021cec4ac893f033e03841b7892b0916020c1b988891f5a272c42b40e18002256402a83ad033a22247d6836f1255005600880b119e6000402a84310e4226543378673020200544ce892b132e0d044bd881f105620043a5836f127e3bdc6be82fd1222221c469818d075a26642ae859a802b040402a80110592265433780b119e607a434e85750e42069c00a813b130625fc3f183a1073e243477b893c802b04040d38055132a19cc0588cf303d21a742ba8439086200540bb80e10a2e062c0a790430151062e21c84310a2e000482181c481c304040d38177002202c46798055000207a434e857501c2071406e8f2f149d038602a89950ce6000421c8015029e4094054901d01c20ef470c8ede82ef040402a801105922654339866f016233cc00081e90d3a15d43908439002a02ac0e18105024a34fc6198893111a21dc1b087e2827704040d3805500220b244ca86730cde19440588cf303d21a742ba8721002a0f0c09d86f50c1638840bb80ab0316049410d8893111a21cc1828f568317015434e83c30dea38840008439002a40fc7d1818a82ef00540bb81ab01523f4c0a64177855e053a09dc3c30202015400882c9132a19cc33780b119e607a434e85750e42144c09d81771f92104c2018b7482ef00540d581691d4504ee27f8015015604ec092816902dd04ee449888d110a0d042d187e3063e1f9a080c05500220b244ca86730cde19440588cf3000207a434e85750e421ac44ac896312a6257449285a3067625ec6d5881f104e20a43058da5102a1fdc31d85ed0bce03f427f86e50a5e06340cc8035043e22ac080852d10f504060a5814f02ee020c11e85cb0a0a104c6d940fd87e20fbc37a8f9d065a22ac25780d512a902c6000805501620404074401180aa021c679859700220a6c09d4011810e33cc02a8597002100fe02a866f0cce19cc497893305d61f8a008c29b0002021c679803f00220154175859701fa19cc4ca894b0e76122c09981911c1623a20c8c273171903f60438cf300aa165c01f818d0022005c50381910cce16744a5820501fa23a20c8c2eb000233cc02a8a070b2e005c39d89950cde08140c880fd11ee07341d187e281fb0e0c07e85ed125d07364748c35113d06c632b8926833f0e941cf894e81af028c06b4085874a207c4158e070e961b641e982e50109021e000808701d10646499838311f903a65198a6b12b1021e37b800100aa199c6d880b0807f021c01f800100aa2654058c5b315a2256201fc011010e33cc05880550b2e03a409d82eb007d04ee00088ed04ea0642074ccf304560152073c60b0c1a02ce69a895e8163000402a83f307e2256432786a3127e0dbc1b8892b11e63eb45ff802c814f13fc256808a81130dbc49f40878022000402a86510cde199c3398087014e022437b86bf029e020c05881a7132e24ac10981d703be0a7c47940b192ba249428281d703be0a7c47640a78002258c0d3899c811333cc04380890a5233340338ba8811300041e88958810f015433380870112000467980a70e362562053c71919e502260008cf315ce258a043c011010e015435f86730cde000400b8925014e081447282df05162dc2043c055029e1afc33986670cde000400b808912c626b404380a7040a23f416f8c68814f1afc14d40898106015435f86f70cde1944000850503ae0a7c04388f707062572043c55b191100460008055002a00441d681c7010e1bdc05386510ce219bc33386731e3e1afc092883f1106223444988730112301c2ad8504814f02c4000801100aa265404386f7014e21ec41f80c5067e226444280b30a06127a053c087000200440e3805507e60fc405340b1810e000400881c700aa0fcc1f88889014f04ec32740878002004402a8cf3010e2564053899515a1029e4448001038e005478f8124810f33cc38f80010022071c1d6805515d2213c43d8015014e254c26c808718050046008801500aa10e47d1408b92aa140c4b5408581ce2372008c00100aa0044015808501ba2ba40b7888310f621a41728c0c810b0044015800116b621ec444886905ca00fe0d38c728023)) (q (ReplayFast.packedGroup 6 0x1c8c2cc801506821bdc340865701ea2622034c055002a004439183a1033e3bdc48f403f8052005c00a801100aa1c8c37b803f126e1664175836f129e01a41d188c1186a0e1444c40699ed220ac3a5836f129e0d041e98385032e226461a88c0807f0154008803f0002047c164843108761c8c00b85770c3202cc2e9403f802a0e9401f80690052196400a8341002e1bdc30685991b5501a600a80290682005c00880550e461bdc490859900d204ec31e868110561d2c1e9819d032e21cc61a88a280d30d0441b883b10461d2c34083d30cae06740d0892710e6282c424403f802a0e94014801700221bdc34d836f02020d0441b883b10461d2c1b783d306e606842cc887310921a0450581b08053005400880550e5a00a4499806b002a004402a872d002e0bac2bb86f707e60fc43518ef71236193c33781450fbe26b2014c01100aa1c8c39689c3002e183400a82eb0dee0fcc1f88673005202bc4a44029874a1a6c36b883b0e9600fc19e88d917fe0dc447e4017802a004402a87230e5a1bdc00b89c3136e0bac10b8591028600a201fc3d306e606844498fad10b900a600880550e5a005c1f983f1005224cc339864e8053004402a872d002e00541f983f106de25243278ef7002e004402a872d0cde26b400a82eb136e1c8c4e18001087610c430e891b0a1e184450982fd11b2077464c4017802a004402a87230dee00a4034803f010a022c0538017126e231c1d28a5d125e22d43f1881f033a065c7038873114604ec61a869b1241005e053808b002a0d0402a86f707e60fc432c836f002e19bc2cb864f0ae61a8c0eb88ff1191005e37b8f6910421e9405380850116005400880550e5a000421480170406172c20980b1008e0bfc0688f2517020e0c1c2907710da13bc64a40b18116005437b836f0cb20d0402a80b11dee232411489428163005c101805500020bf411840a7810a022c28785b70c1600541a086f7014e24bc32a8daa814f0d0432c8daa81170bac00a4085802a0bac00880550e46005433983f307e2193c351819f06821bdc042881f1056381c3a583d30ce60fcc1f8864f0d46067c34b83ef033a06840cb808b1f5a218430486d71e62211a045c697113220fc4328609069a02f46a3886e811306cc335883e810f000402a81a91f5a033a042c0550ce60fcc1f8864f0d7600541a086f717e21a0432b8d8b12fe16d42db8030807f00a400a83410022015439186f713760bac1d2803f126202141e987c110461a0432b80f5130101a601480150682004402a87230dee085c4dd82eb074a00fc498867300d220ac3a583d3010b06740d0888f1f5a216a034c6f707e62fc434089a90cae15b44c086c315d100fe1a08f6910560e141b7874b111e25141e98c35032e22e2014c0150022015439183f30b22168c2d7821714fa235c337856d0ae217e40fd88f9070624c200ac01100aa1cb40008963002a16442cc85af1501005600086f700aa0044391896b0e5a258c1f983f1007e193c351893b005220dc41186bb13de005201fc00100220154391896b0e5a258c37b866f0ce62574492897b103e20047038029127600fc4af88d31dee242201fc6f70002004402a872d12c619cc492866f12ba0cec2d18651007e047c11488ca807f0154008872300021bdc4b5872d12c619cc492866f12ba25ec40f8e07005224ec21d84310a1e3bdc30e40298d360eac1f983ef0c121b5c0738908802b2ba44a940118162004402a83f307e233cc36086bb0c9d00460008055085200446ca8047002a19cc7d680d717fe26541d6808719e600fc0f4894b033e00a4430898911ba0cfc17283d313961f04041882309163ab44e14029807e005402a8673132a10a400880471b2a021c67981e91296067c0e48fad00020eb45ff802910ae234449f899705ca01a43fd858a805301542148011008e365400a8673010e33cc01f81e90d9a1a5c4ca894b033e07247d68001075a2ffc06b8089067e00a4042893d12fe233447a80688113212c42282e5067a0f4c3df8e071116354c42184ff0a0612b4429402980aa10a400880471b2a0054339808719e600fc0f486cd0d2e26544a5819f1f5a00041d68bff067e0214756808905ca01a44e580291291022602a8015085200446ca8fad00020eb40238bff11b2122c6cb8c7880d30cfc1f883ef05ca0f4c4e587c10f7e020c3b68e071bc6122c0698d53065227fc4c7403f810e015400a8673132a10a40088d951f5a00041d6804717fe035c4ac803f109e254c465896b12760d0c044883710461db475680cd12c600a6041848a802b01540008015011625ac062802901d2165c6794029814e13fc000801500aa10a400880471b2a022c4b580c512c61a743f5895d124a256401e86cb112a1bdc37089532012207c4138829100236943ae88150fee14bc29583ad0332135426888ab0a262554239849d093600a406a806907ea2542034c95d12c6168c31d841319e2116c3d5875b0faa101c4698aad00d10356000811f0c92174a053c3f107de129c00080150852004402380551b2a022c4b5869d0fd62574062896301c21b2c2d18959112a254c37b892512aa029c40f88271052369440a874901fa035430588ab0c72047c2e98649075a0c6c42740e18002005402a808b12d6031407481e919e5031634e86671db9022e3688001002a) (ReplayFast.packedGroup 6 0x4346608025004e117403280f118f630cc1848303088e072c15184b506c63464750879704b6398c3d985d90bae05740af879918fa40a43a0846b190a01cc37086410db61d1c2bb82230421022602382631b2a043401b8e89027a062c04483048617324c0328c6a81130094183808901e301940788c32860b302c0328c0086030bcc7ad8c9f05e6115402382631b2e2d8c64e8913006e009c2ed802506020c1c182831108d60514258830a8623009401390670617054c6234305998603c4624430185e6115402382631b2e3274489803707fe176c6058c1717f60d8c15181cb08fa1e5c73187b302a23064814846b183e051437085370ffa130c28c854b036212aa044ccc501123102179c2e505e62e6a17ec22b16c10bce02582f18b222f5c00542ef8aca18da0e6c12f079e1ad472587f303990bb6031828519250b9e5aa806318150b9666082df80c62e6a044c4b902a50156044805485bb1304086908b08ea3d14332901506d108ae5c18b55168e00840388363039609b411542d5803a006c60442cf823a2d82165c6dd0e690a762ed8145053a1a8435385ff0b6e1862163c71914890a0e22883170cf21b1427d40cf96c6033a0f2c025044a11bc6be82a104ca07941418cbc858b3bfc0f842c380ca31e2104c07902663c320ecc20903b10ade24484471c6e1f2472d85510b3e1ac409784e2855f115424480231b2a043407b8bd317920c1c03880931e463db207bc45501ee067a0eac5db17822d5401c846f08aa03dc0a2404d83aa1fc43f686b10f0a1d8c2cf855100990ab65e080cd16a90a7e7978f82853b13342a6848300310a6e03d807909990a6634e87230d910a460a5828b807601e400c42778c3636bc15e4069832201a4364425f888e1eb20a4c9ed0b4627c207bc46f00723f147168d95057203dc0a48f1d02d6153400c8483010109761338cc284af099c5ec425584c6099c6648b8d08aa011a127c0dd1f9909160958d2c83d311440f4423f9fce1afc0ee423d8786017a119c4c11d7908c609a8ec6845f01fc085422d8dd61872115c02702a608a63a18423204d085e22a8f7082a7045403881cb06c61d043ba8e408223054c1b1811101d5085606e909f19b9084e85e8f80841311ac104420f85962bc2106c3c31f05082e0f18a40841313142f1814483e3022406b41e98bb63b9a0f1c3cd07a233420efc03702fe11b47448d7d057e39c41938219035200b2090c07d066101360108279024201320eec46b032207620edcd571f8907662358d6102890756094879d09c1073613c83070d6a0e6a0e4c06d0e7d000600081f080fb000403e41bb8002139a0dac0011d7d06ce00084da836300047f741a9800215820d3c0011fe9069600089a283430004723419f8002157a0cec0011e4106660008cb8832f000479e419180021a7a0c5c0011f4906260008fbe82f300046af4177800234ea0a2c0010885050e0008d428277000469540198002006208fc6e90d5d0406370853c81fb088416940f58542063a074cfa11f45039e1218ce1012e00b2070c26d1ccd035e00084510abe10cc14a8fa081ab02fc2a18516814f174413680a681a71fbc1fb40d1896a4302067c001027a11bc7ba8ef300b600dc6c88cb9030a0ca4682806b196503360008ef308aa157c07b8d94816f008418380f081670c1c058c11501e102be241901a814f1e1c5e3406b8002176c22a855f08de00dc65c806b086615fc2cf8ee91ace1b6a045c77b0601022659f857f00d5021e1368bc680ab015476d408589763b0a035c0010bb611bc01c84510c9a3be2034c6470999015623785db19c20adc14782450c3a0bdc34e87250f85013618390a314f100fe000807902f2041433281890c7e02f478f8e17014900a66238c1517c633ac7018b9a802f0d2c0fd9016802b005400b806300062f3200bcc71002b01840338ca517b100461948e748003004400b8591002a33cc000805507e60fbc51b8995036a19bc6f981448023005c2c88015002201540d29037005d005e00b80150022000402a8069009a24944ae803f092606944a9884f07ea25446fd811f0052232a01fc001002e0134492806912ba0054679801100aa10ec2188a3712c61a746a2833b007e22ac4a983f512a229d44aa80b70fce13fc7488ded0de2207c1ce83c1139a36bc3a689090b7a082c465404d80d2005c00a8cf30022015438d82eb010a35144ca803f0cce260c49989ad11760fd419a83a312e629d44c780b7009a021c4db808912363bdc0354089841e183c3d1408787e60fbc30a404d802a33cc38d80550022005c03480851a8a0bac4ca8667117626b449984311c4e00041f983ef142623640ee8cad0b8e34dc48d82fd009a2f42042c2eb002a33cc38480110002015451b89b5126e124c0d28989161221846fd802911b901a600a8cf30022000402a866f132a28dc0d28359005900fe0dd8010805307740ec401780aa19cc4ca801519e60044000825d146d005602a80110e5a005c01f8673014e022c00a802906821bdc03483a5010a0f4c0ce81a10112021c32b860d1b55029e2bb83f30b2228640a281fb0ae102163df8e070f82208c00a83a500520d0400b86f70d0218f430686d680d300fc00a80290682004402a87230dee0bac034808510561d2c1e9819d034222647d68860810b00a400b801100aa)))) (q (q (q (ReplayFast.packedGroup 6 0xa601481111eb62f8c0328cc082234144014c02918f103f626384cb1e5e3932078c3e90a82082a02dc021007900a601484551b2a04346cb8e651eb6327c6608c4700b6305205bccd11986134c66240b399ee342c2698cfe80db12244e94029805201768258b9a809b018c5f44029809a01744ed806d01662e6c225801f17fa09cc020874f1a9200a205accff189a0584863405d97c601342c0805d1736112c05a8063198d02d605a8063192502d62ab8285016a01d4142855700c62f2c661405d973633b4139805d042202d202ec05d1c76104c0e440b599d2210460a40b388ce176c0cc89ab001a003c05980db02da3b32059ce2f104a37a4633882e80db119c06e814119ba38bc11d8f0d001a004c03b806c810f04b410e4075882638ea02ec0dd1c5e0822026c021007a008402e85911ab2104c026405d8042326c5cc8cdf0896155c0e581171826093c40680fc809b34745cc403d9cba32fa010c02108de017401e83ff009901866498cc704be330a026c41907b9008602e803d07fe00846c88f4f02b5008602e806108a201d40ad813d1b2a011c744810d04c60134013830b060a05d4183802101e101d602e8f5b007a018405a826d043e10542ab8b9b08960e3416e8e8080c3017401e80610f6e056c22a804704c601d45e98bd90daa2f9203ac30b0396021c0328cc3088e10542ab8d65060e01d2043cc7b18e2111c7b3406180ba00f47ad821f00c2020c05a80b3168e105404340b583c22e0a059c05d007a087c20a879b010e2dcc03ac4151dca1f1c3e984fd0af23f6c01280271a921f3c3a2826d039604443d6873f044e11dc05a807505520d7c0ac8796810f0a14841812680c3086c092806117a62f945a38557016d01863cd841500c22e740598ca080c33b8c3e787d10f0a1d5c11180611706155c043422398d627745b9415b85de056a0f0cbd300c231aa02ec05d21862f8c11181e12091088e02e8d9117350876291818b8966062a0b5c36302d5075629b81d483c3017401e83ff1e9d075623585db19f21b8436d821d1d0a0af20c5c489004610020b5c267023a40a468c87b2816709bc093405d80ba02cc22a8b631b2e03da059c05d08de35f415080ed031600f41ff81e7044642845fe801f02d607540f080b284472e845c1908f03c9079e5c68c41003e0786225818e831700d402ec03d031601720e4c44b04e6347470d801f024e126461f418b87fe4282036c0dd080a06fc0d9820d1dd50176036803d00ba3d6c5a38be917a62f04139812b031501b602e81e1007a3d6c0e48027045204bc0958b9d17062e841118021060e09b40e5855700da0e240f34229804e306c6048b55004a112c777813103961f1c60b873f00da088e2288228839300f464f826d1eb607541ff8223082a0c1c01080270396155c6b28bc7088a1e6c3c081c9045304dc11942239742203468e41e180ba3d6c0f08bfd05f9078602e8f5b004e00f40ea81e1016608ac139822281672d8461f8557089602ca111c22b082a112c1c682118aae327a0f0ccad00de31320eacc1b18122d54139818b882a049e2ab844b0719017601e812708aa39946ca8d97021a01720bacc93181601bc620405d96c60134013815302ea331c6058c41082a01720bac44702d6105465e8c3f00ba30220b5ccad1836016c62641539942330c60b805b1891049e01e83ff21422e6c00f844b024e2fa45ec8bd31782089420a82790aae283a093c44b00c60bb41738c93198e04ac2ab84150719035e2fe81910f8502de13788408167072c08b40b18c023e847c4408984f20c1c01080b080bb16540378ca080b7099405b404d97a62f0412b802117a62f645e480b3178100f601e8153007a092c6c881d700ba1644026815b08de016c77f8d7d1d8a389c09384d7021e0ccc1ad8353069a1244092814f09da30345298a25147e27a432c871b11fd013601e805d21862f8a01ec03d00ba356420980351eb616440058b48807b017404480d708aa04f47bc804704c6176c22a81791cca033401e8bd3179a2f645f382ad17ca0f3472c8489060e111c02640d78112035c02d846f024e389c0ba8e9701260164076816b18e2324c5c68cc3181633141378df91ade39620b5c08901ae03b484a8b9a81271144260819e80131224183800901250226044803708aa035c23780cf1c5a03dc02d8f751496094c7a5829c81af01745f140898112017406b815b08de35f409382a1052a2d6c0a5816b192631045c680250f36063a0b5c26705d60ba44fe89e104a60f8a0adce7f17b1035e04481f100ba2f6473e80d68113056c044415f982e312406f8cf482b7017401e84551b2e2d8c07b81d5055e2f92044c05d01122f8c2378e270c8a3372044c05d011205bc0ad816f029a17942378e611c4e0a540b58e3502be09cc12a415f89222784500815d85d230320adc79b168e2f4c5e48bc117ca0b543b9830700e2122464340d783e22d1a044c05d01ae2f8a02ec05d0112054e07180e71f21022602e8d9105c901ce0078ec51336080a037c02103960d8c136815300e208a202ec2f31eb60c04179830b08aa011c1318d95021a009c22e85910bb600940448073027205e418283070586330c6388cc50396056c2598e5900ba0adc3f887ed0eb61e143d7806f00a6078412c86fd072d01ce2ed802708aa022402382631b2a) (ReplayFast.packedGroup 6 0x56c05c80c11c4d06ce39e87350dc621620b0c5db0a6214f40d986e102c107b66f18205002604120c3c03b0bb617f40c3813a83cb161423385db1df6193c033822e835f05f41f241ad848a2d640978bb2834302dc5c6419b88ce064a0cbcc571846165468941938bb61afc35c8efb00ce30b20c3c0fb14850416233892d02163cbc033861d06ca0af2052c4670bb6408c0828ff90172045c0528106820b119c0828109125a37dc14f416d88ce045c85341599e5e41741b3413382662cdc38d8b1a82671c54389870d1631049e4c28cfd20ee307a087c1c11536071a07ec9eb14c2297c531842104d22852077ce8f013a27ea04fc9d1024d02761338cd0813720740ad407781fa05e202fc0770126176c233811700be017204cc187013e383417585a312c10136663804d174101de00e80770bb6026404d809d021e00b204cc01d0126176c04c80ef0263119c8618cdd1c7608dc13b840b216e02e2077c01d08ce176c04c90c300ee04cc1b380dd021a020c04981d702a206bc0d68cdd1e8638ec11b8413057a09dc7c18d870152270424380b91b1605b437886f70e7a1ac46768131027603bc70582e305d60b6455e40ef8f36056412e906709c61fa43f68d490f9603bc8088b6082b32b141a78ace8263061c04f8e0d0b460b6448c409f8b46251a04cc01d00ee052c01d8079051624b4079809f0131049e09385f31615049e093838706f62c0a093caf906ea2bf2065caef15e60dec5764099829601e423385db0b0a362c0338098813f01dc0a5803b003a01e4496828b01e6027c049802d048e3cd40ad40b3822e20b4052c36500cd026641690250ce23f92000c5ff0c0210bc000407b81662e8203bc4670bb600742c280a5061e01dc6d78117214e049c03c807b0132193c374861d076606fc5ad80cb005e07dc2058fa10a3e0822093c01d014a119c2ed8077022e429c187858503e2043c66e80cb96b6032a087c1ed03ee0064217860281971a4c09340bd838206fc3988299026101de052801d0bb601dc66e80bc80ef0c3c0f680b903ee03640658603085e01dc0da81e4817b029400e80bd0d260c347d88331043e161c0e940bd803a029418680bd002601dc1988f4d017238f205ec039003a02941868019125a05640f6810e814b119c2ed8093014a0c9408b8193014a176c23381170126017c0ad40a5803a029405e80b8814b080c00981cf014a38e4795419381ba06fc0bec3d91d4a0edc7c141319d4a1872093c149043d045e1e183bf0c3903d607a8193176d03d6098811918c103364f18a2314520dd451040bd80ee379c06c9065018d02c670d82cf1739028e0058ba081270074769801d051e161407a80930296053c01d8079125a02f4051830f061a3bec0d086010162045c7f88f030c9e1ae434e83e71b7e14fc58e8cf2817b0074049814b0076053c03c892d01ea0a3c0668177024d024e07a8093017903d623380ce8127024c00e828f02fa03d4300417d9bc637947d540bd81260494233801d051e1614066856b048625940ff801302be065c198819b017a02fc208849105f2185c0f8836702fa082629e89d519d507c677d8104833738c400e4197803a090c74d415f803a05061218f8e819b00741478243040d024e23380cf003a119c2ed828f0b0a057c06681f101260c347408367032e239c43a886b06e221e46b8872503361c740a041f1803a0a3c0af80a51282407c79540cd803a0a3c233815f1dea03a4843842f1d0200d40ac892d0032060c0c080bd019a084c651906508263b5c0f681491a3a2e820f2c479018d078600781fe83b71b8429b873a832704745b64149832605220e4ca5f0e02298a0c9c5af0b4e299a0bec5db0026003c0ec842b0bee05f420f4175907a2244431886710f216bc0c98aba82c3119c30c840b0a3d057e0098077046a07fc186833118ce38f20acc92d0281033e00e828f019d05061988de7216d049e0ff811b81e6027c01640ed81da2b2c2a28aff06ee2c1208bc079051e421c25b80b082232c7c16885110e1a2c8207bc0f702222c041c18b1a82230e441c58afc81ef2b24571838715a903d6147856b03f6373417f40e981d21802079ceb3203a3912076c3c715f62b2a050c079014202aa067c2b51f060edc17d40cd88ce2d7415a820c812701e401d830f1df63e8c0cb860080cf3cbc82e836880c3176c3ff8e6e80533bec794401d805200d400e8455019e011c07b8263019a327c2378f751f8a0ae401a81db082601846748ea719d9018601a8c931496072c1108060803b2e6c00e8067012600a200ec0ed003a044401440ed993e00742c0802901261e6c079827b01da31fc11281cb0f5a104c6ba40ed8b0211bc0768e2702a233b478e827b01ea057c03a8cbc81eb089407a8e3b08260b4a07ac27b0aae21045fd811b0396356a079c46f17422dcc5ce81e50aae03b4713841316c2054471d80f316a9024e01a8cc0803b00a401a8021197e2e6400e81f1022e008464d8029039611440cf84b10126311466f8035197e09ec2378e2702a2112c7c38817082638ec609401d8042326c0148035197e2e6400e8cdb01ea045e0338c7681eb113c23780ed1afa03d46224111807200d423781111c4d03367e282b9006a033c07b846f1eea033422a803914963a5c5b7829c82232eb416d84510bb63c6c62d82951f51)) (q (ReplayFast.packedGroup 6 0x3e9c2a08d290c9e00340078497015a319c78580d900cd02b600781ff21360d340a3819502ea30cc08c8b7e8157114423385db051e3bd45528d010ad60f9c120858506921f940f08bac80ff13bc4fc407d80fe01f45e18c7c81532a2454386f91509026e660863119d9025e06d8049203e352a02fc05f0e79024e08b86eb0a3d01fe2928c8480fb149c2918c7a805300a438f82c68053297c38d8a40800300746c88467000200742b5807f0126176c0148dcd154a02847a183e500fa06dc06d81bd017215ac02f80310826025c01d816f015d025e6a580ad203d01f600e80a11e860f942b58dcd005a00bc0fc81ef082602e403e814d02de025c6e2886b1b9621c204bc1b50382148429b818b182900a6000801d0ad6017c03f80930052026a02fcd7f1b3a00b2014c01d0ad616142ed90c31e860c5405e80db00be05340d581b9007600a421585fb015200ac0bb80b9015637f202fc0bd01b6007402f81f903de00ac04b8dfd0032120405d808080bf02f400e856b1e860c5423385850bb602fc80f90ab1a9602cc02f40bf8ad6161423385db0bf617e401481c6817b00747a184670ad616142ed802d046e07e40f780bd029a00ec014807d1df605dc2fb833113ae03e408f40bd837e025c08b81b50171026e03f801d0002024c092814f013602f412381f903de025c0d440bd892213b46068a5313d216bc663409b829e007423385db005a091c0fc809702ee02ec06184110366026a05dc1ef08ce15ac2c285db1df602f2056c1f30bf617e416580ac815f41640cb40ad803202bc79440ab8fc23702054c03b2156041204bc491007605bc435887911020b84606407f803a000403f80a9012e07ec01640a980fe0074000809308ce15ac2ed8aa5014203747a180ad02ae04c2050c3e31ca23fca03fc01d0002024c03f81fb03ea00b466e81a50072056a03fc01d000201fc050901f0ad6161423385db0156052c06e80bb0bee02fc6ed81911b16003405440bf803a01fc2ed8585000215ac050901f0156052c66e80bb0bee1ac471d84131b3a0374086855103b61ae405f800d05363ca205fc0a9090e1e6c05f8b9d20ce034a05fc27307f902ee03f85db003a1614000856b0142407c055846702b203b2055c467051601e40f780b3023502860fc81f319ba0a4203fc01d0002119c2b5807f015a037405d80a10bee376c0c88d8b001a02aa050c01d0bb641fc050805e8177176c0f985f905160564052cb5b019901fe00e80010ad6161423385db015a35fc06e80690bf217dc014805e80d31cf4080873680cf128c063405f82b227e2014c03b00510176085816302ce02e2000c467003a017402f80930bb600040a7814d21863d0c01d80670c023e8405281ec80cf017400e805f0002053c7a1869508ce06340a6809304c6019c0fb8de3005a00c40db81b90826049c09989d11fb2102c0e98cec80cf00740a7849108ce430c0a6803b1e8616142ed8067046e07ac09d818704ee01f407d80f900fe19ec6a0811f0c9d019e00e8263029e12440a6803b218606342ed802d00623fe40db81ab0372104c08284c713a2049c0338aa902ba2c5a033c491079e303438d8b2a8003017c00e80010c02019c0c98de280cf000400e809300ba119c2ed8149040a091c00980e902b227e40d783e88003119c00e805f0126176c034819303ee378c18a802d000217fc3238643017610ac0338161020e045c0b48d4b1a5e115a034c01d00ba017c04984670bb6052412380bf02fa17f407f816f02b201a4438887506de21e2034c5fd003a07ac233813b1e52120c034808116de03040d381bf02b503fe00e81eb0bb600ec0bc807d02763ca405c80ff02da40bc0ad417d803a07ac23385db0bfe10ac0e380bd848e01f405c80bd022e041a0a4c467003a017402f80930bb600b41018ff9039e05846c090c31e86352c08b817d038614ec2bd81488327091c1a6802c817f0fa40be887e817b019c35483650e3a0cc2052c5db022e05a40b28fa70e3a37dc30e405d8126007402e80a5046e00ac6fe80bf017a387c02e84670126017c00e80a506ae00ac6fe80bd017e103c2ed81930d7e1ae46bf81db00ce3704254847f1a82045c37183c505421b3c00e84910b0a066c0b78a3d05d6079a0c9c5db0bfe18046fa842f1b8204ea05ecd7502b5029600e805d00be024c0b080db014a387c02490d4814b024c02f805d003a0584052814d037206ac05e86bf0d720792052c01d08ce024c02f805d02c2430c2c280a50d7e064c6bf814982de052402640a58bb63f9c6fa80a50916000439b8dc10dc6115c6a540a58bb617fc2178467218602940e3c16f02b203320b0c125029e058427680110fad05862488c0d14a227a42d38cc6817b3f9c39e873909161b8c36e8ff91f29017623385db00be024c00e805d0d7e1ae4016802f048e08dc2488161218609dc2058209017a071c6fb87251f0508261238de30b0a05340c38fa1040a193c0098484838f1afc2ed80bd038e37dc3918f8282c3176c233805d003a00b4123809302c21c9410583e282c3056c11b824708ce389c7788f4b1a3614f420886171b0901762ed8093003a3f9c2ff8601085e00b40178161218601720c5cceb031633a20d9c1171b0d058600e81eb027608dc12384670bb605840d9820910b21ca4105c3b30c39082600e87390dc6) (ReplayFast.packedGroup 6 0x33cc007801901ba3b1400b400f801e00cc0008ded005211443628049008a092c2e3841708e200ac2fa804d03763be458e81d1207501361258072808b006400bc001002d00a60078019009200a4125809a805300cc0008ded009a171c20b80291bca0114101404d806600046f689d10a7600a46f28203005a15bc0db81d3035a0722024c0190002159c00b40339e863572015c9650c0617742c74017802e013200cc28f00320502014c53b1639003e007900b00023b6c1498cf319820086314803c801f003c04d8cf2801f0a3c007801987aa00aa007ccf3001e1144000802102221c5c3798edf0d4a0f0c376843d065a17fc7eb864b03f207cc00c8cdd0101008601980010051003e6c8800f19e60124131802080930004300801713b201ec13f8cc6807b2e940318bec801f003c7a7402b84860072010c07b0c62068200bc6250c62332a007cd910002003c4018d8d002e0a3c16080211e86274429d83e5065a0ec41da802b03ee032c01e86211a2100f605482d9140500ae0eb802d19ba06dc02480fd1ff2040c4894021801e005c14785630ad607e40fe89d10a763d0c0168cdd07ca06dc4ad83b1144e244c77d8106802f00040078d8d1cda180483f856b1bfe3d0c29d8021048636a400b802b01560f9420883b11b8211e402e8ea2804318042b585630002200c056802d002606dc4ad809703e20ec41ea802101ea03ba010c0b115d5003e0078059004201540f581f7048e08dc29d809f007a0eec0e181c501ba00ac0a6840d0076067202ac00100520a3c160805480b300040078029051e0b040fc805593a214ec0998cd105d21e7a01ec12106cd00a66bb80210e1636fc101856f0d1a1a542088647065212a2010c4271d31003e00086010ad6003c010801700bd008634689d10a7604cc66882c1013a2b5416b8ac0801f18042b18e6d0002239c17f8017001e03b41dc82fa803b025c016400f83de34cc11a81b1082100062ed801d001e159c2f0803d007208e4008805b0002008435f81dd0bfa2dbc19882490326081a010c00f003a159c2f0803d0022000401080550bb6016c05086e10472206c5b7833080431b8401c85db0a6e05c43fa84cb047d0006008800f007a000401085db00d6007402a80390bc2404c033806118ee0fa40f1854300b201a40148ce480d305ec03b40298bb6052c5ad89fd005217f433381d880b3003c00e803d00aa01841f485db0022016c035823920262dbc198805903260d9c0494061807a3c74008405b88de0aec1164011801e00f400080210bb611bc035801d00aa1784809856700b62a9403480610e4a1afc35c87310c9e01fc1f1801106a20d2410385fd033e132423f814b16b606144ea8ce680c3003c00e803d00aa159c03485db08de016c552806b201601fc1f1885906aa14f403e806080ff01a401e846f00fe016a034c00f007a016c00e80550149016e007803d08de01ac00e856700b6092c03480c500fb42fc6be4069801e00f4237806b003a01a4861853d0db602bc39d406980b6003c01e8001004211bc035801d00aa08e401c90130ace092c861807d18ee14fc04c8f830576019c0f18ad50bfa035c0c882031d9203cc0a7812501e1016e00e800f007a11bc2ed806b0472402c05f87ff218601a4345805b066102fe00e800f201600f423782390ace02fc125802d00b608f46be833106b642fa05fc001004202fc0888ce4817f00f4007846f0db602be2dc8c54807b003c00e901300420004057803c80d701ac16240bd889a42c205dc465194502e6135868e811b09b404640b384e20982057c0af001e00746708edb01ce3792057c00f003a404c010800102be00f2055c3e906a200ac08740a5a1860fa204ec2cd041e2aa204cc23d1f4d024e0a580a480ff0f7c78c405b9c4e00e468281b503d600b2019c4190e163604019400f803a3644000800f08323152007c00f0002016a033c26704e62e2a006c4810019017e29d89d101ed003e00e80011e9d00360d884ae80031604000800f0332007402f86c308ce276c6cf86bd0d8a00dc00680390976161432784a11e7e13c4274848d0a2e019c45f899f1bc627e4147815a80cf176c233800f0002017c35e86c5003a161432784a1097606640068f3f09d2024c28b84571a9605cc016405f8002003c0cc803908a2007456d803702b60004228801d15b6003c0cc80391c2a3d0c02f81d503561ef202fc9ab0a6a114400e8adb033238441f2871119e5003e007806708ce00742ed805f154a028202fc00f003a00042c2805f03d234042b581f90fca2a742c1405f803a119c00780671e8606ba007c067015600e401b815b08ce000402f86c5003a161435e864f0156276c6cf86c3087e003c006806708a2176c7a18e1100fe180c04c84ef09d208542428de30946080c05c8daf081625c405780b31a15026638280991a1501fe00086c3003a38444ed8d9f001e17e405681fb013a01fc382409d99a2027417588ea8167237c1e7892306f224e2057c03719a230445c9812b11bd017e05580370072019c0ad8001015e00740f4856b0a72017a057c0ab19e600747088716815b3d0c66e8f0a8157119c00e800108a216142ed8c5b148612fc25e901b0bfd019e233801d0002276c22885850bb60a3c7ad803504863b4c77a8adb0156033c0ac8d0105ee060c2b586bd18b6))) (q (q (ReplayFast.packedGroup 6 0x2e6c6608eb11b2e2d8c64f842b19d21adc2ad801d0166311c1ae850080332e6c6608c79089200540258e8919d2006475a8c47096a425c13a804e803b0d8c05940158002007400a8055003b015c013801d19de30540168c9e803b009c5cd8c150042008c4188f4f19d23b1c086828d04860be415a801d0062011463c84131ed633aa013cc150042013464f8b9b19b204f4013803c804333bc010805300290086014858119de327c60a8b9b195e11240248ceb005a00dc0258b6308a604f401080a70d6633ca024c449009200b60168ce8809304f40248c46805300a402bc00705863302014c02900ab33bc029c0510ab100a602984cf0b02090c0148c7919de12446768c151736048c2aa8023091200dc1468e5b1c621f340648765012a024435b82750a92279c56e402980522e6a029cce9009b0f245cd400d90620032014c28d04863ae401440498972118408a8424808b092c23587db051a0bfc17c842b085a0ac476288fb06a61b846f484d701a9006603c81390032131c763866502120da43218d8b0efe3a4a008c2f905fe0ecc00840099eb60022006c2870019010e1478f0a8083112c4ee902d0ea900fe0198b9b027a3a246238c15011a327a019c03319d100f60378c4680730b24003403397362d8c63c402f80a2001a00ac007002900b61438489025e0032015c32f017615bc6bc82008053090c72f8ed0803b090c00e8e3e804b0cb482b40218a6602143de86e1094a12840c086e7076a1ce200cc03702723de4021842b007d00462a98188801f12d42ea8e8d07f1003635b84470ab63aac00687cf08464262006c4470fde3aaa004c46d007211547ae817f1afa365410b82bf1ce200b410c8142800f33040038009001a003c0008f1d16c60082007c009000e003478e8001001e3644010400f8012001c0068f1d001e0004010400f8012001c0068f1d000211547328d951b2e099c0868153001e18a40124009998233bc317800799820044003801908aa36540868d911b2e39940008b631e3a33a4133800f001201c45a680288013008c1338bc918a230fc1538f390f320ba43b187830011003e5fd8bc1183a111c231800e8033004400380190056307c5b18cfd1a1e1b2c35b812f005e314c25a859500da104c2ad855519563534685402f983e2d8c67e813509223d22015cb6319fa343c356813f18a61b2c35b811d05b20bac1748a1d148e2b644f94019800e00445b18ce9003200ac3bc8759088e30540118cef0d6e311c25a859500e2138c20987ed005e1d8c047402b8a6e04d464e81691f823cbc26540198a6e037409f81c1008600b40b98296802333045cd800700c63c745f1400f8baa0a940688b4c800f001c00784551b2a04345b18d971b2239940088019199633146498c411816382c01e824c80533074012cc51011232a200cccf119d2005e60a8c4700e22d32007cb9b1982412c00b800719e614e422886c309f2007c225800f188d005e67580172096001c3cd801119d233c4259845f004a311c0148c1504fe12cc06f84eb02a217347138427003100a606e8ec51a9e327a012c1651b1e418460a8427086a09fc00cc489025a007c02088410ea615446b68ed8802f001c00b862719d9005e0088cf0800f3304001800717d6006400b40078032001c6758449000600945e6815b027a2f2425c909702aa18b422c8bed0f6e16045f040258892000c032815b027a30cc2298d95021a02e200cc00317c6001c5b182de802f0194640400799de33a40018007002e0064602862d0ea100660038449000633ac1618be1179a17444b44017800e33ac0018be30966118400b830a800f33ac0018be3050212cc224846105b2174405e8eb71d420a243ad80070fd2014c1ca81510032305473c8c468033037460a40178ab6009422485d104fa1e22006c001001a340c00b86291989003e08c827306c6063c02082a10eaa1d3c02b87451a920544075400d806618a400c80170056005c00086f7001e00cc36980190052007c225800c807b419c25c8c48801b32fc22f80390baa09cc01e8137206605943e28ebb002600346058f630256010452d89df1b061d3a01ec2730baa310470584b90232022a015cb63171900a6225846908a2117c01c85d504e600a43a7876720d212c462081451d76177c1b483b91de100a600f844b0082046483d40198066003c00c8035171a330c7ef8cbb088e310460587790051006600786f7006a09cc05b4017806a003e00b800f17ce33140318b9f16c6115466280011a062f9c67a82a702d63274625400f807a18a401e802b002e2d8c37b800f19262f646618447003100f601580170dee0004665800f19522d8c000845519f6111c0e68d97183900ae015862900561b4c00b86f7171a003c649803d08a209bc00082950582188421e8ac2807b005c37b800f19262e34225802b08be330c25986210c5500ae00b8001007a332a00bcf5b002d00a603884de802f2e6c1788ceb0066005c3128be8802f1bdc0078017000200ac01986d308a200a42258625014601d414280b5183604dc260830702560a0c5154033800233c2002c30713ba1fe4002402b8dee003c64f40298d4a1bb46f68e2a802f00a45cf8001174a2e742598b470dee003c5c1879b002d00a66758ce904e6134a00cc4b3002f118c0e585d5055609b4750400f9b22) (ReplayFast.packedGroup 4 0x2c00b8e87193d002e00b8463017a001c02b8231188d001e63c8129000e015c00b8015099e012c60a849110620aac7ad8cef0d6e003413a8c9f051a354455f84130aa6009427280e50346271a003c01119de015c0098d95088a3b1c00b86b7000e201c6b9800a8027005c09c801108c633bc05e8c46800f173c0038c9e80233d6c02b400b81c2327a003c287101d001600b804b2092001c2c8800b082600140088c14800f0aac00f9049000a30546768007193e2d142ac401187321562003cf09134e09bc22585b10f2900162ac8007002e00441108251048633b40028c9e802300440208c9e80230144677844b0036020c1478f8b19e6004471882ab003a004c0e78d4b07aa0bd41df8fdd031e311a00ecf43008500460188ce9010620c414780e3002a006c02584130832021c7718ceb0f9a38c40158765019202440898c4700760042002c44b0aae0a140024017802a33c2004cbe3006a000c00e8b9b1b22002400e8b9b19e2327c7128e8903be04f46758c4705663052004c01d1736364464f8cf1003a2e6c00b8ce908aa330422380470012098c675845f0966424200bcce919823f7c65d8016803b33040039094803331e45cd8ce900ca0f246604015802a00046774015802a00bc2ac8015803200e400a40198586005600a80190892)) (q (ReplayFast.packedGroup 1 0x5c00c803e8017063400380050065001e0028b9b002e118c02b8007001a111c0058f27026a003c623400b801633ba006c00b193e3644677400b8d6e) (ReplayFast.packedGroup 0 0x1401a80070002000a002c00517c5001e0048005800e33a40058007000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27208 : (runProg 6 (evenMask 217) (s27208,get4 s27208 0) p27208).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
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
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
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
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6601 := (m.poolC false [39, 43] [24] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [58] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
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
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h8 h21 h30 h40 h44 h56 h66 h67 h68 h85 h98 h104 h108 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u72 := (R u8 Z353 8)
  have u27 := Z1360
  have u91 := Z1361
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6601 u40 40) u44 44) u104 104) u108 108)
  have u89 := (R (R (R (R Z6602 u40 40) u44 44) u104 104) u108 108)
  have u59 := (R (R (R (R Z6603 u40 40) u44 44) u104 104) u108 108)
  have u123 := (R (R (R (R Z6604 u40 40) u44 44) u104 104) u108 108)
  have u34 := (R (R (R (R (R Z7741 u40 40) u44 44) u98 98) u104 104) u108 108)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have good : Claims4 f s27208 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3784,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z932 u66 66),Z5093,(R Z932 u66 66),(R Z932 u66 66)⟩,⟨Z1773,(R (R Z7194 u40 40) u104 104),Z1773,Z1773⟩,(R Z2801 u120 120)⟩,⟨⟨(R Z455 u89 89),Z4154,(R Z455 u89 89),(R Z455 u89 89)⟩,⟨(R u30 Z1110 30),Z5272,(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨(R u121 Z2106 121),(R (R Z7465 u40 40) u104 104),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R Z3074 u59 59)⟩,⟨⟨Z660,Z4364,Z660,Z660⟩,⟨Z1307,Z5636,Z1307,Z1307⟩,⟨Z2383,(R (R Z7809 u40 40) u104 104),Z2383,Z2383⟩,(R u56 Z3269 56)⟩,⟨⟨Z771,Z4604,Z771,Z771⟩,⟨(R u30 Z1510 30),Z6947,(R u30 Z1510 30),(R u30 Z1510 30)⟩,Z2626,Z3488⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3859,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z989,Z5115,Z989,Z989⟩,⟨(R u37 Z1880 37),(R (R Z7272 u44 44) u108 108),(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u56 Z2861 56)⟩,⟨⟨Z501,Z4200,Z501,Z501⟩,⟨Z1148,Z5357,Z1148,Z1148⟩,⟨Z2207,(R (R Z7540 u40 40) u104 104),Z2207,Z2207⟩,(R u121 Z3137 121)⟩,⟨⟨(R u30 Z683 30),Z4424,(R u30 Z683 30),(R u30 Z683 30)⟩,⟨(R u27 Z1374 27),Z5751,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨Z2435,Z7840,Z2435,Z2435⟩,Z3291⟩,⟨⟨(R u8 Z794 8),Z4668,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨(R u27 Z1558 27),(R (R Z7012 u40 40) u104 104),(R u27 Z1558 27),(R u27 Z1558 27)⟩,Z2656,Z3536⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4054,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨Z1026,Z5141,Z1026,Z1026⟩,⟨(R u101 Z1903 101),(R (R Z7335 u40 40) u104 104),(R u101 Z1903 101),(R u101 Z1903 101)⟩,(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩,⟨⟨(R u91 Z550 91),Z4252,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R Z1197 u85 85),Z5424,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u101 Z2311 101),(R (R (R (R Z7660 u40 40) u44 44) u104 104) u108 108),(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3196⟩,⟨⟨Z710,Z4490,Z710,Z710⟩,⟨(R u27 Z1401 27),Z5872,(R u27 Z1401 27),(R u27 Z1401 27)⟩,(R (R Z2486 u104 104) u108 108),Z3321⟩,⟨⟨(R Z825 u72 72),Z4726,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u91 Z1597 91),(R (R Z7045 u40 40) u104 104),(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2688,Z3616⟩⟩,⟨⟨⟨(R u8 Z355 8),Z4120,(R u8 Z355 8),(R u8 Z355 8)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z5176,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u37 Z1973 37),Z7387,(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u57 Z2954 57)⟩,⟨⟨(R u68 Z605 68),Z4316,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R u56 Z1216 56),Z5487,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2353,(R (R Z7773 u40 40) u104 104),Z2353,Z2353⟩,Z3245⟩,⟨⟨Z739,Z4542,Z739,Z739⟩,⟨(R u30 Z1450 30),(R (R Z6924 u40 40) u104 104),(R u30 Z1450 30),(R u30 Z1450 30)⟩,Z2571,Z3412⟩,⟨⟨Z904,Z5073,Z904,Z904⟩,⟨Z1652,(R (R Z7137 u40 40) u104 104),Z1652,Z1652⟩,(R u101 Z2738 101),Z3668⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3813,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z936,Z5100,Z936,Z936⟩,⟨Z1797,(R (R Z7207 u40 40) u104 104),Z1797,Z1797⟩,(R Z2805 u120 120)⟩,⟨⟨Z475,Z4164,Z475,Z475⟩,⟨Z1114,Z5297,Z1114,Z1114⟩,⟨(R u34 Z2135 34),(R (R Z7471 u44 44) u108 108),(R u34 Z2135 34),(R u34 Z2135 34)⟩,Z3089⟩,⟨⟨Z669,Z4380,Z669,Z669⟩,⟨(R u30 Z1325 30),Z5678,(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨Z2395,(R (R Z7813 u40 40) u104 104),Z2395,Z2395⟩,(R u56 Z3273 56)⟩,⟨⟨Z775,Z4620,Z775,Z775⟩,⟨(R u30 Z1514 30),Z6957,(R u30 Z1514 30),(R u30 Z1514 30)⟩,(R Z2641 u123 123),Z3501⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3863,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1010 u4 4),Z5125,(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨(R u101 Z1890 101),Z7282,(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R u56 Z2868 56)⟩,⟨⟨(R Z509 u66 66),Z4210,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨(R u21 Z1162 21),Z5366,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R (R Z2219 u108 108) u123 123),(R (R Z7544 u40 40) u104 104),(R (R Z2219 u108 108) u123 123),(R (R Z2219 u108 108) u123 123)⟩,(R u121 Z3144 121)⟩,⟨⟨(R u30 Z687 30),Z4440,(R u30 Z687 30),(R u30 Z687 30)⟩,⟨(R u91 Z1381 91),Z5780,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2451,Z7850,Z2451,Z2451⟩,Z3297⟩,⟨⟨Z800,Z4676,Z800,Z800⟩,⟨(R u27 Z1565 27),(R (R Z7016 u44 44) u108 108),(R u27 Z1565 27),(R u27 Z1565 27)⟩,Z2661,Z3572⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4072,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨Z1030,Z5152,Z1030,Z1030⟩,⟨(R u37 (R u34 Z1911 34) 37),(R (R Z7371 u40 40) u104 104),(R u37 (R u34 Z1911 34) 37),(R u37 (R u34 Z1911 34) 37)⟩,(R u121 Z2939 121)⟩,⟨⟨Z565,Z4268,Z565,Z565⟩,⟨Z1201,Z5436,Z1201,Z1201⟩,⟨(R u101 Z2320 101),(R (R Z7664 u40 40) u104 104),(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R Z3207 u94 94)⟩,⟨⟨(R Z720 u94 94),Z4504,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u91 Z1421 91),(R (R Z6894 u44 44) u108 108),(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R u121 Z2523 121),Z3337⟩,⟨⟨Z830,Z4988,Z830,Z830⟩,⟨(R u30 Z1609 30),(R (R Z7060 u40 40) u104 104),(R u30 Z1609 30),(R u30 Z1609 30)⟩,(R Z2698 u120 120),Z3633⟩⟩,⟨⟨⟨(R (R u8 (R Z376 u4 4) 8) u40 40),Z4128,(R (R u8 (R Z376 u4 4) 8) u40 40),(R (R u8 (R Z376 u4 4) 8) u40 40)⟩,⟨(R u21 Z1098 21),Z5181,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u101 Z1997 101),Z7399,(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R u121 Z2974 121)⟩,⟨⟨Z621,Z4324,Z621,Z621⟩,⟨(R u56 (R u8 Z1220 8) 56),Z5496,(R u56 (R u8 Z1220 8) 56),(R u56 (R u8 Z1220 8) 56)⟩,⟨Z2367,(R (R (R (R Z7797 u40 40) u44 44) u104 104) u108 108),Z2367,Z2367⟩,Z3252⟩,⟨⟨Z754,Z4550,Z754,Z754⟩,⟨(R (R (R Z1495 u85 85) u89 89) u94 94),Z6929,(R (R (R Z1495 u85 85) u89 89) u94 94),(R (R (R Z1495 u85 85) u89 89) u94 94)⟩,Z2582,Z3432⟩,⟨⟨Z909,Z5079,Z909,Z909⟩,⟨(R Z1656 u94 94),(R (R Z7148 u40 40) u104 104),(R Z1656 u94 94),(R Z1656 u94 94)⟩,Z2758,Z3742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3826,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z959,Z5106,Z959,Z959⟩,⟨(R Z1817 u67 67),Z7234,(R Z1817 u67 67),(R Z1817 u67 67)⟩,(R u56 Z2815 56)⟩,⟨⟨Z483,Z4178,Z483,Z483⟩,⟨Z1137,Z5328,Z1137,Z1137⟩,⟨(R (R Z2165 u98 98) u108 108),Z7486,(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,(R (R Z3101 u108 108) u123 123)⟩,⟨⟨(R u30 Z674 30),Z4396,(R u30 Z674 30),(R u30 Z674 30)⟩,⟨(R (R Z1354 u89 89) u94 94),Z5699,(R (R Z1354 u89 89) u94 94),(R (R Z1354 u89 89) u94 94)⟩,⟨Z2421,(R (R Z7817 u40 40) u104 104),Z2421,Z2421⟩,Z3277⟩,⟨⟨(R u8 Z782 8),Z4644,(R u8 Z782 8),(R u8 Z782 8)⟩,⟨(R u30 Z1518 30),Z6976,(R u30 Z1518 30),(R u30 Z1518 30)⟩,Z2647,Z3512⟩⟩,⟨⟨⟨(R (R u68 (R (R Z190 u66 66) u67 67) 68) u72 72),Z3875,(R (R u68 (R (R Z190 u66 66) u67 67) 68) u72 72),(R (R u68 (R (R Z190 u66 66) u67 67) 68) u72 72)⟩,⟨(R Z1014 u4 4),Z5129,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨(R u101 Z1894 101),(R (R Z7299 u40 40) u104 104),(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u56 Z2877 56)⟩,⟨⟨(R u27 Z518 27),Z4226,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1181,Z5388,Z1181,Z1181⟩,⟨Z2276,(R (R Z7550 u44 44) u108 108),Z2276,Z2276⟩,Z3158⟩,⟨⟨(R u30 Z691 30),Z4452,(R u30 Z691 30),(R u30 Z691 30)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z5821,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,(R (R Z2461 u40 40) u44 44),Z3306⟩,⟨⟨Z809,Z4688,Z809,Z809⟩,⟨(R u91 Z1580 91),Z7022,(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u56 Z2666 56),Z3579⟩⟩,⟨⟨⟨(R u8 Z310 8),Z4088,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨(R u68 Z1034 68),Z5159,(R u68 Z1034 68),(R u68 Z1034 68)⟩,⟨(R u101 Z1939 101),(R (R Z7375 u40 40) u104 104),(R u101 Z1939 101),(R u101 Z1939 101)⟩,Z2946⟩,⟨⟨(R (R Z589 u4 4) u44 44),Z4288,(R (R Z589 u4 4) u44 44),(R (R Z589 u4 4) u44 44)⟩,⟨(R u8 Z1207 8),Z5452,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z2330,(R (R Z7672 u44 44) u108 108),Z2330,Z2330⟩,Z3211⟩,⟨⟨Z724,Z4516,Z724,Z724⟩,⟨(R u91 Z1425 91),Z6901,(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z2541,Z3375⟩,⟨⟨(R u65 Z866 65),Z5063,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u30 Z1622 30),Z7083,(R u30 Z1622 30),(R u30 Z1622 30)⟩,(R u37 (R u21 Z2710 21) 37),Z3641⟩⟩,⟨⟨⟨(R u1 Z411 1),Z4138,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u21 Z1102 21),Z5190,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R Z2009 u104 104),(R (R Z7426 u40 40) u104 104),(R Z2009 u104 104),(R Z2009 u104 104)⟩,(R u121 Z2978 121)⟩,⟨⟨(R Z643 u5 5),Z4336,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1232,Z5535,Z1232,Z1232⟩,⟨Z2374,(R (R (R (R Z7801 u40 40) u44 44) u104 104) u108 108),Z2374,Z2374⟩,(R Z3260 u123 123)⟩,⟨⟨Z759,Z4578,Z759,Z759⟩,⟨(R u30 Z1502 30),Z6934,(R u30 Z1502 30),(R u30 Z1502 30)⟩,(R Z2591 u98 98),Z3439⟩,⟨⟨Z914,Z5085,Z914,Z914⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z7153 u44 44) u108 108),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,Z2771,Z3747⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z3832,(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨(R u91 Z973 91),Z5110,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R Z7267 u40 40) u104 104),(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,(R Z2853 u120 120)⟩,⟨⟨Z488,Z4188,Z488,Z488⟩,⟨(R Z1144 u85 85),Z5341,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z2188,Z7510,Z2188,Z2188⟩,(R u57 Z3106 57)⟩,⟨⟨(R u30 Z679 30),Z4410,(R u30 Z679 30),(R u30 Z679 30)⟩,⟨(R u27 Z1364 27),Z5735,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2431,(R (R Z7827 u44 44) u108 108),Z2431,Z2431⟩,(R u56 Z3281 56)⟩,⟨⟨(R u8 Z786 8),Z4656,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨(R u30 Z1524 30),(R (R Z7001 u40 40) u104 104),(R u30 Z1524 30),(R u30 Z1524 30)⟩,(R u56 Z2652 56),Z3521⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3884,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1019,Z5136,Z1019,Z1019⟩,⟨(R u101 Z1898 101),Z7303,(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u56 (R Z2884 u40 40) 56)⟩,⟨⟨Z534,Z4236,Z534,Z534⟩,⟨Z1193,Z5405,Z1193,Z1193⟩,⟨(R u37 Z2291 37),Z7563,(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3186⟩,⟨⟨Z702,Z4470,Z702,Z702⟩,⟨(R u27 Z1397 27),Z5851,(R u27 Z1397 27),(R u27 Z1397 27)⟩,Z2477,(R Z3314 u120 120)⟩,⟨⟨Z816,Z4704,Z816,Z816⟩,⟨(R u91 Z1590 91),Z7030,(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2681,Z3603⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u72 72),Z4098,(R (R Z348 u67 67) u72 72),(R (R Z348 u67 67) u72 72)⟩,⟨(R u21 Z1057 21),Z5165,(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R u37 Z1969 37),(R (R Z7382 u44 44) u108 108),(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u57 Z2950 57)⟩,⟨⟨(R u68 Z593 68),Z4304,(R u68 Z593 68),(R u68 Z593 68)⟩,⟨(R u56 (R u8 Z1211 8) 56),Z5467,(R u56 (R u8 Z1211 8) 56),(R u56 (R u8 Z1211 8) 56)⟩,⟨Z2342,(R (R (R (R Z7769 u40 40) u44 44) u104 104) u108 108),Z2342,Z2342⟩,(R Z3234 u59 59)⟩,⟨⟨Z732,Z4528,Z732,Z732⟩,⟨(R u91 Z1429 91),Z6913,(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R u34 Z2558 34),Z3382⟩,⟨⟨Z894,Z5067,Z894,Z894⟩,⟨Z1642,(R (R Z7110 u40 40) u104 104),Z1642,Z1642⟩,(R u37 (R u21 Z2720 21) 37),Z3661⟩⟩,⟨⟨⟨(R u65 Z437 65),Z4146,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u30 Z1106 30),Z5212,(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨(R u121 Z2093 121),(R (R (R (R Z7461 u40 40) u44 44) u104 104) u108 108),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z2982 121)⟩,⟨⟨Z650,Z4352,Z650,Z650⟩,⟨(R (R Z1250 u72 72) u120 120),Z5591,(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨Z2379,(R (R Z7805 u40 40) u104 104),Z2379,Z2379⟩,Z3265⟩,⟨⟨Z764,Z4592,Z764,Z764⟩,⟨(R u30 Z1506 30),Z6942,(R u30 Z1506 30),(R u30 Z1506 30)⟩,Z2604,Z3447⟩,⟨⟨Z922,Z5089,Z922,Z922⟩,⟨(R u34 (R Z1734 u33 33) 34),Z7170,(R u34 (R Z1734 u33 33) 34),(R u34 (R Z1734 u33 33) 34)⟩,Z2797,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3786,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z933 u66 66),Z5095,(R Z933 u66 66),(R Z933 u66 66)⟩,⟨(R Z1786 u33 33),Z7196,(R Z1786 u33 33),(R Z1786 u33 33)⟩,(R Z2802 u120 120)⟩,⟨⟨Z459,Z4156,Z459,Z459⟩,⟨Z1111,Z5283,Z1111,Z1111⟩,⟨(R u121 Z2109 121),(R (R Z7466 u40 40) u104 104),(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R (R Z3075 u44 44) u59 59)⟩,⟨⟨Z665,Z4368,Z665,Z665⟩,⟨(R u30 Z1318 30),Z5656,(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨Z2388,(R (R Z7810 u40 40) u104 104),Z2388,Z2388⟩,Z3270⟩,⟨⟨Z772,Z4612,Z772,Z772⟩,⟨(R u30 Z1511 30),(R (R Z6951 u40 40) u104 104),(R u30 Z1511 30),(R u30 Z1511 30)⟩,Z2627,Z3491⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3860,(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨Z990,Z5116,Z990,Z990⟩,⟨(R u37 Z1885 37),(R (R Z7274 u44 44) u108 108),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u56 Z2863 56)⟩,⟨⟨Z504,Z4204,Z504,Z504⟩,⟨(R u21 Z1151 21),Z5358,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z2211,(R (R Z7541 u40 40) u104 104),Z2211,Z2211⟩,(R u121 Z3138 121)⟩,⟨⟨Z684,Z4426,Z684,Z684⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z5752,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨Z2438,Z7847,Z2438,Z2438⟩,Z3293⟩,⟨⟨(R u8 Z795 8),Z4670,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨(R u27 Z1559 27),(R (R Z7013 u40 40) u104 104),(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R u56 Z2658 56),Z3539⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u72 72),Z4056,(R (R Z294 u66 66) u72 72),(R (R Z294 u66 66) u72 72)⟩,⟨(R u68 Z1027 68),Z5142,(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨(R u101 Z1904 101),Z7337,(R u101 Z1904 101),(R u101 Z1904 101)⟩,(R u121 Z2931 121)⟩,⟨⟨(R u91 Z554 91),Z4256,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R Z1198 u85 85),Z5430,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u101 Z2313 101),(R (R Z7661 u40 40) u104 104),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3198⟩,⟨⟨Z712,Z4492,Z712,Z712⟩,⟨(R u27 Z1402 27),Z6885,(R u27 Z1402 27),(R u27 Z1402 27)⟩,(R (R Z2487 u104 104) u108 108),Z3325⟩,⟨⟨(R Z827 u72 72),Z4728,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u91 Z1598 91),(R (R Z7046 u44 44) u108 108),(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2689,Z3619⟩⟩,⟨⟨⟨(R u8 Z356 8),Z4122,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1095,Z5177,Z1095,Z1095⟩,⟨(R u37 Z1974 37),Z7392,(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u57 Z2955 57)⟩,⟨⟨(R u68 Z608 68),Z4318,(R u68 Z608 68),(R u68 Z608 68)⟩,⟨(R u56 (R u8 Z1217 8) 56),Z5492,(R u56 (R u8 Z1217 8) 56),(R u56 (R u8 Z1217 8) 56)⟩,⟨Z2354,(R (R Z7774 u40 40) u104 104),Z2354,Z2354⟩,Z3246⟩,⟨⟨Z751,Z4544,Z751,Z751⟩,⟨(R u30 (R u21 Z1455 21) 30),Z6926,(R u30 (R u21 Z1455 21) 30),(R u30 (R u21 Z1455 21) 30)⟩,Z2574,Z3415⟩,⟨⟨Z905,Z5074,Z905,Z905⟩,⟨(R Z1653 u94 94),(R (R (R (R Z7145 u40 40) u44 44) u104 104) u108 108),(R Z1653 u94 94),(R Z1653 u94 94)⟩,(R u101 Z2740 101),Z3670⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3816,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨(R u27 Z941 27),Z5101,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1799,(R (R Z7230 u40 40) u104 104),Z1799,Z1799⟩,Z2806⟩,⟨⟨Z478,Z4166,Z478,Z478⟩,⟨(R u30 Z1115 30),Z5315,(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨(R Z2140 u44 44),Z7474,(R Z2140 u44 44),(R Z2140 u44 44)⟩,Z3096⟩,⟨⟨Z670,Z4384,Z670,Z670⟩,⟨(R Z1331 u25 25),Z5691,(R Z1331 u25 25),(R Z1331 u25 25)⟩,⟨Z2401,(R (R Z7814 u40 40) u104 104),Z2401,Z2401⟩,Z3274⟩,⟨⟨Z776,Z4624,Z776,Z776⟩,⟨(R u30 Z1515 30),Z6973,(R u30 Z1515 30),(R u30 Z1515 30)⟩,(R Z2642 u123 123),Z3508⟩⟩,⟨⟨⟨(R u68 Z187 68),Z3864,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨Z1011,Z5126,Z1011,Z1011⟩,⟨(R u101 Z1891 101),Z7286,(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u56 Z2870 56)⟩,⟨⟨(R Z510 u66 66),Z4212,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨(R u21 Z1164 21),Z5376,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R (R Z2220 u108 108) u123 123),(R (R Z7545 u40 40) u104 104),(R (R Z2220 u108 108) u123 123),(R (R Z2220 u108 108) u123 123)⟩,(R u121 Z3149 121)⟩,⟨⟨(R u30 Z688 30),Z4444,(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R u91 Z1387 91),Z5799,(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R (R Z2456 u40 40) u44 44),Z3300⟩,⟨⟨Z804,Z4682,Z804,Z804⟩,⟨(R u27 Z1566 27),(R (R Z7018 u44 44) u108 108),(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2662,Z3574⟩⟩,⟨⟨⟨Z300,Z4076,Z300,Z300⟩,⟨(R u68 Z1031 68),Z5154,(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨(R u37 (R u34 Z1912 34) 37),(R (R Z7372 u40 40) u104 104),(R u37 (R u34 Z1912 34) 37),(R u37 (R u34 Z1912 34) 37)⟩,(R u121 Z2940 121)⟩,⟨⟨Z566,Z4272,Z566,Z566⟩,⟨Z1202,Z5441,Z1202,Z1202⟩,⟨(R u101 Z2322 101),(R (R Z7665 u40 40) u104 104),(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R Z3208 u94 94)⟩,⟨⟨(R Z721 u94 94),Z4506,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u91 Z1422 91),Z6897,(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R u121 Z2529 121),Z3339⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z5057,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u30 Z1618 30),(R (R Z7061 u44 44) u108 108),(R u30 Z1618 30),(R u30 Z1618 30)⟩,(R Z2699 u120 120),Z3635⟩⟩,⟨⟨⟨(R (R u8 (R Z379 u4 4) 8) u40 40),Z4130,(R (R u8 (R Z379 u4 4) 8) u40 40),(R (R u8 (R Z379 u4 4) 8) u40 40)⟩,⟨(R u21 Z1099 21),Z5182,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u101 Z1998 101),(R (R Z7403 u40 40) u104 104),(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u121 Z2975 121)⟩,⟨⟨(R Z639 u5 5),Z4326,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u56 (R u8 Z1221 8) 56),Z5500,(R u56 (R u8 Z1221 8) 56),(R u56 (R u8 Z1221 8) 56)⟩,⟨Z2368,(R (R (R (R Z7798 u40 40) u44 44) u104 104) u108 108),Z2368,Z2368⟩,Z3257⟩,⟨⟨Z755,Z4552,Z755,Z755⟩,⟨(R (R Z1496 u89 89) u94 94),Z6930,(R (R Z1496 u89 89) u94 94),(R (R Z1496 u89 89) u94 94)⟩,Z2585,Z3433⟩,⟨⟨Z910,Z5081,Z910,Z910⟩,⟨Z1657,(R (R Z7149 u40 40) u104 104),Z1657,Z1657⟩,(R u56 Z2764 56),Z3743⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3828,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z964 91),Z5107,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1818,(R (R Z7257 u40 40) u104 104),Z1818,Z1818⟩,Z2824⟩,⟨⟨Z484,Z4180,Z484,Z484⟩,⟨Z1140,Z5329,Z1140,Z1140⟩,⟨(R (R Z2167 u98 98) u108 108),(R (R Z7504 u40 40) u104 104),(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,(R (R Z3102 u108 108) u123 123)⟩,⟨⟨Z676,Z4398,Z676,Z676⟩,⟨(R (R Z1355 u89 89) u94 94),Z5700,(R (R Z1355 u89 89) u94 94),(R (R Z1355 u89 89) u94 94)⟩,⟨Z2427,(R (R Z7819 u44 44) u108 108),Z2427,Z2427⟩,(R u56 Z3278 56)⟩,⟨⟨Z783,Z4648,Z783,Z783⟩,⟨(R u30 Z1519 30),Z6978,(R u30 Z1519 30),(R u30 Z1519 30)⟩,(R u56 Z2648 56),Z3515⟩⟩,⟨⟨⟨(R u68 (R (R Z191 u66 66) u67 67) 68),Z3880,(R u68 (R (R Z191 u66 66) u67 67) 68),(R u68 (R (R Z191 u66 66) u67 67) 68)⟩,⟨(R Z1015 u4 4),Z5131,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨(R u101 Z1895 101),(R (R Z7300 u44 44) u108 108),(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u56 (R Z2880 u40 40) 56)⟩,⟨⟨(R u27 Z522 27),Z4228,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1182,Z5397,Z1182,Z1182⟩,⟨(R u37 Z2278 37),Z7555,(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u30 Z3173 30)⟩,⟨⟨Z698,Z4460,Z698,Z698⟩,⟨Z1394,Z5841,Z1394,Z1394⟩,Z2464,Z3309⟩,⟨⟨Z810,Z4690,Z810,Z810⟩,⟨(R u91 Z1584 91),Z7023,(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2675,Z3598⟩⟩,⟨⟨⟨(R Z326 u5 5),Z4092,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u68 Z1035 68),Z5162,(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨(R u101 Z1940 101),(R (R Z7376 u40 40) u104 104),(R u101 Z1940 101),(R u101 Z1940 101)⟩,(R u57 Z2947 57)⟩,⟨⟨(R (R Z590 u4 4) u44 44),Z4290,(R (R Z590 u4 4) u44 44),(R (R Z590 u4 4) u44 44)⟩,⟨(R u56 Z1208 56),Z5454,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z2339,Z7673,Z2339,Z2339⟩,Z3219⟩,⟨⟨Z726,Z4520,Z726,Z726⟩,⟨(R u91 Z1426 91),Z6902,(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R u34 Z2547 34),Z3376⟩,⟨⟨(R u65 Z872 65),Z5064,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1631,(R (R Z7087 u40 40) u104 104),Z1631,Z1631⟩,(R u37 Z2714 37),Z3642⟩⟩,⟨⟨⟨(R u1 Z424 1),Z4140,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u30 (R u21 Z1103 21) 30),Z5191,(R u30 (R u21 Z1103 21) 30),(R u30 (R u21 Z1103 21) 30)⟩,⟨(R u57 Z2067 57),(R (R Z7427 u44 44) u108 108),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u121 Z2979 121)⟩,⟨⟨Z645,Z4344,Z645,Z645⟩,⟨Z1238,Z5570,Z1238,Z1238⟩,⟨Z2376,(R (R (R (R Z7802 u40 40) u44 44) u104 104) u108 108),Z2376,Z2376⟩,(R Z3262 u123 123)⟩,⟨⟨Z760,Z4580,Z760,Z760⟩,⟨(R u30 Z1503 30),(R (R Z6938 u40 40) u104 104),(R u30 Z1503 30),(R u30 Z1503 30)⟩,(R Z2592 u98 98),Z3441⟩,⟨⟨Z916,Z5086,Z916,Z916⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z7157 u44 44) u108 108),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,Z2778,Z3749⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3835,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u91 Z977 91),Z5112,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1873 37),(R (R Z7268 u40 40) u104 104),(R u37 Z1873 37),(R u37 Z1873 37)⟩,(R Z2855 u120 120)⟩,⟨⟨Z491,Z4192,Z491,Z491⟩,⟨(R (R Z1145 u85 85) u94 94),Z5352,(R (R Z1145 u85 85) u94 94),(R (R Z1145 u85 85) u94 94)⟩,⟨(R (R Z2191 u44 44) u59 59),(R (R Z7531 u40 40) u104 104),(R (R Z2191 u44 44) u59 59),(R (R Z2191 u44 44) u59 59)⟩,(R u57 Z3118 57)⟩,⟨⟨Z680,Z4412,Z680,Z680⟩,⟨(R u27 Z1365 27),Z5736,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2432,(R (R Z7829 u44 44) u108 108),Z2432,Z2432⟩,(R u56 Z3282 56)⟩,⟨⟨Z787,Z4662,Z787,Z787⟩,⟨(R u30 Z1526 30),(R (R (R (R Z7009 u40 40) u44 44) u104 104) u108 108),(R u30 Z1526 30),(R u30 Z1526 30)⟩,(R u56 Z2653 56),Z3522⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3886,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u68 Z1021 68),Z5137,(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨(R u101 Z1899 101),Z7304,(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u56 (R Z2885 u40 40) 56)⟩,⟨⟨(R u91 Z541 91),Z4244,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1194,Z5409,Z1194,Z1194⟩,⟨(R u101 Z2304 101),Z7564,(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3187⟩,⟨⟨Z704,Z4472,Z704,Z704⟩,⟨(R u27 Z1398 27),Z5854,(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R (R Z2482 u104 104) u108 108),(R Z3315 u120 120)⟩,⟨⟨Z819,Z4708,Z819,Z819⟩,⟨(R u91 Z1591 91),Z7032,(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2682,Z3604⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u72 72),Z4104,(R (R Z349 u67 67) u72 72),(R (R Z349 u67 67) u72 72)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z5171,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u37 Z1970 37),Z7383,(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u57 Z2951 57)⟩,⟨⟨(R u68 Z596 68),Z4308,(R u68 Z596 68),(R u68 Z596 68)⟩,⟨Z1212,Z5470,Z1212,Z1212⟩,⟨Z2345,(R (R Z7770 u40 40) u104 104),Z2345,Z2345⟩,(R Z3236 u59 59)⟩,⟨⟨Z733,Z4530,Z733,Z733⟩,⟨(R u91 Z1430 91),Z6917,(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R u34 Z2560 34),Z3384⟩,⟨⟨Z896,Z5070,Z896,Z896⟩,⟨Z1649,(R (R Z7111 u44 44) u108 108),Z1649,Z1649⟩,(R u101 Z2729 101),Z3663⟩⟩,⟨⟨⟨(R u65 Z441 65),Z4148,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1107,Z5214,Z1107,Z1107⟩,⟨(R u121 Z2096 121),(R (R Z7462 u40 40) u104 104),(R u121 Z2096 121),(R u121 Z2096 121)⟩,Z2998⟩,⟨⟨Z651,Z4358,Z651,Z651⟩,⟨(R (R Z1251 u72 72) u120 120),Z5596,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z2380,(R (R Z7806 u40 40) u104 104),Z2380,Z2380⟩,(R u56 Z3266 56)⟩,⟨⟨Z765,Z4594,Z765,Z765⟩,⟨(R u30 Z1507 30),Z6943,(R u30 Z1507 30),(R u30 Z1507 30)⟩,(R Z2616 u59 59),Z3449⟩,⟨⟨Z924,Z5090,Z924,Z924⟩,⟨(R u34 (R Z1735 u33 33) 34),(R (R Z7180 u40 40) u104 104),(R u34 (R Z1735 u33 33) 34),(R u34 (R Z1735 u33 33) 34)⟩,Z2798,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3787,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z934 u66 66),Z5096,(R Z934 u66 66),(R Z934 u66 66)⟩,⟨(R Z1787 u33 33),Z7198,(R Z1787 u33 33),(R Z1787 u33 33)⟩,(R Z2803 u120 120)⟩,⟨⟨Z471,Z4160,Z471,Z471⟩,⟨(R u30 Z1112 30),Z5295,(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨Z2112,(R (R Z7467 u40 40) u104 104),Z2112,Z2112⟩,(R (R Z3076 u44 44) u59 59)⟩,⟨⟨Z666,Z4372,Z666,Z666⟩,⟨(R u30 Z1319 30),Z5661,(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨Z2389,(R (R Z7811 u40 40) u104 104),Z2389,Z2389⟩,Z3271⟩,⟨⟨Z773,Z4614,Z773,Z773⟩,⟨(R u30 Z1512 30),(R (R Z6952 u44 44) u108 108),(R u30 Z1512 30),(R u30 Z1512 30)⟩,Z2632,Z3495⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3861,(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨Z1002,Z5118,Z1002,Z1002⟩,⟨(R u37 (R (R Z1888 u5 5) u33 33) 37),(R (R Z7277 u44 44) u108 108),(R u37 (R (R Z1888 u5 5) u33 33) 37),(R u37 (R (R Z1888 u5 5) u33 33) 37)⟩,(R u56 Z2864 56)⟩,⟨⟨(R Z506 u66 66),Z4206,(R Z506 u66 66),(R Z506 u66 66)⟩,⟨(R u21 Z1152 21),Z5360,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨Z2214,(R (R Z7542 u40 40) u104 104),Z2214,Z2214⟩,(R u121 Z3142 121)⟩,⟨⟨(R u30 Z685 30),Z4428,(R u30 Z685 30),(R u30 Z685 30)⟩,⟨(R u91 Z1379 91),Z5774,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2439,Z7848,Z2439,Z2439⟩,Z3294⟩,⟨⟨Z796,Z4672,Z796,Z796⟩,⟨(R u27 Z1560 27),(R (R Z7014 u40 40) u104 104),(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R u56 Z2659 56),Z3564⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u72 72),Z4060,(R (R Z295 u66 66) u72 72),(R (R Z295 u66 66) u72 72)⟩,⟨Z1028,Z5145,Z1028,Z1028⟩,⟨Z1905,(R (R Z7362 u40 40) u104 104),Z1905,Z1905⟩,(R u121 Z2932 121)⟩,⟨⟨(R u91 Z557 91),Z4260,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1199,Z5431,Z1199,Z1199⟩,⟨(R u101 Z2316 101),(R (R Z7662 u40 40) u104 104),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3201⟩,⟨⟨Z715,Z4496,Z715,Z715⟩,⟨(R u27 Z1403 27),Z6887,(R u27 Z1403 27),(R u27 Z1403 27)⟩,(R u57 Z2490 57),Z3326⟩,⟨⟨(R Z828 u72 72),Z4732,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1603,Z7047,Z1603,Z1603⟩,Z2693,Z3620⟩⟩,⟨⟨⟨(R u8 Z361 8),Z4124,(R u8 Z361 8),(R u8 Z361 8)⟩,⟨(R u21 Z1096 21),Z5178,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R u101 Z1995 101),Z7394,(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u57 Z2956 57)⟩,⟨⟨(R Z614 u108 108),Z4320,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u8 Z1218 8),Z5493,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2355,(R (R Z7775 u40 40) u104 104),Z2355,Z2355⟩,Z3247⟩,⟨⟨Z752,Z4546,Z752,Z752⟩,⟨Z1489,Z6927,Z1489,Z1489⟩,Z2578,Z3417⟩,⟨⟨Z906,Z5076,Z906,Z906⟩,⟨(R Z1654 u94 94),(R (R Z7146 u40 40) u104 104),(R Z1654 u94 94),(R Z1654 u94 94)⟩,Z2753,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3817,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u27 Z945 27),Z5103,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R Z1813 u67 67),(R (R Z7231 u44 44) u108 108),(R Z1813 u67 67),(R Z1813 u67 67)⟩,(R u56 Z2811 56)⟩,⟨⟨Z480,Z4168,Z480,Z480⟩,⟨Z1133,Z5322,Z1133,Z1133⟩,⟨Z2150,Z7475,Z2150,Z2150⟩,(R (R Z3099 u108 108) u123 123)⟩,⟨⟨Z671,Z4388,Z671,Z671⟩,⟨Z1347,Z5693,Z1347,Z1347⟩,⟨Z2414,(R (R Z7815 u40 40) u104 104),Z2414,Z2414⟩,(R u56 Z3275 56)⟩,⟨⟨Z777,Z4628,Z777,Z777⟩,⟨(R u30 Z1516 30),(R (R Z6974 u40 40) u104 104),(R u30 Z1516 30),(R u30 Z1516 30)⟩,(R Z2644 u123 123),Z3509⟩⟩,⟨⟨⟨(R (R u68 (R (R Z188 u66 66) u67 67) 68) u72 72),Z3866,(R (R u68 (R (R Z188 u66 66) u67 67) 68) u72 72),(R (R u68 (R (R Z188 u66 66) u67 67) 68) u72 72)⟩,⟨(R Z1012 u4 4),Z5127,(R Z1012 u4 4),(R Z1012 u4 4)⟩,⟨(R u101 Z1892 101),Z7292,(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u56 Z2872 56)⟩,⟨⟨(R Z511 u66 66),Z4220,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨Z1173,Z5379,Z1173,Z1173⟩,⟨(R (R Z2221 u108 108) u123 123),(R (R Z7548 u44 44) u108 108),(R (R Z2221 u108 108) u123 123),(R (R Z2221 u108 108) u123 123)⟩,(R u121 Z3150 121)⟩,⟨⟨Z689,Z4446,Z689,Z689⟩,⟨(R u91 Z1388 91),Z5805,(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R Z2458 u44 44),Z3302⟩,⟨⟨Z806,Z4684,Z806,Z806⟩,⟨(R u27 Z1571 27),(R (R Z7020 u44 44) u108 108),(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R u56 Z2664 56),Z3575⟩⟩,⟨⟨⟨(R u8 Z308 8),Z4078,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u68 Z1032 68),Z5155,(R u68 Z1032 68),(R u68 Z1032 68)⟩,⟨(R u37 Z1913 37),(R (R Z7373 u40 40) u104 104),(R u37 Z1913 37),(R u37 Z1913 37)⟩,(R u121 Z2942 121)⟩,⟨⟨(R (R Z587 u4 4) u44 44),Z4280,(R (R Z587 u4 4) u44 44),(R (R Z587 u4 4) u44 44)⟩,⟨Z1203,Z5443,Z1203,Z1203⟩,⟨Z2325,(R (R Z7667 u44 44) u108 108),Z2325,Z2325⟩,(R Z3209 u94 94)⟩,⟨⟨(R Z722 u94 94),Z4508,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u91 Z1423 91),Z6898,(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R u121 Z2532 121),Z3341⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z5059,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u30 Z1620 30),(R (R Z7074 u40 40) u104 104),(R u30 Z1620 30),(R u30 Z1620 30)⟩,Z2700,Z3637⟩⟩,⟨⟨⟨Z406,Z4132,Z406,Z406⟩,⟨(R u30 (R u21 Z1100 21) 30),Z5184,(R u30 (R u21 Z1100 21) 30),(R u30 (R u21 Z1100 21) 30)⟩,⟨(R u101 Z1999 101),Z7408,(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u121 Z2976 121)⟩,⟨⟨(R Z640 u5 5),Z4328,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1228,Z5514,Z1228,Z1228⟩,⟨Z2369,(R (R (R (R Z7799 u40 40) u44 44) u104 104) u108 108),Z2369,Z2369⟩,(R Z3258 u123 123)⟩,⟨⟨Z757,Z4568,Z757,Z757⟩,⟨(R (R (R Z1498 u85 85) u89 89) u94 94),Z6931,(R (R (R Z1498 u85 85) u89 89) u94 94),(R (R (R Z1498 u85 85) u89 89) u94 94)⟩,(R Z2588 u98 98),Z3434⟩,⟨⟨Z911,Z5082,Z911,Z911⟩,⟨(R Z1658 u94 94),(R (R Z7150 u40 40) u104 104),(R Z1658 u94 94),(R Z1658 u94 94)⟩,(R u56 Z2766 56),Z3745⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3829,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u91 Z967 91),Z5108,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u34 Z1821 34),(R (R (R (R Z7265 u40 40) u44 44) u104 104) u108 108),(R u34 Z1821 34),(R u34 Z1821 34)⟩,Z2845⟩,⟨⟨Z485,Z4182,Z485,Z485⟩,⟨(R (R Z1142 u85 85) u94 94),Z5333,(R (R Z1142 u85 85) u94 94),(R (R Z1142 u85 85) u94 94)⟩,⟨(R Z2168 u98 98),Z7506,(R Z2168 u98 98),(R Z2168 u98 98)⟩,(R (R Z3103 u108 108) u123 123)⟩,⟨⟨(R u30 Z677 30),Z4400,(R u30 Z677 30),(R u30 Z677 30)⟩,⟨(R (R Z1356 u89 89) u94 94),Z5705,(R (R Z1356 u89 89) u94 94),(R (R Z1356 u89 89) u94 94)⟩,⟨Z2429,(R (R Z7822 u44 44) u108 108),Z2429,Z2429⟩,(R u56 Z3279 56)⟩,⟨⟨Z784,Z4650,Z784,Z784⟩,⟨(R u30 Z1520 30),Z6979,(R u30 Z1520 30),(R u30 Z1520 30)⟩,Z2649,Z3517⟩⟩,⟨⟨⟨(R (R u68 (R Z193 u66 66) 68) u72 72),Z3881,(R (R u68 (R Z193 u66 66) 68) u72 72),(R (R u68 (R Z193 u66 66) 68) u72 72)⟩,⟨Z1016,Z5132,Z1016,Z1016⟩,⟨(R u101 Z1896 101),Z7301,(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u56 Z2881 56)⟩,⟨⟨(R u27 Z528 27),Z4230,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨Z1183,Z5401,Z1183,Z1183⟩,⟨(R u37 Z2285 37),Z7559,(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u30 Z3174 30)⟩,⟨⟨Z699,Z4464,Z699,Z699⟩,⟨(R u27 Z1395 27),Z5845,(R u27 Z1395 27),(R u27 Z1395 27)⟩,Z2465,(R Z3311 u120 120)⟩,⟨⟨Z813,Z4692,Z813,Z813⟩,⟨(R u91 Z1585 91),Z7024,(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2676,Z3601⟩⟩,⟨⟨⟨Z346,Z4094,Z346,Z346⟩,⟨Z1037,Z5163,Z1037,Z1037⟩,⟨(R u101 Z1941 101),(R (R Z7378 u44 44) u108 108),(R u101 Z1941 101),(R u101 Z1941 101)⟩,(R u57 Z2948 57)⟩,⟨⟨(R (R Z591 u4 4) u44 44),Z4292,(R (R Z591 u4 4) u44 44),(R (R Z591 u4 4) u44 44)⟩,⟨(R u8 Z1209 8),Z5457,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z2340,Z7683,Z2340,Z2340⟩,(R Z3232 u59 59)⟩,⟨⟨Z728,Z4524,Z728,Z728⟩,⟨(R u91 Z1427 91),(R (R Z6909 u40 40) u104 104),(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R u34 Z2553 34),Z3378⟩,⟨⟨(R (R Z878 u85 85) u89 89),Z5065,(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,⟨Z1640,Z7091,Z1640,Z1640⟩,(R u37 (R u21 Z2716 21) 37),Z3644⟩⟩,⟨⟨⟨(R Z429 u25 25),Z4142,(R Z429 u25 25),(R Z429 u25 25)⟩,⟨(R u30 (R u21 Z1104 21) 30),Z5192,(R u30 (R u21 Z1104 21) 30),(R u30 (R u21 Z1104 21) 30)⟩,⟨(R u57 Z2070 57),Z7432,(R u57 Z2070 57),(R u57 Z2070 57)⟩,(R u121 Z2980 121)⟩,⟨⟨Z647,Z4346,Z647,Z647⟩,⟨(R Z1248 u72 72),Z5574,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2377,(R (R Z7803 u40 40) u104 104),Z2377,Z2377⟩,(R Z3263 u123 123)⟩,⟨⟨Z761,Z4584,Z761,Z761⟩,⟨(R u30 Z1504 30),(R (R Z6939 u44 44) u108 108),(R u30 Z1504 30),(R u30 Z1504 30)⟩,(R Z2593 u98 98),Z3445⟩,⟨⟨Z918,Z5087,Z918,Z918⟩,⟨(R u34 Z1726 34),Z7167,(R u34 Z1726 34),(R u34 Z1726 34)⟩,Z2788,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3854,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u91 Z980 91),Z5113,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1876 37),(R (R Z7270 u40 40) u104 104),(R u37 Z1876 37),(R u37 Z1876 37)⟩,(R Z2856 u120 120)⟩,⟨⟨Z497,Z4194,Z497,Z497⟩,⟨(R (R Z1146 u85 85) u94 94),Z5354,(R (R Z1146 u85 85) u94 94),(R (R Z1146 u85 85) u94 94)⟩,⟨(R (R Z2193 u44 44) u59 59),Z7537,(R (R Z2193 u44 44) u59 59),(R (R Z2193 u44 44) u59 59)⟩,(R u121 Z3132 121)⟩,⟨⟨(R u30 Z681 30),Z4416,(R u30 Z681 30),(R u30 Z681 30)⟩,⟨(R u27 Z1371 27),Z5737,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2433,(R (R Z7830 u44 44) u108 108),Z2433,Z2433⟩,Z3283⟩,⟨⟨(R u8 Z791 8),Z4664,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨Z1553,(R (R Z7010 u40 40) u104 104),Z1553,Z1553⟩,(R u56 Z2654 56),Z3524⟩⟩,⟨⟨⟨Z247,Z4050,Z247,Z247⟩,⟨Z1022,Z5138,Z1022,Z1022⟩,⟨(R u101 Z1901 101),Z7305,(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u57 Z2915 57)⟩,⟨⟨(R u91 Z544 91),Z4248,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1195 u85 85),Z5420,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u101 Z2307 101),Z7566,(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3192⟩,⟨⟨Z706,Z4480,Z706,Z706⟩,⟨(R u27 Z1399 27),Z5860,(R u27 Z1399 27),(R u27 Z1399 27)⟩,(R (R Z2483 u104 104) u108 108),(R Z3316 u120 120)⟩,⟨⟨Z822,Z4722,Z822,Z822⟩,⟨(R u91 Z1592 91),Z7033,(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2683,Z3613⟩⟩,⟨⟨⟨(R Z350 u72 72),Z4112,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z5172,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u37 Z1971 37),Z7384,(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u57 Z2952 57)⟩,⟨⟨(R u68 Z602 68),Z4312,(R u68 Z602 68),(R u68 Z602 68)⟩,⟨(R u8 Z1213 8),Z5479,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z2348,(R (R Z7771 u40 40) u104 104),Z2348,Z2348⟩,Z3239⟩,⟨⟨Z735,Z4532,Z735,Z735⟩,⟨Z1447,Z6918,Z1447,Z1447⟩,Z2563,Z3395⟩,⟨⟨Z898,Z5071,Z898,Z898⟩,⟨Z1650,Z7112,Z1650,Z1650⟩,(R u101 Z2732 101),Z3665⟩⟩,⟨⟨⟨(R u65 Z443 65),Z4150,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1108,Z5215,Z1108,Z1108⟩,⟨(R u121 Z2100 121),(R (R Z7463 u40 40) u104 104),(R u121 Z2100 121),(R u121 Z2100 121)⟩,Z3052⟩,⟨⟨Z656,Z4360,Z656,Z656⟩,⟨(R (R Z1252 u72 72) u120 120),Z5601,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨Z2381,(R (R Z7807 u40 40) u104 104),Z2381,Z2381⟩,Z3267⟩,⟨⟨Z768,Z4596,Z768,Z768⟩,⟨(R u30 Z1508 30),Z6944,(R u30 Z1508 30),(R u30 Z1508 30)⟩,(R Z2618 u59 59),Z3470⟩,⟨⟨Z927,Z5091,Z927,Z927⟩,⟨(R u34 (R Z1737 u33 33) 34),(R (R Z7181 u44 44) u108 108),(R u34 (R Z1737 u33 33) 34),(R u34 (R Z1737 u33 33) 34)⟩,Z2799,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3810,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z935 u66 66),Z5099,(R Z935 u66 66),(R Z935 u66 66)⟩,⟨(R Z1788 u33 33),Z7199,(R Z1788 u33 33),(R Z1788 u33 33)⟩,Z2804⟩,⟨⟨Z472,Z4162,Z472,Z472⟩,⟨(R u30 Z1113 30),Z5296,(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨Z2117,(R (R Z7469 u44 44) u108 108),Z2117,Z2117⟩,(R (R Z3077 u44 44) u59 59)⟩,⟨⟨Z668,Z4376,Z668,Z668⟩,⟨(R u30 Z1324 30),Z5673,(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨Z2392,(R (R Z7812 u40 40) u104 104),Z2392,Z2392⟩,(R u56 Z3272 56)⟩,⟨⟨Z774,Z4616,Z774,Z774⟩,⟨(R u30 Z1513 30),Z6956,(R u30 Z1513 30),(R u30 Z1513 30)⟩,Z2639,Z3496⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3862,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1004,Z5120,Z1004,Z1004⟩,⟨(R u101 Z1889 101),Z7279,(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R u56 Z2866 56)⟩,⟨⟨(R Z507 u66 66),Z4208,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨Z1158,Z5361,Z1158,Z1158⟩,⟨(R (R Z2217 u108 108) u123 123),(R (R Z7543 u40 40) u104 104),(R (R Z2217 u108 108) u123 123),(R (R Z2217 u108 108) u123 123)⟩,(R u121 Z3143 121)⟩,⟨⟨Z686,Z4436,Z686,Z686⟩,⟨(R u91 Z1380 91),Z5776,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2445,Z7849,Z2445,Z2445⟩,Z3296⟩,⟨⟨(R u8 Z797 8),Z4674,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨(R u27 Z1564 27),(R (R Z7015 u40 40) u104 104),(R u27 Z1564 27),(R u27 Z1564 27)⟩,(R u56 Z2660 56),Z3568⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u72 72),Z4068,(R (R Z296 u66 66) u72 72),(R (R Z296 u66 66) u72 72)⟩,⟨(R u68 Z1029 68),Z5146,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨(R u37 (R u34 Z1910 34) 37),(R (R (R (R Z7370 u40 40) u44 44) u104 104) u108 108),(R u37 (R u34 Z1910 34) 37),(R u37 (R u34 Z1910 34) 37)⟩,(R u121 Z2933 121)⟩,⟨⟨(R Z560 u67 67),Z4264,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R Z1200 u85 85),Z5432,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u101 Z2317 101),(R (R Z7663 u40 40) u104 104),(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R Z3206 u94 94)⟩,⟨⟨(R Z718 u94 94),Z4502,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u27 Z1404 27),(R (R Z6893 u40 40) u104 104),(R u27 Z1404 27),(R u27 Z1404 27)⟩,(R u121 Z2516 121),Z3327⟩,⟨⟨(R Z829 u72 72),Z4957,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1606,Z7053,Z1606,Z1606⟩,(R Z2695 u120 120),Z3632⟩⟩,⟨⟨⟨(R u8 Z367 8),Z4126,(R u8 Z367 8),(R u8 Z367 8)⟩,⟨(R u30 (R u21 Z1097 21) 30),Z5180,(R u30 (R u21 Z1097 21) 30),(R u30 (R u21 Z1097 21) 30)⟩,⟨(R u101 Z1996 101),Z7397,(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u121 Z2973 121)⟩,⟨⟨Z618,Z4322,Z618,Z618⟩,⟨(R u56 Z1219 56),Z5494,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2358,(R (R Z7777 u44 44) u108 108),Z2358,Z2358⟩,Z3251⟩,⟨⟨Z753,Z4548,Z753,Z753⟩,⟨(R (R (R Z1494 u85 85) u89 89) u94 94),Z6928,(R (R (R Z1494 u85 85) u89 89) u94 94),(R (R (R Z1494 u85 85) u89 89) u94 94)⟩,Z2580,Z3425⟩,⟨⟨Z908,Z5077,Z908,Z908⟩,⟨(R Z1655 u94 94),(R (R Z7147 u40 40) u104 104),(R Z1655 u94 94),(R Z1655 u94 94)⟩,(R u56 Z2754 56),Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3823,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u27 Z954 27),Z5105,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R Z1814 u67 67),Z7232,(R Z1814 u67 67),(R Z1814 u67 67)⟩,(R u56 Z2813 56)⟩,⟨⟨Z481,Z4172,Z481,Z481⟩,⟨Z1134,Z5324,Z1134,Z1134⟩,⟨(R (R Z2164 u98 98) u108 108),Z7476,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,(R Z3100 u123 123)⟩,⟨⟨Z672,Z4392,Z672,Z672⟩,⟨Z1353,Z5695,Z1353,Z1353⟩,⟨Z2418,(R (R Z7816 u40 40) u104 104),Z2418,Z2418⟩,Z3276⟩,⟨⟨(R u8 Z779 8),Z4640,(R u8 Z779 8),(R u8 Z779 8)⟩,⟨(R u30 Z1517 30),(R (R Z6975 u44 44) u108 108),(R u30 Z1517 30),(R u30 Z1517 30)⟩,(R Z2646 u123 123),Z3510⟩⟩,⟨⟨⟨(R (R u68 (R (R Z189 u66 66) u67 67) 68) u72 72),Z3868,(R (R u68 (R (R Z189 u66 66) u67 67) 68) u72 72),(R (R u68 (R (R Z189 u66 66) u67 67) 68) u72 72)⟩,⟨(R Z1013 u4 4),Z5128,(R Z1013 u4 4),(R Z1013 u4 4)⟩,⟨(R u101 Z1893 101),Z7295,(R u101 Z1893 101),(R u101 Z1893 101)⟩,(R u56 Z2874 56)⟩,⟨⟨Z512,Z4224,Z512,Z512⟩,⟨Z1180,Z5384,Z1180,Z1180⟩,⟨(R Z2222 u123 123),(R (R Z7549 u44 44) u108 108),(R Z2222 u123 123),(R Z2222 u123 123)⟩,Z3155⟩,⟨⟨(R u30 Z690 30),Z4448,(R u30 Z690 30),(R u30 Z690 30)⟩,⟨(R u91 Z1390 91),Z5814,(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R (R Z2460 u40 40) u44 44),Z3303⟩,⟨⟨Z807,Z4686,Z807,Z807⟩,⟨(R u27 Z1572 27),(R (R Z7021 u44 44) u108 108),(R u27 Z1572 27),(R u27 Z1572 27)⟩,(R u56 Z2665 56),Z3577⟩⟩,⟨⟨⟨(R u8 Z309 8),Z4080,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1033,Z5158,Z1033,Z1033⟩,⟨(R u37 Z1914 37),(R (R Z7374 u40 40) u104 104),(R u37 Z1914 37),(R u37 Z1914 37)⟩,(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩,⟨⟨(R Z588 u44 44),Z4284,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u8 Z1204 8),Z5451,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z2329,(R (R Z7671 u44 44) u108 108),Z2329,Z2329⟩,(R Z3210 u94 94)⟩,⟨⟨(R Z723 u94 94),Z4512,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u91 Z1424 91),Z6900,(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2537,Z3372⟩,⟨⟨(R u65 Z859 65),Z5061,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u30 Z1621 30),(R (R Z7075 u44 44) u108 108),(R u30 Z1621 30),(R u30 Z1621 30)⟩,(R u37 Z2703 37),Z3639⟩⟩,⟨⟨⟨(R u1 Z408 1),Z4136,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u21 Z1101 21),Z5185,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u101 Z2000 101),Z7409,(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u121 Z2977 121)⟩,⟨⟨(R Z642 u5 5),Z4332,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1229,Z5525,Z1229,Z1229⟩,⟨Z2371,(R (R (R (R Z7800 u40 40) u44 44) u104 104) u108 108),Z2371,Z2371⟩,(R Z3259 u123 123)⟩,⟨⟨Z758,Z4572,Z758,Z758⟩,⟨(R u30 Z1501 30),Z6932,(R u30 Z1501 30),(R u30 Z1501 30)⟩,(R Z2590 u98 98),Z3437⟩,⟨⟨Z913,Z5083,Z913,Z913⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z7152 u44 44) u108 108),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,(R u56 Z2768 56),Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3830,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u91 Z971 91),Z5109,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u68 Z1854 68),(R (R Z7266 u40 40) u104 104),(R u68 Z1854 68),(R u68 Z1854 68)⟩,Z2850⟩,⟨⟨Z486,Z4184,Z486,Z486⟩,⟨(R (R Z1143 u85 85) u94 94),Z5334,(R (R Z1143 u85 85) u94 94),(R (R Z1143 u85 85) u94 94)⟩,⟨(R (R Z2169 u98 98) u108 108),Z7509,(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,Z3105⟩,⟨⟨Z678,Z4404,Z678,Z678⟩,⟨(R (R Z1358 u89 89) u94 94),Z5718,(R (R Z1358 u89 89) u94 94),(R (R Z1358 u89 89) u94 94)⟩,⟨Z2430,(R (R Z7826 u44 44) u108 108),Z2430,Z2430⟩,Z3280⟩,⟨⟨(R u8 Z785 8),Z4652,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨(R u30 Z1521 30),Z6980,(R u30 Z1521 30),(R u30 Z1521 30)⟩,Z2651,Z3519⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3883,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u68 Z1018 68),Z5135,(R u68 Z1018 68),(R u68 Z1018 68)⟩,⟨(R u101 Z1897 101),Z7302,(R u101 Z1897 101),(R u101 Z1897 101)⟩,(R u56 (R Z2882 u40 40) 56)⟩,⟨⟨(R u27 Z531 27),Z4232,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1184,Z5403,Z1184,Z1184⟩,⟨(R u37 Z2290 37),Z7562,(R u37 Z2290 37),(R u37 Z2290 37)⟩,(R u30 Z3178 30)⟩,⟨⟨Z701,Z4468,Z701,Z701⟩,⟨(R u27 Z1396 27),Z5850,(R u27 Z1396 27),(R u27 Z1396 27)⟩,Z2471,(R Z3312 u120 120)⟩,⟨⟨Z815,Z4700,Z815,Z815⟩,⟨(R u91 Z1586 91),Z7026,(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2677,Z3602⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u72 72),Z4096,(R (R Z347 u67 67) u72 72),(R (R Z347 u67 67) u72 72)⟩,⟨(R u21 Z1044 21),Z5164,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1958,(R (R Z7379 u44 44) u108 108),Z1958,Z1958⟩,(R u57 Z2949 57)⟩,⟨⟨Z592,Z4296,Z592,Z592⟩,⟨(R u56 Z1210 56),Z5462,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z2341,Z7685,Z2341,Z2341⟩,(R Z3233 u59 59)⟩,⟨⟨Z731,Z4526,Z731,Z731⟩,⟨(R u91 Z1428 91),Z6911,(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R u34 Z2557 34),Z3380⟩,⟨⟨Z883,Z5066,Z883,Z883⟩,⟨Z1641,Z7092,Z1641,Z1641⟩,(R u37 (R u21 Z2719 21) 37),Z3651⟩⟩,⟨⟨⟨(R u65 Z434 65),Z4144,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u21 Z1105 21),Z5194,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u57 Z2080 57),(R (R Z7453 u40 40) u104 104),(R u57 Z2080 57),(R u57 Z2080 57)⟩,(R u121 Z2981 121)⟩,⟨⟨Z648,Z4348,Z648,Z648⟩,⟨(R Z1249 u120 120),Z5587,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z2378,(R (R Z7804 u40 40) u104 104),Z2378,Z2378⟩,Z3264⟩,⟨⟨Z763,Z4588,Z763,Z763⟩,⟨(R u30 Z1505 30),Z6940,(R u30 Z1505 30),(R u30 Z1505 30)⟩,Z2594,Z3446⟩,⟨⟨Z920,Z5088,Z920,Z920⟩,⟨(R u34 (R Z1733 u33 33) 34),Z7168,(R u34 (R Z1733 u33 33) 34),(R u34 (R Z1733 u33 33) 34)⟩,Z2796,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3858,(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨(R Z985 u67 67),Z5114,(R Z985 u67 67),(R Z985 u67 67)⟩,⟨(R u37 Z1879 37),(R (R Z7271 u40 40) u104 104),(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u56 Z2860 56)⟩,⟨⟨Z498,Z4196,Z498,Z498⟩,⟨(R Z1147 u94 94),Z5356,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R (R Z2194 u44 44) u59 59),(R (R (R (R Z7539 u40 40) u44 44) u104 104) u108 108),(R (R Z2194 u44 44) u59 59),(R (R Z2194 u44 44) u59 59)⟩,(R u121 Z3136 121)⟩,⟨⟨Z682,Z4420,Z682,Z682⟩,⟨(R u27 Z1372 27),Z5750,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2434,Z7836,Z2434,Z2434⟩,(R u56 Z3284 56)⟩,⟨⟨(R u8 Z792 8),Z4666,(R u8 Z792 8),(R u8 Z792 8)⟩,⟨(R u27 Z1554 27),(R (R Z7011 u40 40) u104 104),(R u27 Z1554 27),(R u27 Z1554 27)⟩,Z2655,Z3525⟩⟩,⟨⟨⟨(R u8 Z261 8),Z4052,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R u68 Z1025 68),Z5139,(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨(R u101 Z1902 101),(R (R Z7312 u40 40) u104 104),(R u101 Z1902 101),(R u101 Z1902 101)⟩,(R u57 Z2916 57)⟩,⟨⟨(R u91 Z548 91),Z4250,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R Z1196 u85 85),Z5422,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u101 Z2310 101),(R (R Z7652 u40 40) u104 104),(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3195⟩,⟨⟨Z708,Z4488,Z708,Z708⟩,⟨(R u27 Z1400 27),Z5866,(R u27 Z1400 27),(R u27 Z1400 27)⟩,(R Z2485 u104 104),Z3317⟩,⟨⟨(R Z824 u72 72),Z4724,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u91 Z1596 91),Z7037,(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2687,Z3614⟩⟩,⟨⟨⟨(R Z352 u67 67),Z4116,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z5175,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u37 Z1972 37),Z7385,(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u57 Z2953 57)⟩,⟨⟨Z603,Z4314,Z603,Z603⟩,⟨(R u8 Z1215 8),Z5481,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2351,(R (R Z7772 u40 40) u104 104),Z2351,Z2351⟩,Z3240⟩,⟨⟨Z738,Z4536,Z738,Z738⟩,⟨(R u30 (R u21 Z1449 21) 30),Z6920,(R u30 (R u21 Z1449 21) 30),(R u30 (R u21 Z1449 21) 30)⟩,Z2568,Z3403⟩,⟨⟨Z901,Z5072,Z901,Z901⟩,⟨Z1651,Z7116,Z1651,Z1651⟩,(R u101 Z2734 101),Z3666⟩⟩,⟨⟨⟨(R u65 Z450 65),Z4152,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u30 Z1109 30),Z5221,(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨(R u121 Z2102 121),(R (R Z7464 u40 40) u104 104),(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R (R Z3073 u44 44) u59 59)⟩,⟨⟨Z657,Z4362,Z657,Z657⟩,⟨(R (R Z1253 u72 72) u120 120),Z5606,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨Z2382,(R (R Z7808 u40 40) u104 104),Z2382,Z2382⟩,Z3268⟩,⟨⟨Z770,Z4600,Z770,Z770⟩,⟨(R u30 Z1509 30),Z6945,(R u30 Z1509 30),(R u30 Z1509 30)⟩,Z2621,Z3472⟩,⟨⟨(R Z930 u66 66),Z5092,(R Z930 u66 66),(R Z930 u66 66)⟩,⟨Z1765,Z7182,Z1765,Z1765⟩,(R Z2800 u120 120),Z3780⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27208 ok27208)
