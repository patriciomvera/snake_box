import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s32644 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3162395) (lf 155653) (lf 155653)) (node (lf 15369412741) (lf 1117002671837872200) (lf 15369412741) (lf 15369412741)) (node (lf 48933703852103) (lf 9371909869724328706120) (lf 48933703852103) (lf 48933703852103)) (node (lf 7047258153) (lf 5903624713299868942348) (lf 7047258153) (lf 7047258153))) (node (node (lf 5436088335) (lf 3539297) (lf 5436088335) (lf 5436088335)) (node (lf 97318524477583) (lf 6862900449926877265948) (lf 97318524477583) (lf 97318524477583)) (node (lf 14698602707) (lf 1112510063635562508) (lf 14698602707) (lf 14698602707)) (node (lf 7449976937) (lf 8117261024846317568014) (lf 7449976937) (lf 7449976937))) (node (node (lf 828750302635278484) (lf 900805696709787676) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1466535) (lf 9150593952646429409308) (lf 1466535) (lf 1466535)) (node (lf 9224371956933029675162) (lf 1153057310131617900) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 974951) (lf 8560009910810986151962) (lf 974951) (lf 974951))) (node (node (lf 122606352326811) (lf 1135014320024813612) (lf 122606352326811) (lf 122606352326811)) (node (lf 8523358271) (lf 9150485875051465343020) (lf 8523358271) (lf 8523358271)) (node (lf 70925010313297) (lf 140748226822176) (lf 70925010313297) (lf 70925010313297)) (node (lf 141304358756543) (lf 108857020432452) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 1204363) (lf 3359023) (lf 1204363) (lf 1204363)) (node (lf 15503515811) (lf 1135024766928781398) (lf 15503515811) (lf 15503515811)) (node (lf 745539) (lf 9298185950421209350228) (lf 745539) (lf 745539)) (node (lf 128108474212521) (lf 6493974566855176880140) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 46731190542357) (lf 3457393) (lf 46731190542357) (lf 46731190542357)) (node (lf 3288719405) (lf 9297915703657241051164) (lf 3288719405) (lf 3288719405)) (node (lf 1098999269653364884) (lf 135800021516314) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 8657903665) (lf 1044913185855406094) (lf 8657903665) (lf 8657903665))) (node (node (lf 8043492070650799079562) (lf 878294296917508126) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 3825541145) (lf 8264916051025648255006) (lf 3825541145) (lf 3825541145)) (node (lf 139103322218709) (lf 81373390077966) (lf 139103322218709) (lf 139103322218709)) (node (lf 1153058410315284712) (lf 8191345245313766752282) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 8191210140077751713934) (lf 878307492533633076) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 9371810785588751483038) (lf 9150611976940543574062) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1153045214564941984) (lf 15570108484) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 70927023808577) (lf 1153049056546455620) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 4764917767) (lf 3178821) (lf 4764917767) (lf 4764917767)) (node (lf 15637881001) (lf 1135032463510175844) (lf 15637881001) (lf 15637881001)) (node (lf 6241787981) (lf 16577151002) (lf 6241787981) (lf 6241787981)) (node (lf 1126030764565946594) (lf 1044912086343778316) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 6641530511650192507012) (lf 3383707) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 106114751783085) (lf 6862999529118679597084) (lf 106114751783085) (lf 106114751783085)) (node (lf 48934106603593) (lf 12013142084) (lf 48934106603593) (lf 48934106603593)) (node (lf 2056439) (lf 8781695092272004923406) (lf 2056439) (lf 2056439))) (node (node (lf 2214830101) (lf 1144001176099864606) (lf 2214830101) (lf 2214830101)) (node (lf 483355) (lf 8265006128515753967656) (lf 483355) (lf 483355)) (node (lf 52232909938719) (lf 96766955749396) (lf 52232909938719) (lf 52232909938719)) (node (lf 17114816699) (lf 1044923081460154400) (lf 17114816699) (lf 17114816699))) (node (node (lf 106113677910173) (lf 1008908580441292858) (lf 106113677910173) (lf 106113677910173)) (node (lf 1153027620231119008) (lf 7822320309438543102010) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16443580645) (lf 15838576720) (lf 16443580645) (lf 16443580645)) (node (lf 141304358969569) (lf 8781713137456840015942) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 918828892453707914) (lf 3359063) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 3288702989) (lf 7822284261949826400280) (lf 3288702989) (lf 3288702989)) (node (lf 5436465167) (lf 16577790056) (lf 5436465167) (lf 5436465167)) (node (lf 1135037413930401964) (lf 8560289126291302236172) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 14429708439) (lf 1008913529116033048) (lf 14429708439) (lf 14429708439)) (node (lf 11363716797751741530132) (lf 8265042150715703230492) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 66526426767385) (lf 130853897093200) (lf 66526426767385) (lf 66526426767385)) (node (lf 8389566517) (lf 81369766690836) (lf 8389566517) (lf 8389566517))) (node (node (lf 121506840682645) (lf 1135014319756378152) (lf 121506840682645) (lf 121506840682645)) (node (lf 4362510381) (lf 8264952087519248678956) (lf 4362510381) (lf 4362510381)) (node (lf 1144037465621446814) (lf 120956614574106) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 139104664527069) (lf 1062946276330995760) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1859747) (lf 1035935129564659776) (lf 1859747) (lf 1859747)) (node (lf 56630687899719) (lf 8412616123096857378880) (lf 56630687899719) (lf 56630687899719)) (node (lf 9076843046387410583718) (lf 140752387571806) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3178765) (lf 1071984262045827152) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 286739) (lf 3293467) (lf 286739) (lf 286739)) (node (lf 1026919682362589316) (lf 1008922874092453972) (lf 1026919682362589316) (lf 1026919682362589316)) (node (lf 57729796874309) (lf 9298167929425630068808) (lf 57729796874309) (lf 57729796874309)) (node (lf 8121032777) (lf 666609716570521612) (lf 8121032777) (lf 8121032777))) (node (node (lf 5436219405) (lf 3359079) (lf 5436219405) (lf 5436219405)) (node (lf 131403519221903) (lf 8412426952121298173980) (lf 131403519221903) (lf 131403519221903)) (node (lf 1744981) (lf 1112519959240359948) (lf 1744981) (lf 1744981)) (node (lf 8657952873) (lf 8560009904213916385294) (lf 8657952873) (lf 8657952873))) (node (node (lf 32437673631771) (lf 963877533110681628) (lf 32437673631771) (lf 32437673631771)) (node (lf 2023615) (lf 9150611967044938924060) (lf 2023615) (lf 2023615)) (node (lf 53332555767885) (lf 87970325725196) (lf 53332555767885) (lf 53332555767885)) (node (lf 2023655) (lf 8781442897289941483546) (lf 2023655) (lf 2023655))) (node (node (lf 122606352326799) (lf 878307492130979886) (lf 122606352326799) (lf 122606352326799)) (node (lf 8523341871) (lf 9371909854331165917228) (lf 8523341871) (lf 8523341871)) (node (lf 53332287299617) (lf 11811881008) (lf 53332287299617) (lf 53332287299617)) (node (lf 9445881521099734106334) (lf 120952453726276) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1597587) (lf 3473717) (lf 1597587) (lf 1597587)) (node (lf 8486285992611741450374) (lf 1035951072684589152) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1679555) (lf 9298194964217533874272) (lf 1679555) (lf 1679555)) (node (lf 1049465172316979368) (lf 8560009903114404757516) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 83418980840616371656237074) (lf 3375481) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 4362477615) (lf 7379472334386467536924) (lf 4362477615) (lf 4362477615)) (node (lf 103367511432038939215151174) (lf 1071955127940530202) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 13577380159482921549872) (lf 78071231807502) (lf 13577380159482921549872) (lf 13577380159482921549872))) (node (node (lf 1286173) (lf 878304192522305566) (lf 1286173) (lf 1286173)) (node (lf 12416622761) (lf 9298275992726942973982) (lf 12416622761) (lf 12416622761)) (node (lf 139103053717661) (lf 9530015758) (lf 139103053717661) (lf 139103053717661)) (node (lf 1153058410315186360) (lf 9445777885523826507802) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 53328528793625) (lf 1008913530995081268) (lf 53328528793625) (lf 53328528793625)) (node (lf 8657575969) (lf 9297996781644673400884) (lf 8657575969) (lf 8657575969)) (node (lf 15772475619) (lf 13288210502) (lf 15772475619) (lf 15772475619)) (node (lf 8658067577) (lf 1062958370958999622) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 13355901063) (lf 3293509) (lf 13355901063) (lf 13355901063)) (node (lf 7181033507) (lf 1135033563021803622) (lf 7181033507) (lf 7181033507)) (node (lf 7315497029) (lf 16577331248) (lf 7315497029) (lf 7315497029)) (node (lf 7315693613) (lf 76971720179724) (lf 7315693613) (lf 7315693613))) (node (node (lf 7822230220957683957892) (lf 3539327) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 97318457409704) (lf 7084387479601361141788) (lf 97318457409704) (lf 97318457409704)) (node (lf 66526963769431) (lf 135805256138820) (lf 66526963769431) (lf 66526963769431)) (node (lf 2056371) (lf 693635711844433940) (lf 2056371) (lf 2056371))) (node (node (lf 6241394717) (lf 878300894658461736) (lf 6241394717) (lf 6241394717)) (node (lf 1126004372998078618) (lf 8486403086197690269736) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 105785658228184424664121374) (lf 120956211920916) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 2072701) (lf 999887084515426336) (lf 2072701) (lf 2072701))) (node (node (lf 123708011454623) (lf 1035935129162006586) (lf 123708011454623) (lf 123708011454623)) (node (lf 1597507) (lf 9298059835337991585850) (lf 1597507) (lf 1597507)) (node (lf 61029942616135) (lf 14898937944) (lf 61029942616135) (lf 61029942616135)) (node (lf 141304224751809) (lf 127550328864848) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 5301854223) (lf 3178845) (lf 5301854223) (lf 5301854223)) (node (lf 11879686285) (lf 9150485864056349065240) (lf 11879686285) (lf 11879686285)) (node (lf 7449862223) (lf 16577839214) (lf 7449862223) (lf 7449862223)) (node (lf 8523735147) (lf 9445777877827245113356) (lf 8523735147) (lf 8523735147))) (node (node (lf 48930482233367) (lf 1135014318682636312) (lf 48930482233367) (lf 48930482233367)) (node (lf 466983) (lf 9298059818845317169180) (lf 466983) (lf 466983)) (node (lf 6376104027) (lf 120958292295768) (lf 6376104027) (lf 6376104027)) (node (lf 16980582645) (lf 1062930883168305172) (lf 16980582645) (lf 16980582645))) (node (node (lf 990879889489084564) (lf 837764098019508268) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 8389140525) (lf 8264979109117012951084) (lf 8389140525) (lf 8389140525)) (node (lf 53332690051153) (lf 130852219371546) (lf 53332690051153) (lf 53332690051153)) (node (lf 1153060609606910172) (lf 8191246178216592326704) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 12148121763) (lf 1135014321366990912) (lf 12148121763) (lf 12148121763)) (node (lf 127008023060679) (lf 9150593972437638709312) (lf 127008023060679) (lf 127008023060679)) (node (lf 7047274597) (lf 130857722298476) (lf 7047274597) (lf 7047274597)) (node (lf 3326221) (lf 999920069864292440) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1138821) (lf 3424553) (lf 1138821) (lf 1138821)) (node (lf 3154452519) (lf 1035944475614822484) (lf 3154452519) (lf 3154452519)) (node (lf 1646790) (lf 9371972920119112007752) (lf 1646790) (lf 1646790)) (node (lf 136904835916005) (lf 9445399575458545303564) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 10134659219) (lf 3539303) (lf 10134659219) (lf 10134659219)) (node (lf 1071961176731410598) (lf 6420223628153316507676) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 51132995510293) (lf 98415820800014) (lf 51132995510293) (lf 51132995510293)) (node (lf 7449747505) (lf 792711605648752654) (lf 7449747505) (lf 7449747505))) (node (node (lf 10404369013426366930962) (lf 1026927927893983260) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 1515577) (lf 9298194926834138529820) (lf 1515577) (lf 1515577)) (node (lf 68725718556701) (lf 9395896332) (lf 68725718556701) (lf 68725718556701)) (node (lf 113643749955258445950943320) (lf 891797393983979546) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 122606218076303) (lf 1008913530592428078) (lf 122606218076303) (lf 122606218076303)) (node (lf 12953575583) (lf 9150611975841031946284) (lf 12953575583) (lf 12953575583)) (node (lf 106390194929471083827036192) (lf 129754184122416) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 9408965512754617893054) (lf 130849266335812) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1409392645) (lf 3178813) (lf 1409392645) (lf 1409392645)) (node (lf 1333122667527872550) (lf 1135030264486920288) (lf 1333122667527872550) (lf 1333122667527872550)) (node (lf 1794243) (lf 9298276031209849946212) (lf 1794243) (lf 1794243)) (node (lf 7449976939) (lf 792710505600253964) (lf 7449976939) (lf 7449976939))) (node (node (lf 99516339626131) (lf 3473785) (lf 99516339626131) (lf 99516339626131)) (node (lf 3288703017) (lf 9297933718055750565916) (lf 3288703017) (lf 3288703017)) (node (lf 118211661586583) (lf 135800424103968) (lf 118211661586583) (lf 118211661586583)) (node (lf 1007733) (lf 1071934784022380558) (lf 1007733) (lf 1007733))) (node (node (lf 51129505521691) (lf 963877533244899358) (lf 51129505521691) (lf 51129505521691)) (node (lf 12953526425) (lf 9150359772062875484200) (lf 12953526425) (lf 12953526425)) (node (lf 9298167940976811344028) (lf 120955809267726) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 8523833451) (lf 87966299488288) (lf 8523833451) (lf 8523833451))) (node (node (lf 2214830105) (lf 1116999922052169780) (lf 2214830105) (lf 2214830105)) (node (lf 141300197744817) (lf 8265042163909842763828) (lf 141300197744817) (lf 141300197744817)) (node (lf 59930430971973) (lf 127556637229126) (lf 59930430971973) (lf 59930430971973)) (node (lf 8658067521) (lf 1153030364848652358) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1171595) (lf 3227975) (lf 1171595) (lf 1171595)) (node (lf 1342130966965354530) (lf 1144050654123114616) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 7315496973) (lf 16577511494) (lf 7315496973) (lf 7315496973)) (node (lf 139104127639725) (lf 1062926485121794060) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 5838675991) (lf 878297595049787416) (lf 5838675991) (lf 5838675991)) (node (lf 434227) (lf 8412553052910864777244) (lf 434227) (lf 434227)) (node (lf 66526426882073) (lf 1112516664597741638) (lf 66526426882073) (lf 66526426882073)) (node (lf 9224480056518695862450) (lf 8781370836397368541204) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 6241361933) (lf 900827139132686376) (lf 6241361933) (lf 6241361933)) (node (lf 4362559517) (lf 9298167911833444024360) (lf 4362559517) (lf 4362559517)) (node (lf 123710025162911) (lf 130851816718356) (lf 123710025162911) (lf 123710025162911)) (node (lf 8389501021) (lf 9445732852826087604256) (lf 8389501021) (lf 8389501021))) (node (node (lf 123708011454617) (lf 1144021520219095098) (lf 123708011454617) (lf 123708011454617)) (node (lf 1728707) (lf 9298167921729048674362) (lf 1728707) (lf 1728707)) (node (lf 128108608643271) (lf 122060555403356) (lf 128108608643271) (lf 128108608643271)) (node (lf 1157564759124410560) (lf 999920069864292432) (lf 1157564759124410560) (lf 1157564759124410560)))) (node (node (node (lf 86871016292486) (lf 3293533) (lf 86871016292486) (lf 86871016292486)) (node (lf 129754184654988) (lf 9150539907251877609496) (lf 129754184654988) (lf 129754184654988)) (node (lf 663631) (lf 806229005090111500) (lf 663631) (lf 663631)) (node (lf 69826438291503) (lf 6493920524759159963662) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 84628054252200188107210772) (lf 878294296783290396) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 319511) (lf 9150539909450900865052) (lf 319511) (lf 319511)) (node (lf 14832853203) (lf 1112511168515915868) (lf 14832853203) (lf 14832853203)) (node (lf 16980549861) (lf 8560280123490093989908) (lf 16980549861) (lf 16980549861))) (node (node (lf 1302559) (lf 900827139401121836) (lf 1302559) (lf 1302559)) (node (lf 8389042205) (lf 9150449846254446313516) (lf 8389042205) (lf 8389042205)) (node (lf 70925010329689) (lf 108862389141536) (lf 70925010329689) (lf 70925010329689)) (node (lf 70927023726687) (lf 999895880608383024) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 11611218053) (lf 963880284506996808) (lf 11611218053) (lf 11611218053)) (node (lf 1035945575462789314) (lf 9372062987713613070400) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 8121032807) (lf 6493893502061884063756) (lf 8121032807) (lf 8121032807)) (node (lf 3227925) (lf 8781650099156684619868) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 1138823) (lf 3195179) (lf 1138823) (lf 1138823)) (node (lf 11745435815) (lf 1144030866671910996) (lf 11745435815) (lf 11745435815)) (node (lf 1900745) (lf 8265105231896812109908) (lf 1900745) (lf 1900745)) (node (lf 136904835915945) (lf 8117261023746805940236) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 14161240211) (lf 3309933) (lf 14161240211) (lf 14161240211)) (node (lf 1071961176664227982) (lf 8264898035527627112476) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 134155184283858) (lf 990890334245060628) (lf 134155184283858) (lf 134155184283858)) (node (lf 8657936465) (lf 8707655914397899292686) (lf 8657936465) (lf 8657936465))) (node (node (lf 120407194837147) (lf 1134992877333479452) (lf 120407194837147) (lf 120407194837147)) (node (lf 8120639541) (lf 9372080982320913285148) (lf 8120639541) (lf 8120639541)) (node (lf 105181121517887267174711324) (lf 127552744914956) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 113643749955258445145505848) (lf 1062934181703188506) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 8191075032088930599054) (lf 1116999921649516590) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 17114325179) (lf 9372080991117006307372) (lf 17114325179) (lf 17114325179)) (node (lf 141302345490593) (lf 655428) (lf 141302345490593) (lf 141302345490593)) (node (lf 70927023841377) (lf 1044956066809086020) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 1155205) (lf 3375425) (lf 1155205) (lf 1155205)) (node (lf 15637749927) (lf 1035953271707844708) (lf 15637749927) (lf 15637749927)) (node (lf 1925259) (lf 12013649934) (lf 1925259) (lf 1925259)) (node (lf 15906726115) (lf 8707655913298387664908) (lf 15906726115) (lf 15906726115))) (node (node (lf 117108525703317) (lf 3219847) (lf 117108525703317) (lf 117108525703317)) (node (lf 4362477609) (lf 8412499009715336232988) (lf 4362477609) (lf 4362477609)) (node (lf 1108003719927611542) (lf 135801497747504) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2056437) (lf 1044913185855569934) (lf 2056437) (lf 2056437))) (node (node (lf 1946378253) (lf 1026927928028200990) (lf 1946378253) (lf 1946378253)) (node (lf 16711622809) (lf 8264979106917989695528) (lf 16711622809) (lf 16711622809)) (node (lf 1826911) (lf 130851414065166) (lf 1826911) (lf 1826911)) (node (lf 16980599003) (lf 891800693055733792) (lf 16980599003) (lf 16980599003))) (node (node (lf 6509830169) (lf 900822189384204346) (lf 6509830169) (lf 6509830169)) (node (lf 141300197695649) (lf 9371954894725486215220) (lf 141300197695649) (lf 141300197695649)) (node (lf 15638241507) (lf 720976) (lf 15638241507) (lf 15638241507)) (node (lf 8657838145) (lf 8781650087062056714310) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 9887797121271134789636) (lf 3260747) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 7315267629) (lf 7822122132363240767512) (lf 7315267629) (lf 7315267629)) (node (lf 129757137707148) (lf 2023504) (lf 129757137707148) (lf 129757137707148)) (node (lf 139104127393965) (lf 8191345237617185357836) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10268893319) (lf 900803497686532120) (lf 10268893319) (lf 10268893319)) (node (lf 1466531) (lf 9371783744745506291740) (lf 1466531) (lf 1466531)) (node (lf 66526426865689) (lf 122057803939920) (lf 66526426865689) (lf 66526426865689)) (node (lf 8121131093) (lf 8117360107336654782484) (lf 8121131093) (lf 8121131093))) (node (node (lf 86322065875085) (lf 1026913083346157608) (lf 86322065875085) (lf 86322065875085)) (node (lf 8389091381) (lf 8264925065921484406828) (lf 8389091381) (lf 8389091381)) (node (lf 140202699579551) (lf 10335322138) (lf 140202699579551) (lf 140202699579551)) (node (lf 139105067180253) (lf 96762929381424) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1008911880453079192) (lf 963877535526600768) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 97926090784102505085681668) (lf 9298276008120105762874) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 131407143526599) (lf 140752253354076) (lf 131407143526599) (lf 131407143526599)) (node (lf 3318163) (lf 1044957166320730192) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2214715405) (lf 3277151) (lf 2214715405) (lf 2214715405)) (node (lf 3288719375) (lf 9150593950447406153752) (lf 3288719375) (lf 3288719375)) (node (lf 794705) (lf 1112485874379390988) (lf 794705) (lf 794705)) (node (lf 131407344877742) (lf 8707529813608332689422) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 88520954929301) (lf 878300893853155356) (lf 88520954929301) (lf 88520954929301)) (node (lf 1515687) (lf 9150548916650155622428) (lf 1515687) (lf 1515687)) (node (lf 16846151899) (lf 1112518865902731368) (lf 16846151899) (lf 16846151899)) (node (lf 16443547829) (lf 720660608143589402) (lf 16443547829) (lf 16443547829))) (node (node (lf 52228882915343) (lf 1026927928967725100) (lf 52228882915343) (lf 52228882915343)) (node (lf 1564735) (lf 7896107278036934131756) (lf 1564735) (lf 1564735)) (node (lf 70925010329633) (lf 122056528871456) (lf 70925010329633) (lf 70925010329633)) (node (lf 141304358985967) (lf 990888681219489840) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 15369314437) (lf 1026930679290298440) (lf 15369314437) (lf 15369314437)) (node (lf 1646665) (lf 9298113886230101524552) (lf 1646665) (lf 1646665)) (node (lf 66527500754985) (lf 8117206980551277395980) (lf 66527500754985) (lf 66527500754985)) (lf 3408153))))) (node (node (node (node (node (lf 286725) (lf 3195163) (lf 286725) (lf 286725)) (node (lf 810742502202294404) (lf 1135017070347386952) (lf 810742502202294404) (lf 810742502202294404)) (node (lf 57729796874311) (lf 8412724213885960978504) (lf 57729796874311) (lf 57729796874311)) (node (lf 66527500738633) (lf 6493920523659648335884) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 5436219407) (lf 3375461) (lf 5436219407) (lf 5436219407)) (node (lf 131403519221927) (lf 7822131141761518780444) (lf 131403519221927) (lf 131403519221927)) (node (lf 14430134419) (lf 1112511163147206668) (lf 14430134419) (lf 14430134419)) (node (lf 8657952877) (lf 6493974567954688507918) (lf 8657952877) (lf 8657952877))) (node (node (lf 101165338640532) (lf 900827138327379996) (lf 101165338640532) (lf 101165338640532)) (node (lf 1466519) (lf 9298167905236374257692) (lf 1466519) (lf 1466519)) (node (lf 1810525) (lf 78074720927756) (lf 1810525) (lf 1810525)) (node (lf 974935) (lf 792718201376342042) (lf 974935) (lf 974935))) (node (node (lf 88521357582479) (lf 1144021519279570988) (lf 88521357582479) (lf 88521357582479)) (node (lf 4228341807) (lf 9371846803936382615596) (lf 4228341807) (lf 4228341807)) (node (lf 53332555735073) (lf 11811717168) (lf 53332555735073) (lf 53332555735073)) (node (lf 140204578824415) (lf 1044943972181000260) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 1335435) (lf 3440943) (lf 1335435) (lf 1335435)) (node (lf 11745419399) (lf 1144031966183538774) (lf 11745419399) (lf 11745419399)) (node (lf 876611) (lf 9298276022413756923988) (lf 876611) (lf 876611)) (node (lf 136904835670185) (lf 720652911562194956) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 46732801155093) (lf 3482023) (lf 46732801155093) (lf 46732801155093)) (node (lf 35737416622121) (lf 6641602571436743295004) (lf 35737416622121) (lf 35737416622121)) (node (lf 134155184283796) (lf 1112510064575086618) (lf 134155184283796) (lf 134155184283796)) (node (lf 7047094321) (lf 891790796914212878) (lf 7047094321) (lf 7047094321))) (node (node (lf 8043618172539944263818) (lf 878297595452440606) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 8120639529) (lf 9371720695450234617886) (lf 8120639529) (lf 8120639529)) (node (lf 123709890928797) (lf 84671925010446) (lf 123709890928797) (lf 123709890928797)) (node (lf 9445854497302812360888) (lf 8560280126788628873242) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1318945) (lf 900827139937992756) (lf 1318945) (lf 1318945)) (node (lf 1581121) (lf 7084387492795500675124) (lf 1581121) (lf 1581121)) (node (lf 140752589668512) (lf 15838576708) (lf 140752589668512) (lf 140752589668512)) (node (lf 8658083937) (lf 1071986461069115460) (lf 8658083937) (lf 8658083937)))) (node (node (node (lf 10134610055) (lf 3195205) (lf 10134610055) (lf 10134610055)) (node (lf 128105521225897) (lf 1144039659006836836) (lf 128105521225897) (lf 128105521225897)) (node (lf 7315529805) (lf 12013797408) (lf 7315529805) (lf 7315529805)) (node (lf 1941613) (lf 891789697402585100) (lf 1941613) (lf 1941613))) (node (node (lf 7822122132367603810436) (lf 3408255) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 106114751783081) (lf 7084360458003596869660) (lf 106114751783081) (lf 106114751783081)) (node (lf 66526426882133) (lf 16576544836) (lf 66526426882133) (lf 66526426882133)) (node (lf 2023603) (lf 9445777878926756741134) (lf 2023603) (lf 2023603))) (node (node (lf 51129505521685) (lf 1144021518340046878) (lf 51129505521685) (lf 51129505521685)) (node (lf 138001528610971) (lf 7822320299542938452008) (lf 138001528610971) (lf 138001528610971)) (node (lf 69825364418591) (lf 9932668948) (lf 69825364418591) (lf 69825364418591)) (node (lf 16846250171) (lf 1062937480238071840) (lf 16846250171) (lf 16846250171))) (node (node (lf 123705863954589) (lf 1008913531397734458) (lf 123705863954589) (lf 123705863954589)) (node (lf 1153027620231053472) (lf 7896107285733515526202) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 16443613413) (lf 15972810832) (lf 16443613413) (lf 16443613413)) (node (lf 141304358969537) (lf 9445795924111591833670) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 7527046286980775231620) (lf 3408215) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 7315267629) (lf 7822320290746845429784) (lf 7315267629) (lf 7315267629)) (node (lf 6375989319) (lf 15839158380) (lf 6375989319) (lf 6375989319)) (node (lf 1135037413527748780) (lf 9445732841830971326476) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 14429642887) (lf 1026904287253135384) (lf 14429642887) (lf 14429642887)) (node (lf 12416622741) (lf 8412616103305648078876) (lf 12416622741) (lf 12416622741)) (node (lf 103972048137830297584173128) (lf 135805658841168) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 7852564565) (lf 990873288056635412) (lf 7852564565) (lf 7852564565))) (node (node (lf 121506840682637) (lf 1144021519011135528) (lf 121506840682637) (lf 121506840682637)) (node (lf 4362510365) (lf 9297969755648862617644) (lf 4362510365) (lf 4362510365)) (node (lf 1144036915530088606) (lf 122056126218266) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 9445872513900345131228) (lf 1071953475719954480) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 11611218083) (lf 1116998270033264704) (lf 11611218083) (lf 11611218083)) (node (lf 98531217821735768226848834) (lf 9150485886046581620800) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 9076870068535266164902) (lf 129757942218856) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3244301) (lf 1153049056546455632) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 548883) (lf 3326235) (lf 548883) (lf 548883)) (node (lf 1026919682631024772) (lf 1008922877850550356) (lf 1026919682631024772) (lf 1026919682631024772)) (node (lf 57730333745221) (lf 9371954905720602493000) (lf 57730333745221) (lf 57730333745221)) (node (lf 8121032745) (lf 8117234002149041668108) (lf 8121032745) (lf 8121032745))) (node (node (lf 5436219425) (lf 3408231) (lf 5436219425) (lf 5436219425)) (node (lf 131403384938639) (lf 9150296715071022415900) (lf 131403384938639) (lf 131403384938639)) (node (lf 51133264076869) (lf 1153057303689166860) (lf 51133264076869) (lf 51133264076869)) (node (lf 7449944145) (lf 792711604306575374) (lf 7449944145) (lf 7449944145))) (node (node (lf 10404224882845128286226) (lf 1008892087766876188) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1368215) (lf 9298185919634883772444) (lf 1368215) (lf 1368215)) (node (lf 68725987057749) (lf 96766418878476) (lf 68725987057749) (lf 68725987057749)) (node (lf 2023639) (lf 84667764604954) (lf 2023639) (lf 2023639))) (node (node (lf 122608365609119) (lf 900827139535339566) (lf 122608365609119) (lf 122608365609119)) (node (lf 8523341855) (lf 9298167914032467279916) (lf 8523341855) (lf 8523341855)) (node (lf 70925010214945) (lf 120958090969136) (lf 70925010214945) (lf 70925010214945)) (node (lf 9445881521099734106302) (lf 122052099571780) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1597603) (lf 3359031) (lf 1597603) (lf 1597603)) (node (lf 1384489) (lf 1117015862219309152) (lf 1384489) (lf 1384489)) (node (lf 1794253) (lf 9298276029010826690656) (lf 1794253) (lf 1794253)) (node (lf 1117020816129196200) (lf 8781370831999322030092) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 83418980840616371454885892) (lf 3408249) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 4362477615) (lf 7822194192156302082076) (lf 4362477615) (lf 4362477615)) (node (lf 103367511432038939215151126) (lf 1112519960179884058) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 13577299093589848621104) (lf 999877188910710798) (lf 13577299093589848621104) (lf 13577299093589848621104))) (node (node (lf 18143888236565) (lf 878307491057238046) (lf 18143888236565) (lf 18143888236565)) (node (lf 12416622745) (lf 6862963506918730334248) (lf 12416622745) (lf 12416622745)) (node (lf 139103053652125) (lf 108861181181966) (lf 139103053652125) (lf 139103053652125)) (node (lf 2056315) (lf 792721500716531744) (lf 2056315) (lf 2056315))) (node (node (lf 4362346527) (lf 1026919680415924276) (lf 4362346527) (lf 4362346527)) (node (lf 70922862469153) (lf 8265006135112823734324) (lf 70922862469153) (lf 70922862469153)) (node (lf 15504007331) (lf 13288276038) (lf 15504007331) (lf 15504007331)) (node (lf 70926889590881) (lf 1071965570347958342) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 13356032135) (lf 3342661) (lf 13356032135) (lf 13356032135)) (node (lf 1342104577880981538) (lf 1144040762276560998) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 5167947789) (lf 1466436) (lf 5167947789) (lf 5167947789)) (node (lf 8389500973) (lf 990868890010124300) (lf 8389500973) (lf 8389500973))) (node (node (lf 7822230220957885309060) (lf 878287699444989976) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 105564995961004) (lf 7379535384781250838556) (lf 105564995961004) (lf 105564995961004)) (node (lf 53332287348761) (lf 135805524607044) (lf 53332287348761) (lf 53332287348761)) (node (lf 1859795) (lf 8117261028144852451348) (lf 1859795) (lf 1859795))) (node (node (lf 1946329101) (lf 878304193193394216) (lf 1946329101) (lf 1946329101)) (node (lf 137451504287898) (lf 9150485872852442087464) (lf 137451504287898) (lf 137451504287898)) (node (lf 123710025195735) (lf 122055723565076) (lf 123710025195735) (lf 123710025195735)) (node (lf 70926889492573) (lf 8191345248612301635616) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 106113677893785) (lf 1116999922454822970) (lf 106113677893785) (lf 106113677893785)) (node (lf 565315) (lf 9371846811632964010042) (lf 565315) (lf 565315)) (node (lf 108203214782563847118798886) (lf 15570108504) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 141304224555201) (lf 129749620555856) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 5301985295) (lf 3195229) (lf 5301985295) (lf 5301985295)) (node (lf 15906250925) (lf 9371846792941266337816) (lf 15906250925) (lf 15906250925)) (node (lf 6375989263) (lf 17181335680) (lf 6375989263) (lf 6375989263)) (node (lf 8523735143) (lf 9445795892225754628108) (lf 8523735143) (lf 8523735143))) (node (node (lf 48930482233365) (lf 1144021517937393688) (lf 48930482233365) (lf 48930482233365)) (node (lf 466967) (lf 9371846795140289593372) (lf 466967) (lf 466967)) (node (lf 6241869851) (lf 135804584968280) (lf 6241869851) (lf 6241869851)) (node (lf 16712114405) (lf 1071938082557263892) (lf 16712114405) (lf 16712114405))) (node (node (lf 990879889489084556) (lf 878304193461829676) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 8389140509) (lf 9297996777246626889772) (lf 8389140509) (lf 8389140509)) (node (lf 70925010329693) (lf 140747824168986) (lf 70925010329693) (lf 70925010329693)) (node (lf 1139548161054703836) (lf 8560181059691454447664) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 15369347235) (lf 1144021520621748288) (lf 15369347235) (lf 15369347235)) (node (lf 118210990497927) (lf 9298167925027583557696) (lf 118210990497927) (lf 118210990497927)) (node (lf 66527500755045) (lf 140753327095916) (lf 66527500755045) (lf 66527500755045)) (node (lf 3162383) (lf 1062970465587003480) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1204357) (lf 3457321) (lf 1204357) (lf 1204357)) (node (lf 6912548903) (lf 1117009268907638868) (lf 6912548903) (lf 6912548903)) (node (lf 15570903238) (lf 9150620998433449492552) (lf 15570903238) (lf 15570903238)) (node (lf 128108608659657) (lf 5903651734897633214476) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 10403094675) (lf 3178861) (lf 10403094675) (lf 10403094675)) (node (lf 1071953480082833550) (lf 6862945485923151052828) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 102762974726248130400632852) (lf 135799216144398) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8657936489) (lf 8117360104038119899150) (lf 8657936489) (lf 8657936489))) (node (node (lf 10404369013426501148690) (lf 1035935127148740636) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 4362543157) (lf 9371981903129110954012) (lf 4362543157) (lf 4362543157)) (node (lf 105181121531399715726983244) (lf 9395961868) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 113643749955258445950943288) (lf 84668301574170) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 122606218043535) (lf 1026916381881040942) (lf 122606218043535) (lf 122606218043535)) (node (lf 17114341567) (lf 9150620983040286703660) (lf 17114341567) (lf 17114341567)) (node (lf 106390194929469984315408416) (lf 130853695766576) (lf 106390194929469984315408416) (lf 106390194929469984315408416)) (node (lf 2105473) (lf 140746078945348) (lf 2105473) (lf 2105473)))) (node (node (node (lf 4630618117) (lf 3195197) (lf 4630618117) (lf 4630618117)) (node (lf 10920940896786848227366) (lf 1144037459983581280) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 1925315) (lf 9372081032898448162936) (lf 1925315) (lf 1925315)) (node (lf 893035) (lf 792710506137124876) (lf 893035) (lf 893035))) (node (node (lf 117108525670547) (lf 3506553) (lf 117108525670547) (lf 117108525670547)) (node (lf 4362477613) (lf 6862972507520915324956) (lf 4362477613) (lf 4362477613)) (node (lf 122609976533143) (lf 1112510064977739808) (lf 122609976533143) (lf 122609976533143)) (node (lf 958563) (lf 1152999578523009038) (lf 958563) (lf 958563))) (node (node (lf 15944730714125) (lf 1008893187278503966) (lf 15944730714125) (lf 15944730714125)) (node (lf 16711688377) (lf 6862972514117985091624) (lf 16711688377) (lf 16711688377)) (node (lf 9298167940976811278492) (lf 122055320911886) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 8523833403) (lf 999887084515262496) (lf 8523833403) (lf 8523833403))) (node (node (lf 4362346525) (lf 1135014320561684532) (lf 4362346525) (lf 4362346525)) (node (lf 141300197744801) (lf 9298059832039456702516) (lf 141300197744801) (lf 141300197744801)) (node (lf 107598678076773038304280644) (lf 129755660517446) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 8658034785) (lf 8560280150977884684358) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1269899) (lf 3260743) (lf 1269899) (lf 1269899)) (node (lf 1417261) (lf 1144050657881211000) (lf 1417261) (lf 1417261)) (node (lf 15906611405) (lf 655411) (lf 15906611405) (lf 15906611405)) (node (lf 139104127590605) (lf 1071933684510752780) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 5838725143) (lf 878300893584719896) (lf 5838725143) (lf 5838725143)) (node (lf 483379) (lf 8486340029205837201436) (lf 483379) (lf 483379)) (node (lf 53332287332425) (lf 1153057307581481030) (lf 53332287332425) (lf 53332287332425)) (node (lf 2007157) (lf 792714902841458708) (lf 2007157) (lf 2007157))) (node (node (lf 88521223397525) (lf 954870334661230632) (lf 88521223397525) (lf 88521223397525)) (node (lf 8389140539) (lf 8486529186987256873000) (lf 8389140539) (lf 8389140539)) (node (lf 140202833862815) (lf 140747421515796) (lf 140202833862815) (lf 140202833862815)) (node (lf 114852675792889672658419804) (lf 8781713116566119088160) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 864779649745649816) (lf 900825487919087680) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 1859779) (lf 9371954898024021098554) (lf 1859779) (lf 1859779)) (node (lf 131407277777095) (lf 127558113624156) (lf 131407277777095) (lf 131407277777095)) (node (lf 1157564759124213952) (lf 1044956066809086032) (lf 1157564759124213952) (lf 1157564759124213952)))) (node (node (node (lf 95667109314694) (lf 3342685) (lf 95667109314694) (lf 95667109314694)) (node (lf 1433647) (lf 9298113859841822457880) (lf 1433647) (lf 1433647)) (node (lf 663629) (lf 1112473779751305228) (lf 663629) (lf 663629)) (node (lf 131407411994799) (lf 666610815545278478) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 10330573028832560988180) (lf 774704907143184412) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 93696104730989123072213014) (lf 9298113862040845713436) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 16846135515) (lf 1112516666074136668) (lf 16846135515) (lf 16846135515)) (node (lf 16980549845) (lf 9445723839029763080212) (lf 16980549845) (lf 16980549845))) (node (node (lf 18144022454287) (lf 954870334929666092) (lf 18144022454287) (lf 18144022454287)) (node (lf 8388976669) (lf 9298023798844391161900) (lf 8388976669) (lf 8388976669)) (node (lf 53332690018337) (lf 10738073632) (lf 53332690018337) (lf 53332690018337)) (node (lf 115457138711704186634747966) (lf 1044931877553176624) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 15369347241) (lf 1008916277022687304) (lf 15369347241) (lf 15369347241)) (node (lf 963880284776317062) (lf 9372081002112122585152) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7047274569) (lf 639588117464072204) (lf 7047274569) (lf 7047274569)) (node (lf 3277077) (lf 9445732885811436437596) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1204359) (lf 3260715) (lf 1204359) (lf 1204359)) (node (lf 11342766215) (lf 1008923977362178134) (lf 11342766215) (lf 11342766215)) (node (lf 647245) (lf 9150548947436481200212) (lf 647245) (lf 647245)) (node (lf 128108608430249) (lf 8191048000041778364428) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 7748434236364146507923) (lf 3342701) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1450033) (lf 8412471988117571960860) (lf 1450033) (lf 1450033)) (node (lf 120960574963860) (lf 135800021352474) (lf 120960574963860) (lf 120960574963860)) (node (lf 8657936433) (lf 8781442890692871716878) (lf 8657936433) (lf 8657936433))) (node (node (lf 102814874558611) (lf 1135014318951071772) (lf 102814874558611) (lf 102814874558611)) (node (lf 4362543145) (lf 6420223629252828135454) (lf 4362543145) (lf 4362543145)) (node (lf 105181121531399715324264476) (lf 129751768203276) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 141303956283625) (lf 1071941381092147226) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 8191210140627843104918) (lf 1135014320159031342) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12819226783) (lf 8265006131814288850990) (lf 12819226783) (lf 12819226783)) (node (lf 141302345474209) (lf 720964) (lf 141302345474209) (lf 141302345474209)) (node (lf 70927023841345) (lf 1153043558988234820) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 1220741) (lf 3440961) (lf 1220741) (lf 1220741)) (node (lf 128104984289447) (lf 1117018061242564708) (lf 128104984289447) (lf 128104984289447)) (node (lf 1053962173263921290) (lf 16577052686) (lf 1053962173263921290) (lf 1053962173263921290)) (node (lf 16846266603) (lf 8781442889593360089100) (lf 16846266603) (lf 16846266603))) (node (node (lf 99516071190661) (lf 3391869) (lf 99516071190661) (lf 99516071190661)) (node (lf 401449) (lf 9150368772665060474908) (lf 401449) (lf 401449)) (node (lf 1108007568553853078) (lf 98418102501424) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2007267) (lf 1062927584633487374) (lf 2007267) (lf 2007267))) (node (node (lf 51129237069837) (lf 1035935127282958366) (lf 51129237069837) (lf 51129237069837)) (node (lf 9150449853405299277976) (lf 8486340035802906968104) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 69825498701911) (lf 140747018862606) (lf 69825498701911) (lf 69825498701911)) (node (lf 16980598971) (lf 87966836457504) (lf 16980598971) (lf 16980598971))) (node (node (lf 53330676293657) (lf 900827140340645946) (lf 53330676293657) (lf 53330676293657)) (node (lf 141300197630113) (lf 8265006138411358617658) (lf 141300197630113) (lf 141300197630113)) (node (lf 15906676963) (lf 14764703824) (lf 15906676963) (lf 15906676963)) (node (lf 141304359002361) (lf 8707908146763358076998) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 774704907278172292) (lf 3293515) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 368653) (lf 7822194189957278826520) (lf 368653) (lf 368653)) (node (lf 5436465223) (lf 16577691740) (lf 5436465223) (lf 5436465223)) (node (lf 1135037413930598604) (lf 8560280119092047478796) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 14429659287) (lf 900827138058944536) (lf 14429659287) (lf 14429659287)) (node (lf 1466515) (lf 7379562406379015110684) (lf 1466515) (lf 1466515)) (node (lf 66526963769417) (lf 127555362160720) (lf 66526963769417) (lf 66526963769417)) (node (lf 8121131061) (lf 81369229721620) (lf 8121131061) (lf 8121131061))) (node (node (lf 121506572230805) (lf 1026927928699289640) (lf 121506572230805) (lf 121506572230805)) (node (lf 3959791645) (lf 6862999537914772619308) (lf 3959791645) (lf 3959791645)) (node (lf 1144037465621479638) (lf 108861986488346) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 141304224719085) (lf 990888681219326000) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1008911880453062808) (lf 1008913531800387648) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 97926681079912863791333380) (lf 9372080998813587701818) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 131407143297191) (lf 127558247841886) (lf 131407143297191) (lf 131407143297191)) (node (lf 3514795) (lf 1071978764487606352) (lf 3514795) (lf 3514795)))) (node (node (node (lf 3288457229) (lf 3318163) (lf 3288457229) (lf 3288457229)) (node (lf 7449485359) (lf 9371954879332323426328) (lf 7449485359) (lf 7449485359)) (node (lf 5839167571) (lf 98415686582284) (lf 5839167571) (lf 5839167571)) (node (lf 139654017663150) (lf 5903651735997144842254) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 101715631349909) (lf 837755301926486044) (lf 101715631349909) (lf 101715631349909)) (node (lf 1515671) (lf 9371909845535072895004) (lf 1515671) (lf 1515671)) (node (lf 14967070875) (lf 1112519965414375528) (lf 14967070875) (lf 14967070875)) (node (lf 16443416757) (lf 720660608680460314) (lf 16443416757) (lf 16443416757))) (node (node (lf 88521357615255) (lf 1035935128222482476) (lf 88521357615255) (lf 88521357615255)) (node (lf 4362592315) (lf 8265042159511796252716) (lf 4362592315) (lf 4362592315)) (node (lf 53332555800657) (lf 127554087092256) (lf 53332555800657) (lf 53332555800657)) (node (lf 141304358985951) (lf 8707908134668730171440) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 12148121733) (lf 1035937874786959432) (lf 12148121733) (lf 12148121733)) (node (lf 44535120453701) (lf 9371900862525073948744) (lf 44535120453701) (lf 44535120453701)) (node (lf 57731273269289) (lf 8190993956846249820172) (lf 57731273269289) (lf 57731273269289)) (lf 3424537))))) (node (node (node (node (node (lf 155655) (lf 3244315) (lf 155655) (lf 155655)) (node (lf 1026919682631073954) (lf 1144024269602144328) (lf 1026919682631073954) (lf 1026919682631073954)) (node (lf 57730333745223) (lf 8486511190180933402696) (lf 57730333745223) (lf 57730333745223)) (node (lf 66527500738601) (lf 666609715228344332) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 3288604685) (lf 3391845) (lf 3288604685) (lf 3288604685)) (node (lf 105015240155279) (lf 7895918118056491204636) (lf 105015240155279) (lf 105015240155279)) (node (lf 14698569875) (lf 1112516660705427468) (lf 14698569875) (lf 14698569875)) (node (lf 7449976913) (lf 720654011073822734) (lf 7449976913) (lf 7449976913))) (node (node (lf 101165808427158) (lf 954848892238331932) (lf 101165808427158) (lf 101165808427158)) (node (lf 1564839) (lf 9371954881531346681884) (lf 1564839) (lf 1564839)) (node (lf 53332555817045) (lf 81373255860236) (lf 53332555817045) (lf 53332555817045)) (node (lf 2040055) (lf 792718202181648410) (lf 2040055) (lf 2040055))) (node (node (lf 122606352326807) (lf 878300895061114926) (lf 122606352326807) (lf 122606352326807)) (node (lf 4228341791) (lf 9298113870836938735660) (lf 4228341791) (lf 4228341791)) (node (lf 70925010313249) (lf 108863462883376) (lf 70925010313249) (lf 70925010313249)) (node (lf 140204578824383) (lf 1153030364848504900) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 1597579) (lf 3522863) (lf 1597579) (lf 1597579)) (node (lf 15503581351) (lf 1026943869671735392) (lf 15503581351) (lf 15503581351)) (node (lf 876635) (lf 9150593984532266614870) (lf 876635) (lf 876635)) (node (lf 1117020816129425608) (lf 720652912099065868) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 46732801187861) (lf 3539313) (lf 46732801187861) (lf 46732801187861)) (node (lf 3288719401) (lf 6862963500321660567580) (lf 3288719401) (lf 3288719401)) (node (lf 1761367) (lf 1112511164086730778) (lf 1761367) (lf 1761367)) (node (lf 8657707057) (lf 891790797451083790) (lf 8657707057) (lf 8657707057))) (node (node (lf 8043618171440365453450) (lf 878300893987373086) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8120639513) (lf 9371846796239801221150) (lf 8120639513) (lf 8120639513)) (node (lf 139103322218701) (lf 87970459942926) (lf 139103322218701) (lf 139103322218701)) (node (lf 1153058410315284664) (lf 8707854079378573721626) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 2214846493) (lf 954870335466537012) (lf 2214846493) (lf 2214846493)) (node (lf 4362477601) (lf 7379535397975390371892) (lf 4362477601) (lf 4362477601)) (node (lf 6913040483) (lf 15972810820) (lf 6913040483) (lf 6913040483)) (node (lf 8658083905) (lf 999907975236288582) (lf 8658083905) (lf 8658083905)))) (node (node (node (lf 11208351879) (lf 3227973) (lf 11208351879) (lf 11208351879)) (node (lf 1044936280432255142) (lf 1144039662764933220) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 5436448781) (lf 16577200160) (lf 5436448781) (lf 5436448781)) (node (lf 7315742821) (lf 8560181039900245147660) (lf 7315742821) (lf 7315742821))) (node (node (lf 7822230220957885309074) (lf 3441023) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 106114751766697) (lf 7379508363183486566428) (lf 106114751766697) (lf 106114751766697)) (node (lf 48934106603545) (lf 135804450734148) (lf 48934106603545) (lf 48934106603545)) (node (lf 2056419) (lf 8781713106670514438158) (lf 2056419) (lf 2056419))) (node (node (lf 2214830093) (lf 878296496611885096) (lf 2214830093) (lf 2214830093)) (node (lf 104466155454618) (lf 8265042157312772997160) (lf 104466155454618) (lf 104466155454618)) (node (lf 105785658228184424664186958) (lf 9932767252) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 16846119099) (lf 1071944679627030560) (lf 16846119099) (lf 16846119099))) (node (node (lf 106113677910169) (lf 1026922978950807610) (lf 106113677910169) (lf 106113677910169)) (node (lf 9445602264933327044768) (lf 8265042167208377647162) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1099008067021611234) (lf 17180917840) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 141304358772929) (lf 120952453791824) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 1171471) (lf 3211609) (lf 1171471) (lf 1171471)) (node (lf 59926672416781) (lf 7896107267041817853976) (lf 59926672416781) (lf 59926672416781)) (node (lf 7449731143) (lf 16577822828) (lf 7449731143) (lf 7449731143)) (node (lf 1957999) (lf 8707908114877520871436) (lf 1957999) (lf 1957999))) (node (node (lf 7895918115861830975622) (lf 1035935126880305176) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16443154581) (lf 8486403079600620503068) (lf 16443154581) (lf 16443154581)) (node (lf 103971162662587912732344344) (lf 140749501890640) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 7852564533) (lf 999880487445594132) (lf 7852564533) (lf 7852564533))) (node (node (lf 121506572181645) (lf 878297596391964716) (lf 121506572181645) (lf 121506572181645)) (node (lf 8389140533) (lf 7084387488397454164012) (lf 8389140533) (lf 8389140533)) (node (lf 1843297) (lf 127553684439066) (lf 1843297) (lf 1843297)) (node (lf 1153060609606975724) (lf 891809488611885104) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 12148088995) (lf 1116999922857476160) (lf 12148088995) (lf 12148088995)) (node (lf 98530627489893313900199942) (lf 9298059838636526469184) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9076870067985174806694) (lf 130857453863016) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3260685) (lf 1071986461069115472) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 548899) (lf 3375401) (lf 548899) (lf 548899)) (node (lf 1026919682631073924) (lf 1026937272601968724) (lf 1026919682631073924) (lf 1026919682631073924)) (node (lf 57730333810761) (lf 8486529204579442917448) (lf 57730333810761) (lf 57730333810761)) (node (lf 7047028777) (lf 8559955859918876213260) (lf 7047028777) (lf 7047028777))) (node (node (lf 1204243) (lf 3424615) (lf 1204243) (lf 1204243)) (node (lf 131404458745999) (lf 9297870667660967264284) (lf 131404458745999) (lf 131404458745999)) (node (lf 51133264076821) (lf 806241099852414990) (lf 51133264076821) (lf 51133264076821)) (node (lf 8657952849) (lf 7305703364793423233038) (lf 8657952849) (lf 8657952849))) (node (node (lf 10404368998033204142098) (lf 1008913529384468508) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 2023591) (lf 9371972895929856196636) (lf 2023591) (lf 2023591)) (node (lf 53332555767837) (lf 9395798028) (lf 53332555767837) (lf 53332555767837)) (node (lf 2039929) (lf 990876586591420442) (lf 2039929) (lf 2039929))) (node (node (lf 87421577519247) (lf 954870335063883822) (lf 87421577519247) (lf 87421577519247)) (node (lf 12953575611) (lf 9371954890327439704108) (lf 12953575611) (lf 12953575611)) (node (lf 106390194929471084095537232) (lf 122057602613296) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 9445881521099733975230) (lf 127550328799300) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 7158066364012550996100) (lf 3424567) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1333096279248805926) (lf 1117015865977405536) (lf 1333096279248805926) (lf 1333096279248805926)) (node (lf 1925325) (lf 9372063005305799114848) (lf 1925325) (lf 1925325)) (node (lf 1117020815994978472) (lf 792710504794947596) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 83418980840616371656237060) (lf 3424633) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 401455) (lf 8264916049926136627228) (lf 401455) (lf 401455)) (node (lf 103367511405016791359471638) (lf 1112485875721568288) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 13577380159482652917808) (lf 1044913185855504398) (lf 13577380159482652917808) (lf 13577380159482652917808))) (node (node (lf 18143888236557) (lf 900827138461597726) (lf 18143888236557) (lf 18143888236557)) (node (lf 16711622837) (lf 7379472340983537303592) (lf 16711622837) (lf 16711622837)) (node (lf 9298167940976811344076) (lf 9530114062) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 8523849851) (lf 8560081971703559094304) (lf 8523849851) (lf 8523849851))) (node (node (lf 6509830175) (lf 1026927929504596020) (lf 6509830175) (lf 6509830175)) (node (lf 96718788228421268019740704) (lf 9298023803242437673012) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 8634112179769926238370) (lf 120959567364166) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 70926889590849) (lf 1153030364848586822) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 891803995751956615) (lf 3162439) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 1342130966160048162) (lf 1135043454868357240) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 7315628109) (lf 2023492) (lf 7315628109) (lf 7315628109)) (node (lf 110016824868412175078228012) (lf 999876089399083020) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 1237015) (lf 878288798956634136) (lf 1237015) (lf 1237015)) (node (lf 105564995961000) (lf 7822257242551085383708) (lf 105564995961000) (lf 105564995961000)) (node (lf 66526426882121) (lf 135805658841156) (lf 66526426882121) (lf 66526426882121)) (node (lf 1859763) (lf 720657309608706068) (lf 1859763) (lf 1859763))) (node (node (lf 51129237020685) (lf 878307491728326696) (lf 51129237020685) (lf 51129237020685)) (node (lf 4362559541) (lf 9371846801737359360040) (lf 4362559541) (lf 4362559541)) (node (lf 140202833862875) (lf 127553281785876) (lf 140202833862875) (lf 140202833862875)) (node (lf 8658067565) (lf 8781641058972081029152) (lf 8658067565) (lf 8658067565))) (node (node (lf 123705863938201) (lf 1135009370007896122) (lf 123705863938201) (lf 123705863938201)) (node (lf 581699) (lf 8265096210403906191418) (lf 581699) (lf 581699)) (node (lf 108203214782563847118569510) (lf 15838576728) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 141303956119745) (lf 130849266401360) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 9961593105864873598982) (lf 3244381) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 130304007577741) (lf 7896161310237346398232) (lf 130304007577741) (lf 130304007577741)) (node (lf 7449731087) (lf 806222408020246540) (lf 7449731087) (lf 7449731087)) (node (lf 7449927727) (lf 5682263785514463297550) (lf 7449927727) (lf 7449927727))) (node (node (lf 48932092911641) (lf 878288799225069596) (lf 48932092911641) (lf 48932092911641)) (node (lf 516135) (lf 8265096193911231774748) (lf 516135) (lf 516135)) (node (lf 6376087579) (lf 135805256138840) (lf 6376087579) (lf 6376087579)) (node (lf 16712114389) (lf 1153002877057892372) (lf 16712114389) (lf 16712114389))) (node (node (lf 990878240020267148) (lf 878307491996762156) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 3557138461) (lf 7379562415175108132908) (lf 3557138461) (lf 3557138461)) (node (lf 53332690051105) (lf 96767761055776) (lf 53332690051105) (lf 53332690051105)) (node (lf 1153060609204256988) (lf 96762929479728) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 15369412771) (lf 954873081494143048) (lf 15369412771) (lf 15369412771)) (node (lf 127007083520135) (lf 9371954901322555981888) (lf 127007083520135) (lf 127007083520135)) (node (lf 57731273498697) (lf 140753461313646) (lf 57731273498697) (lf 57731273498697)) (node (lf 3211535) (lf 1153042459476590680) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 1335429) (lf 3522857) (lf 1335429) (lf 1335429)) (node (lf 6912598055) (lf 1135023663659057236) (lf 6912598055) (lf 6912598055)) (node (lf 15570903238) (lf 9372062992111659581512) (lf 15570903238) (lf 15570903238)) (node (lf 128108608659625) (lf 6493947545257412608012) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 14161191059) (lf 3244397) (lf 14161191059) (lf 14161191059)) (node (lf 1071961176731410574) (lf 7379454319987958022172) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 121510330785941) (lf 1153057303823384590) (lf 121510330785941) (lf 121510330785941)) (node (lf 7315726417) (lf 8191147080333092323342) (lf 7315726417) (lf 7315726417))) (node (node (lf 87421711769747) (lf 1116978478823964700) (lf 87421711769747) (lf 87421711769747)) (node (lf 3825639465) (lf 9298275991627431346204) (lf 3825639465) (lf 3825639465)) (node (lf 105180088500219139439820828) (lf 120955675049996) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 113643749955258445950812216) (lf 990876586591518746) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 122608365592719) (lf 1026927929101942830) (lf 122608365592719) (lf 122608365592719)) (node (lf 12819325103) (lf 9298276000423524368428) (lf 12819325103) (lf 12819325103)) (node (lf 141302345490653) (lf 140749300564016) (lf 141302345490653) (lf 141302345490653)) (node (lf 70927023841401) (lf 129749620555844) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 4630683653) (lf 3309885) (lf 4630683653) (lf 4630683653)) (node (lf 1333122668064800809) (lf 1144037463741677664) (lf 1333122668064800809) (lf 1333122668064800809)) (node (lf 1925339) (lf 12013633548) (lf 1925339) (lf 1925339)) (node (lf 909419) (lf 8117360102938608271372) (lf 909419) (lf 909419))) (node (node (lf 117110136283283) (lf 3539321) (lf 117110136283283) (lf 117110136283283)) (node (lf 401453) (lf 7822203199355556839452) (lf 401453) (lf 401453)) (node (lf 1108007568553951430) (lf 1112511164489383968) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1007715) (lf 990869989521817614) (lf 1007715) (lf 1007715))) (node (node (lf 1946378261) (lf 1008913529518686238) (lf 1946378261) (lf 1946378261)) (node (lf 12416524441) (lf 8264925063722461151272) (lf 12416524441) (lf 12416524441)) (node (lf 9298154428528259072156) (lf 127552879132686) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 17114833147) (lf 1062937480237973536) (lf 17114833147) (lf 17114833147))) (node (node (lf 6509830173) (lf 1144021519816441908) (lf 6509830173) (lf 6509830173)) (node (lf 106115288670369) (lf 9371846808334429126708) (lf 106115288670369) (lf 106115288670369)) (node (lf 13134604257418583777378) (lf 130855172161606) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 8658034753) (lf 8560289158177139441734) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 1155085) (lf 3162443) (lf 1155085) (lf 1155085)) (node (lf 401453) (lf 1144052856904466556) (lf 401453) (lf 401453)) (node (lf 14832738445) (lf 1466448) (lf 14832738445) (lf 14832738445)) (node (lf 139104127590573) (lf 1152998479011381260) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10268893331) (lf 878304192119652376) (lf 10268893331) (lf 10268893331)) (node (lf 1482931) (lf 9150422815860589019164) (lf 1482931) (lf 1482931)) (node (lf 66526963769429) (lf 12013207632) (lf 66526963769429) (lf 66526963769429)) (node (lf 8389599349) (lf 792714903646765076) (lf 8389599349) (lf 8389599349))) (node (node (lf 88521223397517) (lf 963877533915988008) (lf 88521223397517) (lf 88521223397517)) (node (lf 3959857197) (lf 9150611973642008690728) (lf 3959857197) (lf 3959857197)) (node (lf 140202699612375) (lf 87971265249306) (lf 140202699612375) (lf 140202699612375)) (node (lf 141304224768237) (lf 891809487940780080) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 1008894837821505688) (lf 900827140743299136) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 55531042054213) (lf 9150611983537613340730) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407277777063) (lf 129757136912476) (lf 131407277777063) (lf 131407277777063)) (node (lf 1157564758855778496) (lf 1071977664975962192) (lf 1157564758855778496) (lf 1157564758855778496)))) (node (node (node (lf 95668115988618) (lf 3162463) (lf 95668115988618) (lf 95668115988618)) (node (lf 3288719399) (lf 8265105198911463276568) (lf 3288719399) (lf 3288719399)) (node (lf 6510223433) (lf 1112477078286237708) (lf 6510223433) (lf 6510223433)) (node (lf 140203773452463) (lf 8117234003248553295886) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10330573028833030774806) (lf 878296495806578716) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 1515699) (lf 9371900838335818137628) (lf 1515699) (lf 1515699)) (node (lf 14832853147) (lf 1112519964609069148) (lf 14832853147) (lf 14832853147)) (node (lf 16980549813) (lf 9445732846229017837588) (lf 16980549813) (lf 16980549813))) (node (node (lf 52229017165851) (lf 1008913530458210348) (lf 52229017165851) (lf 52229017165851)) (node (lf 11658900736126495391772) (lf 9371810775139363586092) (lf 11658900736126495391772) (lf 11658900736126495391772)) (node (lf 70925010329681) (lf 10738139168) (lf 70925010329681) (lf 70925010329681)) (node (lf 115457138711704186634616894) (lf 1062946276331094064) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 12148088965) (lf 1008916280780783688) (lf 12148088965) (lf 12148088965)) (node (lf 1035937878814244998) (lf 8265096218100487585864) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7047274537) (lf 7305550241306580729868) (lf 7047274537) (lf 7047274537)) (node (lf 3326229) (lf 9445777921807710224476) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1335431) (lf 3309867) (lf 1335431) (lf 1335431)) (node (lf 15503532199) (lf 1026938372113596502) (lf 15503532199) (lf 15503532199)) (node (lf 745551) (lf 8486511196778003169364) (lf 745551) (lf 745551)) (node (lf 136904835899593) (lf 8559982881516640485388) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1220629) (lf 3285391) (lf 1220629) (lf 1220629)) (node (lf 26941189365801) (lf 8486258964412544385052) (lf 26941189365801) (lf 26941189365801)) (node (lf 1098999269653364884) (lf 98416626106394) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 7315529777) (lf 78070694838286) (lf 7315529777) (lf 7315529777))) (node (node (lf 102815008776339) (lf 1144000076588236828) (lf 102815008776339) (lf 102815008776339)) (node (lf 4362543129) (lf 9297915704756752678942) (lf 4362543129) (lf 4362543129)) (node (lf 139103322218715) (lf 130851279847436) (lf 139103322218715) (lf 139103322218715)) (node (lf 136905641238713) (lf 1153006175592775706) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 8191210140627843104910) (lf 1144021519413788718) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 17114325167) (lf 9371846805035894243374) (lf 17114325167) (lf 17114325167)) (node (lf 140752589668572) (lf 14764703812) (lf 140752589668572) (lf 140752589668572)) (node (lf 8658083961) (lf 1062977062656868420) (lf 8658083961) (lf 8658083961)))) (node (node (node (lf 1105927) (lf 3522881) (lf 1105927) (lf 1105927)) (node (lf 12416589993) (lf 1117018065000661092) (lf 12416589993) (lf 12416589993)) (node (lf 1679437) (lf 12013699092) (lf 1679437) (lf 1679437)) (node (lf 16040943843) (lf 76971183210508) (lf 16040943843) (lf 16040943843))) (node (node (lf 117110136316053) (lf 3416479) (lf 117110136316053) (lf 117110136316053)) (node (lf 532529) (lf 9297942725255005323292) (lf 532529) (lf 532529)) (node (lf 9076798001593970114710) (lf 135801497845808) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2007251) (lf 1152999578523074574) (lf 2007251) (lf 2007251))) (node (node (lf 6241361947) (lf 1116999920575774750) (lf 6241361947) (lf 6241361947)) (node (lf 1531963) (lf 9150422822457658785832) (lf 1531963) (lf 1531963)) (node (lf 53332690001951) (lf 84672327663636) (lf 53332690001951) (lf 53332690001951)) (node (lf 17114816747) (lf 990879885126402080) (lf 17114816747) (lf 17114816747))) (node (node (lf 6510092321) (lf 954870335869190202) (lf 6510092321) (lf 6510092321)) (node (lf 869299194036617376) (lf 9298023806540972556346) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 134706081112293) (lf 14898937936) (lf 134706081112293) (lf 134706081112293)) (node (lf 141304359002337) (lf 8781695123058330501190) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 918820095354028164) (lf 3342667) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 892973) (lf 7379508360984463310872) (lf 892973) (lf 892973)) (node (lf 6376005711) (lf 14899634270) (lf 6376005711) (lf 6376005711)) (node (lf 1135037413930598572) (lf 8707854071681992327180) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 14429642899) (lf 954870333587488792) (lf 14429642899) (lf 14429642899)) (node (lf 1482805) (lf 9298023790048298139676) (lf 1482805) (lf 1482805)) (node (lf 53332287234073) (lf 135805256138832) (lf 53332287234073) (lf 53332287234073)) (node (lf 8389566565) (lf 81369766592532) (lf 8389566565) (lf 8389566565))) (node (node (lf 121506572230797) (lf 1035935127954047016) (lf 121506572230797) (lf 121506572230797)) (node (lf 8389091373) (lf 7084360466799689891884) (lf 8389091373) (lf 8389091373)) (node (lf 1008928926708973726) (lf 10335420442) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 141304224719069) (lf 999895880608284720) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1335331) (lf 1026926277485690944) (lf 1335331) (lf 1335331)) (node (lf 97926681115943859833552900) (lf 7822320312737077985344) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 9076870068535266394310) (lf 129757271130206) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3547567) (lf 1153043558988234832) (lf 3547567) (lf 3547567)))) (node (node (node (lf 5435940877) (lf 3490145) (lf 5435940877) (lf 5435940877)) (node (lf 7449468943) (lf 6198817663272125448220) (lf 7449468943) (lf 7449468943)) (node (lf 14430150867) (lf 135799081926668) (lf 14430150867) (lf 14430150867)) (node (lf 139654017630382) (lf 6493947546356924235790) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 828750302635278484) (lf 878304192388087836) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 2023609) (lf 8412724189696705167388) (lf 2023609) (lf 2023609)) (node (lf 14698569883) (lf 1153049059969204328) (lf 14698569883) (lf 14698569883)) (node (lf 991351) (lf 8117288053041151606810) (lf 991351) (lf 991351))) (node (node (lf 88521357615247) (lf 1116999921515298860) (lf 88521357615247) (lf 88521357615247)) (node (lf 4362592303) (lf 8412616112101741101100) (lf 4362592303) (lf 4362592303)) (node (lf 70925010313305) (lf 129753110380576) (lf 70925010313305) (lf 70925010313305)) (node (lf 141304358887647) (lf 8781695110963702595632) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 15369412781) (lf 1035937878545055816) (lf 15369412781) (lf 15369412781)) (node (lf 48933166964805) (lf 8265105225299742343240) (lf 48933166964805) (lf 48933166964805)) (node (lf 8121032805) (lf 8707502790911056789516) (lf 8121032805) (lf 8121032805)) (lf 3490073))))) (node (node (node (node (node (lf 286727) (lf 3277083) (lf 286727) (lf 286727)) (node (lf 1026915284316078212) (lf 963886881576763476) (lf 1026915284316078212) (lf 1026915284316078212)) (node (lf 48933703852101) (lf 9150593976835685220424) (lf 48933703852101) (lf 48933703852101)) (node (lf 57731139051561) (lf 666609716033650700) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 5436088333) (lf 3457381) (lf 5436088333) (lf 5436088333)) (node (lf 131404458762415) (lf 8264852999531353325596) (lf 131404458762415) (lf 131404458762415)) (node (lf 8043744303020015894674) (lf 1112518859728715788) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7449976881) (lf 720654011610693646) (lf 7449976881) (lf 7449976881))) (node (node (lf 101165808427156) (lf 954870333855924252) (lf 101165808427156) (lf 101165808427156)) (node (lf 1564823) (lf 8486529180390187106332) (lf 1564823) (lf 1564823)) (node (lf 68725718605853) (lf 84671790792716) (lf 68725718605853) (lf 68725718605853)) (node (lf 2089207) (lf 8117360110635189665818) (lf 2089207) (lf 2089207))) (node (node (lf 105014166282383) (lf 878304193596047406) (lf 105014166282383) (lf 105014166282383)) (node (lf 8523341883) (lf 8265105209906579554348) (lf 8523341883) (lf 8523341883)) (node (lf 70925010280529) (lf 11811815472) (lf 70925010280529) (lf 70925010280529)) (node (lf 140203773386943) (lf 5906235460) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1335443) (lf 3391797) (lf 1335443) (lf 1335443)) (node (lf 15503515783) (lf 1026943873429831776) (lf 15503515783) (lf 15503515783)) (node (lf 12175328519692063703106) (lf 8486529217773582450784) (lf 12175328519692063703106) (lf 12175328519692063703106)) (node (lf 1117020816129425576) (lf 8117288045344570212364) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 83418980732527781374738436) (lf 3252619) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3288719401) (lf 7084324429206577840156) (lf 3288719401) (lf 3288719401)) (node (lf 52232775721031) (lf 1112516661644951578) (lf 52232775721031) (lf 52232775721031)) (node (lf 13577380159482921549904) (lf 9445624756539425865742) (lf 13577380159482921549904) (lf 13577380159482921549904))) (node (node (lf 8043618172539877081226) (lf 837756401438113822) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12953526453) (lf 9371954882630858309662) (lf 12953526453) (lf 12953526453)) (node (lf 139103322218653) (lf 96766553096206) (lf 139103322218653) (lf 139103322218653)) (node (lf 1121531563521933496) (lf 9445723842328297963546) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 2214846489) (lf 963877534721294388) (lf 2214846489) (lf 2214846489)) (node (lf 8657575985) (lf 8264979113515059462196) (lf 8657575985) (lf 8657575985)) (node (lf 15504023779) (lf 17180917828) (lf 15504023779) (lf 15504023779)) (node (lf 70927023611969) (lf 1044943972181082182) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 13355835527) (lf 3260741) (lf 13355835527) (lf 13355835527)) (node (lf 3959808045) (lf 1117019164512288870) (lf 3959808045) (lf 3959808045)) (node (lf 6241755205) (lf 12013928496) (lf 6241755205) (lf 6241755205)) (node (lf 8389501029) (lf 9445624755439914237964) (lf 8389501029) (lf 8389501029))) (node (node (lf 7822230218758660702340) (lf 3473791) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 864788446912544936) (lf 9297969746852769595420) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 53332287348809) (lf 127555362160708) (lf 53332287348809) (lf 53332287348809)) (node (lf 2056403) (lf 6493947549655459119124) (lf 2056403) (lf 2056403))) (node (node (lf 51129505521677) (lf 878297596123529256) (lf 51129505521677) (lf 51129505521677)) (node (lf 137451705688242) (lf 8412616109902717845544) (lf 137451705688242) (lf 137451705688242)) (node (lf 105784551419033653416149022) (lf 9932832788) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 9372081034554964132026) (lf 1153009474127659040) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 123705863954585) (lf 1026927929907249210) (lf 123705863954585) (lf 123705863954585)) (node (lf 1153027619828400288) (lf 8412616119798322495546) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 1892455) (lf 14764703832) (lf 1892455) (lf 1892455)) (node (lf 141304224751841) (lf 122052099637328) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 3154370575) (lf 3277145) (lf 3154370575) (lf 3154370575)) (node (lf 7315234829) (lf 8265042148516679974936) (lf 7315234829) (lf 7315234829)) (node (lf 5302181903) (lf 15973376110) (lf 5302181903) (lf 5302181903)) (node (lf 7449960551) (lf 8781695091172493295628) (lf 7449960551) (lf 7449960551))) (node (node (lf 1253401) (lf 1116999920173121560) (lf 1253401) (lf 1253401)) (node (lf 1098979476296319124) (lf 9150485866255372320796) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1794139) (lf 140754065293392) (lf 1794139) (lf 1794139)) (node (lf 7852433461) (lf 1044916484390387732) (lf 7852433461) (lf 7852433461))) (node (node (lf 720662262378037388) (lf 878300894926897196) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 4362444829) (lf 7379535393577343860780) (lf 4362444829) (lf 4362444829)) (node (lf 53332690051161) (lf 129752707727386) (lf 53332690051161) (lf 53332690051161)) (node (lf 1153060609606975708) (lf 891809489148756016) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 15369314467) (lf 1135012668542779456) (lf 15369314467) (lf 15369314467)) (node (lf 98531217785703672605851654) (lf 9371846814931498893376) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1908841) (lf 140753058660456) (lf 1908841) (lf 1908841)) (node (lf 3293453) (lf 1153052355081388112) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1106053) (lf 3408169) (lf 1106053) (lf 1106053)) (node (lf 1368103) (lf 1026937276360065108) (lf 1368103) (lf 1368103)) (node (lf 15570903238) (lf 9150611991234194735176) (lf 15570903238) (lf 15570903238)) (node (lf 66527500509225) (lf 8781316788803793485836) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1812111379) (lf 3457383) (lf 1812111379) (lf 1812111379)) (node (lf 855780697969049742) (lf 9371657643955939688476) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 48933972254741) (lf 1112485874513608718) (lf 48933972254741) (lf 48933972254741)) (node (lf 8657952817) (lf 792711605111881742) (lf 8657952817) (lf 8657952817))) (node (node (lf 10404369013426501156891) (lf 1026906486276390940) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 9076653869361316282518) (lf 9150620974244193681436) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 68725987057693) (lf 108861046964236) (lf 68725987057693) (lf 68725987057693)) (node (lf 70926621024345) (lf 1044919782925172762) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 105014032031887) (lf 963877534318641198) (lf 105014032031887) (lf 105014032031887)) (node (lf 12953575599) (lf 8486529189186280128556) (lf 12953575599) (lf 12953575599)) (node (lf 106390194929471084095537184) (lf 127555160834096) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 9445881518900173848766) (lf 129749620490308) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 1089541) (lf 3473719) (lf 1089541) (lf 1089541)) (node (lf 10920940896786848227366) (lf 1135030260728823904) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 1679499) (lf 9150621013826612281444) (lf 1679499) (lf 1679499)) (node (lf 1925227) (lf 7305703363693911605260) (lf 1925227) (lf 1925227))) (node (node (lf 99516071190675) (lf 3449251) (lf 99516071190675) (lf 99516071190675)) (node (lf 35737416605737) (lf 9150359765465805717532) (lf 35737416605737) (lf 35737416605737)) (node (lf 122609976631495) (lf 98417028759584) (lf 122609976631495) (lf 122609976631495)) (node (lf 13577380158383141290032) (lf 1062927584633421838) (lf 13577380158383141290032) (lf 13577380158383141290032))) (node (node (lf 2214830107) (lf 954870333990141982) (lf 2214830107) (lf 2214830107)) (node (lf 12953526441) (lf 8486276985408123666472) (lf 12953526441) (lf 12953526441)) (node (lf 8265136760400524181660) (lf 9530179598) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 8389615675) (lf 8781442900588476366880) (lf 8389615675) (lf 8389615675))) (node (node (lf 53330676293663) (lf 1035935128759353396) (lf 53330676293663) (lf 53330676293663)) (node (lf 106115691323553) (lf 7822320306140008218676) (lf 106115691323553) (lf 106115691323553)) (node (lf 1876069) (lf 122059079008326) (lf 1876069) (lf 1876069)) (node (lf 8658067553) (lf 999907975236354118) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1155211) (lf 3211591) (lf 1155211) (lf 1155211)) (node (lf 1342130966965370924) (lf 1135043458626453624) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 6241755149) (lf 13289021510) (lf 6241755149) (lf 6241755149)) (node (lf 139104127639781) (lf 1044912086343876620) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 2080579607) (lf 878294296514854936) (lf 2080579607) (lf 2080579607)) (node (lf 105564995944616) (lf 8264979100320919928860) (lf 105564995944616) (lf 105564995944616)) (node (lf 48934106505241) (lf 108863664291910) (lf 48934106505241) (lf 48934106505241)) (node (lf 1728691) (lf 8117288049742616723476) (lf 1728691) (lf 1728691))) (node (node (lf 6241361941) (lf 900812293779554344) (lf 6241361941) (lf 6241361941)) (node (lf 4362559533) (lf 9298113868637915480104) (lf 4362559533) (lf 4362559533)) (node (lf 140202833862871) (lf 129752305074196) (lf 140202833862871) (lf 140202833862871)) (node (lf 8658067549) (lf 9445723845626832846880) (lf 8658067549) (lf 8658067549))) (node (node (lf 123708011454621) (lf 1135014320964337722) (lf 123708011454621) (lf 123708011454621)) (node (lf 1630403) (lf 9298113878533520130106) (lf 1630403) (lf 1630403)) (node (lf 131407277777123) (lf 15972810840) (lf 131407277777123) (lf 131407277777123)) (node (lf 1157564759124410592) (lf 140746079010896) (lf 1157564759124410592) (lf 1157564759124410592)))) (node (node (node (lf 783713206178758790) (lf 3277149) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 15906218125) (lf 8265096191712208519192) (lf 15906218125) (lf 15906218125)) (node (lf 5436465225) (lf 1112467182681440268) (lf 5436465225) (lf 5436465225)) (node (lf 8523735087) (lf 5903624714399380570126) (lf 8523735087) (lf 8523735087))) (node (node (lf 10330573015638421454868) (lf 756690508633669660) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 516119) (lf 8412670146501176623132) (lf 516119) (lf 516119)) (node (lf 14967087323) (lf 135805658841176) (lf 14967087323) (lf 14967087323)) (node (lf 16712114357) (lf 990873288056700948) (lf 16712114357) (lf 16712114357))) (node (node (lf 990879889489035404) (lf 900814492802809900) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 8389042221) (lf 8265006130714777223212) (lf 8389042221) (lf 8389042221)) (node (lf 53332690018385) (lf 10737975328) (lf 53332690018385) (lf 53332690018385)) (node (lf 2089087) (lf 990888681219424304) (lf 2089087) (lf 2089087))) (node (node (lf 12148121769) (lf 954873085252239432) (lf 12148121769) (lf 12148121769)) (node (lf 127008023044231) (lf 9298276011418640646208) (lf 127008023044231) (lf 127008023044231)) (node (lf 57731273498665) (lf 5460875833932270125068) (lf 57731273498665) (lf 57731273498665)) (node (lf 3326223) (lf 1153043558988234840) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 1597573) (lf 3162411) (lf 1597573) (lf 1597573)) (node (lf 11342766243) (lf 1135023667417153620) (lf 11342766243) (lf 11342766243)) (node (lf 15570903238) (lf 9372081006510169096264) (lf 15570903238) (lf 15570903238)) (node (lf 136904835915977) (lf 693631313797922828) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 10403111059) (lf 3260781) (lf 10403111059) (lf 10403111059)) (node (lf 8781505959783715618958) (lf 7822176177757792567324) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 134705007206549) (lf 98416223518740) (lf 134705007206549) (lf 134705007206549)) (node (lf 7315726385) (lf 8560081961807954444302) (lf 7315726385) (lf 7315726385))) (node (node (lf 102815008792731) (lf 1116999920441557020) (lf 102815008792731) (lf 102815008792731)) (node (lf 3825639449) (lf 9372062967922403770396) (lf 3825639449) (lf 3825639449)) (node (lf 105181121531399715726917660) (lf 122055186694156) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 113643491687329514818043960) (lf 999883785980477466) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 7010483411371519295630) (lf 1035935128356700206) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 12819325087) (lf 9372062976718496792620) (lf 12819325087) (lf 12819325087)) (node (lf 123710025212065) (lf 13288128580) (lf 123710025212065) (lf 123710025212065)) (node (lf 8658083965) (lf 140746079010884) (lf 8658083965) (lf 8658083965)))) (node (node (node (lf 10000375941) (lf 3350935) (lf 10000375941) (lf 10000375941)) (node (lf 11879653543) (lf 1035953267949748324) (lf 11879653543) (lf 11879653543)) (node (lf 1794187) (lf 16577036300) (lf 1794187) (lf 1794187)) (node (lf 16040960235) (lf 8191147079233580695564) (lf 16040960235) (lf 16040960235))) (node (node (lf 99516339658901) (lf 3187075) (lf 99516339658901) (lf 99516339658901)) (node (lf 4362477609) (lf 8264925057125391384604) (lf 4362477609) (lf 4362477609)) (node (lf 1108007568553951382) (lf 98418102403120) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2023669) (lf 999877188910776334) (lf 2023669) (lf 2023669))) (node (node (lf 51129237069845) (lf 1026907585788018718) (lf 51129237069845) (lf 51129237069845)) (node (lf 16711622825) (lf 7822257249148155150376) (lf 16711622825) (lf 16711622825)) (node (lf 9298167940976408625308) (lf 129751902421006) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 16980599019) (lf 891800692518862880) (lf 16980599019) (lf 16980599019))) (node (node (lf 4362346521) (lf 878307492936286266) (lf 4362346521) (lf 4362346521)) (node (lf 141300197695665) (lf 9298167918430513791028) (lf 141300197695665) (lf 141300197695665)) (node (lf 130307766132963) (lf 140750776959046) (lf 130307766132963) (lf 130307766132963)) (node (lf 70926620958785) (lf 8707863110767084290118) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 3020136461) (lf 3195211) (lf 3020136461) (lf 3020136461)) (node (lf 3288702989) (lf 7379400274593406222360) (lf 3288702989) (lf 3288702989)) (node (lf 15906480269) (lf 974928) (lf 15906480269) (lf 15906480269)) (node (lf 130307497500845) (lf 990868890010189836) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10671562903) (lf 878307490654584856) (lf 10671562903) (lf 10671562903)) (node (lf 1532083) (lf 9297996768450533867548) (lf 1532083) (lf 1532083)) (node (lf 53332287332377) (lf 120958292295760) (lf 53332287332377) (lf 53332287332377)) (node (lf 8121131109) (lf 792714904183635988) (lf 8121131109) (lf 8121131109))) (node (node (lf 121506840682651) (lf 1008913530189774888) (lf 121506840682651) (lf 121506840682651)) (node (lf 3959857181) (lf 9150620980841263448104) (lf 3959857181) (lf 3959857181)) (node (lf 122610245099679) (lf 96767358402586) (lf 122610245099679) (lf 122610245099679)) (node (lf 141304224768221) (lf 96762392510512) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 1008911880453079196) (lf 954870336271843392) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 97926681115943860034904130) (lf 9150620990736868098106) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 128108608413863) (lf 130856648556636) (lf 128108608413863) (lf 128108608413863)) (node (lf 1157563659344150720) (lf 1153042459476590672) (lf 1157563659344150720) (lf 1157563659344150720)))) (node (node (node (lf 783713206178758790) (lf 3211615) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 4228259887) (lf 9150548914451132366872) (lf 4228259887) (lf 4228259887)) (node (lf 663625) (lf 806241099718197260) (lf 663625) (lf 663625)) (node (lf 139654017663206) (lf 8559955861018387841038) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 10330573028833030774804) (lf 878297595318222876) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 1564857) (lf 8265105201110486532124) (lf 1564857) (lf 1564857)) (node (lf 14967070931) (lf 1112516666208354398) (lf 14967070931) (lf 14967070931)) (node (lf 16443547861) (lf 9445777882225291624468) (lf 16443547861) (lf 16443547861))) (node (node (lf 52229017165839) (lf 1026915282369413164) (lf 52229017165839) (lf 52229017165839)) (node (lf 11658900736126495326236) (lf 7822320301741961707564) (lf 11658900736126495326236) (lf 11658900736126495326236)) (node (lf 53332689952801) (lf 120957017227296) (lf 53332689952801) (lf 53332689952801)) (node (lf 115457138711701987074490430) (lf 1071953475720052784) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 15369412777) (lf 1026930675532202056) (lf 15369412777) (lf 15369412777)) (node (lf 1035945575395639430) (lf 9150539933640156676168) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 66527500755017) (lf 639588118269378572) (lf 66527500755017) (lf 66527500755017)) (node (lf 3375385) (lf 8781713156148537688168) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1597575) (lf 3326251) (lf 1597575) (lf 1597575)) (node (lf 11745419427) (lf 1117010368419266646) (lf 11745419427) (lf 11745419427)) (node (lf 876623) (lf 9150593983432754987092) (lf 876623) (lf 876623)) (node (lf 136904835899561) (lf 9445426597056309575692) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 29139004497941) (lf 3441009) (lf 29139004497941) (lf 29139004497941)) (node (lf 35737416622125) (lf 9150341751067296202780) (lf 35737416622125) (lf 35737416622125)) (node (lf 134154714497172) (lf 135800021450778) (lf 134154714497172) (lf 134154714497172)) (node (lf 8657903697) (lf 990869989521653774) (lf 8657903697) (lf 8657903697))) (node (node (lf 6862900449933387776138) (lf 1144021518205829148) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 8120705081) (lf 7895981169550786134046) (lf 8120705081) (lf 8120705081)) (node (lf 139103053766813) (lf 140746884644876) (lf 139103053766813) (lf 139103053766813)) (node (lf 141303956185273) (lf 999883785980543002) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 8191210140627843072142) (lf 878304193998700596) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 17114325151) (lf 8265096203806836424750) (lf 17114325151) (lf 17114325151)) (node (lf 123709958095008) (lf 14898937924) (lf 123709958095008) (lf 123709958095008)) (node (lf 70927023808609) (lf 1071984262045827140) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 4764852231) (lf 3547567) (lf 4764852231) (lf 4764852231)) (node (lf 15637815465) (lf 1135032459752079460) (lf 15637815465) (lf 15637815465)) (node (lf 5436448837) (lf 12013748250) (lf 5436448837) (lf 5436448837)) (node (lf 16846282987) (lf 990868890010025996) (lf 16846282987) (lf 16846282987))) (node (node (lf 117110136348821) (lf 3359103) (lf 117110136348821) (lf 117110136348821)) (node (lf 97318524526761) (lf 9371729701549977747484) (lf 97318524526761) (lf 97318524526761)) (node (lf 53332287348821) (lf 1112516663121346608) (lf 53332287348821) (lf 53332287348821)) (node (lf 2007219) (lf 9445723835731228196878) (lf 2007219) (lf 2007219))) (node (node (lf 18143888187405) (lf 1135014319085289502) (lf 18143888187405) (lf 18143888187405)) (node (lf 4228341787) (lf 9297996775047603634216) (lf 4228341787) (lf 4228341787)) (node (lf 69825498701855) (lf 87970862596116) (lf 69825498701855) (lf 69825498701855)) (node (lf 17114816731) (lf 999887084515360800) (lf 17114816731) (lf 17114816731))) (node (node (lf 88521357631641) (lf 963877535123947578) (lf 88521357631641) (lf 88521357631641)) (node (lf 1153027620231119024) (lf 9371810782835944980538) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15906709733) (lf 15570108496) (lf 15906709733) (lf 15906709733)) (node (lf 141304359002305) (lf 9445777909713082318918) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 918828891447050372) (lf 3391829) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 7315234829) (lf 9150395792063801491480) (lf 7315234829) (lf 7315234829)) (node (lf 7449747535) (lf 15570722920) (lf 7449747535) (lf 7449747535)) (node (lf 1067481769849749676) (lf 9445723834631716569100) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 10671546503) (lf 963877532842246168) (lf 10671546503) (lf 10671546503)) (node (lf 3825639445) (lf 7822320292945868685340) (lf 3825639445) (lf 3825639445)) (node (lf 66526963769369) (lf 129754385449040) (lf 66526963769369) (lf 66526963769369)) (node (lf 8389566549) (lf 990873288056537108) (lf 8389566549) (lf 8389566549))) (node (node (lf 88521223348365) (lf 1116999921246863400) (lf 88521223348365) (lf 88521223348365)) (node (lf 8389091357) (lf 7379508371979579588652) (lf 8389091357) (lf 8389091357)) (node (lf 1144037465621479582) (lf 10335485978) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 141304224653533) (lf 1044931877553078320) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1368227) (lf 1026927930309902400) (lf 1368227) (lf 1368227)) (node (lf 1630279) (lf 8265042170506912530496) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266394278) (lf 130856782774366) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3383707) (lf 1062977062656868432) (lf 3383707) (lf 3383707)))) (node (node (node (lf 3288604687) (lf 3514795) (lf 3288604687) (lf 3288604687)) (node (lf 91277957943850287122137102) (lf 6420178592157042720796) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14698586323) (lf 135799081992204) (lf 14698586323) (lf 14698586323)) (node (lf 1144045712696983726) (lf 693632413846421518) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 87971199107220) (lf 878307490923020316) (lf 87971199107220) (lf 87971199107220)) (node (lf 1564851) (lf 8486511165991677591580) (lf 1564851) (lf 1564851)) (node (lf 16846119067) (lf 1153057309863182440) (lf 16846119067) (lf 16846119067)) (node (lf 1040503) (lf 8191075029336124031002) (lf 1040503) (lf 1040503))) (node (node (lf 105014166282395) (lf 1135001673426501676) (lf 105014166282395) (lf 105014166282395)) (node (lf 4362592287) (lf 8486403088396713525292) (lf 4362592287) (lf 4362592287)) (node (lf 53332555800609) (lf 130852622024736) (lf 53332555800609) (lf 53332555800609)) (node (lf 141304358887615) (lf 8781713125362212110384) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 15369347205) (lf 1117002668079775816) (lf 15369347205) (lf 15369347205)) (node (lf 57729259987013) (lf 9150548940839411433544) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047258185) (lf 5682263784414951669772) (lf 7047258185) (lf 7047258185)) (lf 3522841))))))
set_option maxRecDepth 524288 in
private def p32644 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f4c2af87d50e72455e374876aa2ab1cec1a3515387a61b42419c8b91065454619883bc902f0d048a18377102e22dc418514f8ad6145a8a6c32f077d450e20f9142a2970e741485149883a43d28a3cf37025e3c423f4c8370fd145163be84ef08aa05942ca852f228a156a435c8b910d5451624a84b8a2870d04127514189de157a89ec4ef0efa44f289fc4ef227b16542af513b8de61d9289cc1490a2d44de0299135812641d2899c09309f60482898c45500a244be0b1805ca25b1c2c3838562a25710ac894c70b0e0e156a893c3010d9a177a892c5d30cf11c7638e86d0900f227440351238efa157a890c3b307720c3a88fc2db05b200b288ed11d0af616247a5511d9fd2160c7a4511b8312157288cd119223615bc2bd8ff2a23744647eb85671fb944662b885870afa3f4288bc183030e0c3a88ac2131ff5226643d8898a2270cd40825111886a1572887c0dd096d20ae383839910551e36383878ca21b0cdc1224a4d85aa02dc19582e693cf014c1a2c2d70689278e4f389e30f622932885d04b018544260298051220f0bec17b81a0a1fb165c299485d90ba109a1a2c39706891c963828724a193014486d504d8e0a41324b4c393077d23ce4b488fb06ba23ca4b4c35f06e625a2741c28f044a19da710d0fd00a23a0c0278e2100fa3caa45fd0c9117d29463d28a50a0431c148104a518f6a2942882c3392041440e0298051072203840cb40d5804a008c008801901b603524a0c05300a20bec17b8196924f0dec1c0892720222502880c83921ff230445f50fd809e014487e8df1010e3a3a87ec079010238c287dc705066e1c8a87cc4ed02f2043287bc1cf078543d6047810c908722e442150f3821a43c643f87e0a09b188c82650ef81c243b623e84b8a1d71fa441b884aa1d30e6c14750e79d42439603e8f8ca1c7014c83950e1843a178286dc38f21b5247648a879d1239437e18380fca1bb16dc36850a38e0a0cdc85150db84320b0c14750d98e0a187c39150d78e0a428a515ca510f4628aa86ac39d0cf128ce3d98a3290c31bf436c90190e2e4324430501d85e6407440650d3829e3862808c3992021434638387350f11433e45e885ea19b014c02781cf02cd430686080f2a1970b5419386f505cd432646088a893cf1ea43da89e6a17b0c8c37e90bc9027228c40950c780a601442a98198a023014c16b9010a18b20ec456c8af1159430e378876694671e74519482380ce208a860c7db116542fe02990b385ae42ca85ec2330e2e42ee40988a3116142e616a832705cd42de41388aa833b021c84d419983320c1c0ce5091873e424277fc3411dfd42d637a8766907b1bd484947dd8fba20f23fdc8af0ff542ce1c68344a123014c02880e1212142c604e80f0911f228c44750af8e0a1bac85482f90e4542b638286ef065a1c8a3fcc8bd0ff142ae84387f6a153169c2f04827917a209a415c7410f191f7e3ef882b05e5429e41d8811915e2042444c8c1111142963fd88af1075428e37487229143228c45050a19afe021c68e509f8d920c3a84ec7350da1426e03e8d24a1330a0c18750979b0e42566c283fb1b05424e39a87668ffb039418747db8fb61ff2848c5590341423616b87070e821b42845c051009e422c848808921194246028804f1a4e423e03e8d0aa11b020c681508b80a2013c69690899a2201ec6c3508791822182842c7350f15420e12f8dc0a10336a4695c07d1a550a566888d0d07f6343a149c293060a0a5283fd079014d41f606d8102a0f7077c1145079908e1fce44e87f2a0ef11f424f507589ea04823b6c17f02f6049416b83470d820c3a3b4c76d0d721da2839c2d70e760d2a838c70b01b611f425b503d8e0a1bac81e506f85ae0d12835c70520d540fe379876a878f1c1481f41078e1208842d585de81ff041c17d80fe87870f1c17b83c2a0db1d7c3eb852d20d70cdc3768726a0d31bdc2e250678f8a0e4c3c65065866a0912831c105020641860af905f809e00dc02e505d8662416e0e28104a0b30edc1d8830ea0af013c13784570072017a82ac895108b229c4225053865e0914828c305077d219622a803702ca0172394c3330e5120b642188b910c9208e13f82f3104622bc41643f5879e0fd2827c705209b0cdc39444a3865e0cd40ec449b89361af4251504b8d721b1c24c504984d2017a823c0db0209411610e85e2a07b0cdc39340d581ae03542ae8437005929c681e8a7114ee12fc53c5043817a127a820c3390e5140fe19c8726a07b29b453a84c314dd29b626484d514d940ee0288072a07308942d385dea06f1bac390503581c215641cf84b70d8e1e32819c8b7102d40c619383c0a05f1f94816c89d10dd1f663ec881ca05718dc21d502989ee1b42813c7610da140961cd830e903322e440c502389f610ea810c6e90e49407e19883c4909b22dc426501d918220aa80dc5c916fd405e1cf8735202d1fae45b87ea90ff22dc400487d90fe21f280cc47b0955163e28681b50b1d405e38385530f7a1e3280ac709043a0c3a809c39920231d041a4500f8cde1e943bb500d83ce07e4016500b8662072c08050098e0e19d4803c2250bc940162f4860116ad400e10e85dea00317a42d285b4984f17f42f88c269fff036c25b4ffd848608ec1874ffb8b4a172a7fcc1e303e200b2388c6fd0e21297e189831d14bd) (ReplayFast.packedGroup 6 0xf6a254c703095112ae38184aa90bf1c0c80c47158dfa1c5238cc6fd0e311c4e37e87128e2f1bf438b44ad8e0612b23bac6ff0ee91dde37f87768ee71bfc3b943e3879a0f8a1f3c3cd07cd0b8616882e087cb0f341f2483f82a644ba41bc2d722a9128e251845b10bd209641f8824902b20fc40a47ff907e1ffa40fc837103d202e41b880a8feb20dc3fa47ef906e1fba42bc8b910ad21ee451888690eb22f445d4867917a2212410c8c1104120d643d883490b722744334851914e2142417c8b7105d216645b8874884f2164213485790ae109a42ac85b084d20be42a842685e720bc179419980a601440cc512782aa01742158120a20b1c1488250e18e124382887c483221d42163839084a1b30cdc86c50af8c2242ba854c7092151419e3839066a0eb014c83a50358e0e40d281bc705206d1ca63828728a0731c2481c50458e124112091c0530245047e029811e824b014c092412780a6049a1fbc3cf07ed0fc61e783f080ef014403b47898e0e1e2252fc31f14bd0d2e16b834a8f231c1c3c8478b8e0e1e2a090c0530241121e1e8848680c3013c0304063809e018a02dc04f00b51c9e38287268e471c1439147218e0a1c823c7c7070f1d026e16d809a85cf0b5417345e18e121782803c709200d179638485e48bbb1c242ee50038e12400a2efc7090bbd178e38485e287e70f3c1f945ad87a616b2038c05100e1017e027805e80bb013c02e4fff8e163ffa25ac70b096912f638584bc896f1c2c25b44bb8e1612ea361c6c3224d249e1bf8926a07b187c81e4879913a21e2879c133011e43cc02c42298bb608a289ac30f01f60b8c06044b989e612e2897c051226901be028817d20ea075c00d8097075e0ed4037911b85020c3a7e1c4ef0b2e446a7e0c2890cf13ee601d82069f6f0ebc14382cc9e43013c22a912e9df31d4428b4ce18556206e20e881a841b09041874205841a0054102407380a201141458072903b1bc43b54817864e0cc4060441b831a0c3a03ac075083645f403a841b1b5112e627886d089473ee423184651fb5106e22d845d0d3a3eda03ac4b900a2106c0c480710086011403a8471102e46542cc8fc108ca33847f28ce322421a5c7f091590b3244840ec87810ef60c3c8b284a306721dac35d86f1200e189a40bc189227a451220dc41b09733f0c22d917f0d36371220dc4b908e2106c0948f21235d106e23882550972106c0b88191102e0e9477c841d22920d04087880910f620741569142a2933c543a88f18902f46c440b4ef9855a46b240bc41d231e3be4155881a8837460c8a4847104aa12e4028829b083a106c03a807104e6006c8bb8565057a36ec6e08751102e145c6ae887109f6049c43d833d106a0dda8bbc05100e2003c00d8075051a1df48bb855f085613ec27c805d22ae40fc0b483bd06620c9c063518388e2460c0428d10a30711c46b9514988e245168d18fc08973014414d84ef0b2a11c48d9877d227a45dc2ad81910eba1d5c8a281290972451c22a805d002e10ea8a3d147028a46128a3ce2302723be28a2c59523660a6c8bb8749227a06440b8847104aa451c8da9145231e45246ae5145883e0aac1d29183228a093c8dbc7d9101146d63a482bd231e0ab404288171c2d46ce8a38471234711946e1514788e2165414d8fc1227a09548bb817103221d248a391a2a2af1f4c8ab87d4a31f463c77c48039172200a8d8cf430ea23cf28d7d1af027a052477c51af9e7a04bc78a51ad902e35728d5c027018d46a6316862b0b4e17928d3c71b0fad46962088628a2930e948bd918089731c2c21681290a5e11f425c916d229232ba8d1cf371e220e948c74fc3a3463ea43528fc2a3471a6c34e8fac9f83468c7d4845f1f81468e343869d1f553c8602884fb03223c82740c3d1087539b6740813d029e39b2740ce75026a3a02899c0532265404e16b9012a343276c4f5879f13c921be437889d108d4626244803b018d3c868c481209c373c8472c813d1c353c8609c81511e4144d60be9134a33f1cfc3c6519d818e05b28cdc77f051a19ea77ed1550a6503f68ba80fc86930b5c1cb83489c27384c0a2812f02923862709cefd02a204f47094efd9c4e04e477e50418e0a41028ccc6c50c7e178433f519785ae0d221a3c2d7068d12e623e849709720c0c368916d07a610ea8cac05100e2010c2cc877d22d6158427b88af8e1612e2446c8af1119464e0eb81d506620efa8c8c47d0da1463e1a09181883a46028c6c3411e39462e00e8206a313006c0385187822200241284865809e21928c1c4ef009e0cf41a08ef90322460a8c2c12f1c2d460e0ae8122a3030ddc087887f106145fe22d8dc0a2fb118c6de517b868235728a4c12f02823b228a2c46508b632c47a2913d02e206440c98ef9228a3b3409a9148a2ef1df48bb51798afe14528bbc7d30f9e0ccc1de8195051a157c21a867aa2eb0c1c1de505d81ae41728b9c219052143be38590eea2e31f4c3e7833307791fc645387f09003200445b8840a2df0ce418750fd89de43f2876c70b21d945b631f863d0da145ae0c49122a2d3014403a481ba2860d0440d9167900e043a8b2d121061e1c7c3eb516384124586171830e9f73217c7d584691f49217e22f845d1f711fe63fc885ea2bf05842974e439c8601ec75151238b32448a8aec7870abd456e3be867aa2b3)) (q (ReplayFast.packedGroup 6 0x1cec1a45309a05a146a925c1912496007c03852bf824a4afc090530782ae41d21f2c03f07c902ae8a480ab06b21462982c7510a31470e27591c280d712348da406980d601a440d5303901621ca980c34110ba207c12752ff8fc2016297ec3d910de145297dc2f902054be622b905ea383470409052f7887e0f6297ac63304a14bce27492a8a4cf115c93346638dae1c4232ec65d085a198a978c3fb1b714bbe11285dea0cf1cd42a79066910303d42c887ff1101447e27d8122843f00b488f821f061d429e85383aca04b1b24360822520491cde39b873908754bb61c48772a5d717ac44252e99a06349c0448d2ca5cf003c00e820aa5cb0a340c39168a5c709ec12752e188aa058c29752df8db61c5a96ec38d232d4b6e0e783c0a5b3068496bc04720754b563968772a5a7130c42f52d189aa1c52967c6f514994b3605180f08693045c1a452cba5962d2c5a485eb168d4b2e96586050bf23032965cc130bde303a964c6370cc14b1e39a878ca29f13a48a752c589de10ea961c77d0cf94ad61cf8790913b00e444e5111a222156c1cf878a9053204c4145269a4d2450a2dac22f256a16d2960c1250a6a4afe1cb8836a57b06240ec406f82ae01ba95dc4ef0ab94ae621a865ea56f055c27a852ea56b219c40752b3886a14ba958c04320b14abe2ca91c480c700dc0b28062a55b05648a152ab868e049a915c16324554aa6213902d0a254a9e0a98181228547e62df91f8a54b1c14313521d8cc6197c39b921ca54708fc13582cea5430624038529fa36a4a762749264a53706240eb52998ebe166c2999297886a196a94ac27322d14a4e1dd82cea5231d7c296528f831241b2946c5950a654a2e27d819ea51318dc33d5133832244ca943c091061d4a168ed8110a49309cc9245283805a02c41054193832601c2940c633105d49fe01b815900b949f63198856849b18cc12c824ca4f718cc126527988aa057402e5277888e12448f4886f23a949d63a585850a3549ce18c8712a4e311241ec526f8a6614bc37987370da149b604791448e831d041cc878aa4d70e8c1665269872e04928f4c03523d1499e136805ea497064427d807122d210ec00d82852496049a932d02d084d45e62459178905b038425d44e587b220b4272526389d645142b6887f23614986276925f88d220ba88dc071223640ea91ac32b05cd41e6247923520f20f6292ed22100b1496e1ca8346a4b325443028a00a4af0a2c146830ea43f125490f52558326494e0ca830ea2370e6c88d5251890622ba8eac56d23a9493e0ad80930249493621d812524971d0c1a3524982e201da923c4af090d49160f6802ca28b05d4276810ca19f010c022830e90c711948a2441b831e106a255c47b0956124c8678862a487049c920c3990e820d1a91fc01d041148f63ef880d046548ee1e7902aa46b123c91a523980960c3a91bc08f014d48d607580a6965b2cb43058b80a467114c3b084970a69408e31b8053204548c690486d0a45f0cac082522d88ae09bc030522b88ae09b4030520b8dde482a460c8c1024948a606086fb0185489e39d8348a44b166c29952238caa0b3a910d0eb07b5487e31d921d8c721b4290dc08f026643e290cc203040e170c173521790a221b290ac4a707c9409e229843b0a6618ec813521389721b4431d843aa40b014431b85bf2409484642b8876a41f177c36584b6a41b42a433c51258c6e4492905c32d0e49482604a8486a40f009c1034fb99f720b9a065c4a507c903160658013018948162dc91fca40705f403b520189fa1b428ffd06d051201cc0c38183222e3ff41da82cc9117222c43385b4a3fb114c32d8e818ec21d6425c8e810da147ee0be91a2a3f309ac11f803b040e009c06151f78b8e0f9a8fac395106d43d609990f4a3e718dc8f8c26b0cbd47a622391e8a3df123c1ec51ed8eb61b428f5c75f0cb547a624883d8a3cf1f5c3ea91e58e6a1e428f1c3990e821e4286ec5bd21b947863dd8766a3bf01c4021830ea3bb11f425b51db900e109a8ecc5af0cbd475e31b865ea3ab13a428a51d3896603928dac4e92369473e8e783daa3a3213442051cf908221341f351cd875e077c14c51cb8b7e197a8e4c54710f2214a8e3c6f30ecd46ee8dd91c2a35b00e4134805aa247448c3be91aca38b1df42ad51c3811e04dc08651c182fe04941a388370d8e46fe35c849f0a6946f601b805aa37720048be51b9908213ac41751b58ace14528d9c1d901ce029a8d7d1af049946c64348514a35f207c42e51ad886a19da2dcc1e10b71468e0a99142a3331b1c45747458e8a45a41428346a32b077c016518f89d6043a8c2c3bb0599460e0a6803100b145fe27d9122a2fb12441ee51778efa1f4a89ac03b2269455643f84eb22aa04328acc4e9105d4556005882ea29313ac0478110a28b17241f3514381260482897c2892075445627688b8a1e703e407d830e8b7316e42e785aca0db0a248b445418a8220ba824c04700ed410e3198279049d406612982cea01f174c1fa4ffb800e01b277ec04700e129b611f82ce91830b5c77e48bd88a641b23b6c0530ed922ee3609198917300c487948618986218245bc381201d229e380911491471bec821489d809e4122443c4df14d922163808ffa8b9b1c042e645cb8e02172a1ecc3cb07b10f761e583dc87af0f2c1eb43db8796) (ReplayFast.packedGroup 6 0x8c00884df099213544718a1d141a036c9a3820a89a71c9c3768a0d0832134c4fb4a37a1164dfc1508a250046004451b8a3b20d6082490583bb1e9141ae11f906b083227da51bd08b26fe10e4011801109b6137c26484d513ee238c50e8a0d01b643b49a383e9041228dc15f823f132619e423c85f10cda3f82835c4db09a628ec8358a0ca73b137c997c6db265d0ace4bb82a1144a014c1dd90bf08f227141ae918d147e1ecc8108a3a85430a8415981cf0392243c49b908b0582264c85f939d13894e862938768a73f1ba4390539d80a6014403381091a450ace15982a113ba07bc4d5834d273727148718365147d4e6633787a50e664bb2159c2a105663d26166805300a22d6c4e28f490682348c03e8d5c9e93014c02783411a0d2d6e0298f4885434e544bb804f00a24e6449b82a1039e436c5ad890e8543422c16589dd12ee0a840d1805104324e7c52193a1146e4e7414c866527360c4c18f831d135628ec47186190dde0f1a9d0c43900a2171c33b8299273b0e549ce539f92ee2774808939d869e27129ccc9770392070c9cc89dca737014c1c087a5075a20e487f87730e561ccc8cb89c4a7330d9c48753978e5a1dd25adc99300ae019c5ad539580460044103424b855a0af415d824aa1930e5433d42b3809e09c2158c0230022482c827820885430a8415982b10497264c4ee90c912b10446819887f049e092c212800902214e4e18e90a591921f741d64f1fa14a03ba519c7330ee905de0bb8f1e945728cc51553918e6614fc3ba538b8dde4e2a9c7c3910781429e18d90a7045d4e3619682e6a7170cb43935389887210bc9c3c26b0cc1285637d80bf2171282650a8a2f0a2228229c2c811045d4e0e87f880c9e930e548374eb780a6013c9c14e879e923a1c0ba8eb69e9305e40b98f48a707059c0e693829c4b013c0288e871c4a01f479d538382da02dc21b842f06560b9c96786fb0a594e0637a82e6942b4e04286850f14294e06482850b12314dfe02780511a2636e49bec07d1a5d4dee1e783d125d14de619987c312d103f619881cb01f9449e0be912726ef006c03853758dda0f1a9b9c7810316157a8dbc4eb06824d648db92e2a6e308e42eb907aa6df011c016536d89d60d049ac800925294dae0c780932499108e1d38422a5c718d497153698eae1b429b3c47d018d3cd60458f34a6cb0d04128530b88824c2a9b1c28925ad4d862bd848d17e9468e04991a309fa41d49afd2290932030a5f1c7a717c5462e007918aa6bb169c2ee40e781ce15940ec44238e9e0dda210c4210016108c9ac834110124d6e3ec8250a6b30d0409e8110a6af025c0bd8120a6ab011c80753538b8616ec368535183863bf295cc42b25714d3e18c82e0a69b37049a5c0811a6d4d26190822ca68f0cac05e8102a68b16fc22b826f23ad4d0e319825d0682109c42a88070fb204449a0c00925e90436275813102193be60a4856d09d2113477c529590fe40cc087824b02e24a5299fc44b00660f6299ec86f0a254cee1c78290a67301c40ec8043008a448299bc0e1096d4cd62df865ca66705f477e533183123bf2966c86d108a0f5a948c23d059d217e277859525210bae18b92cc81ef034c42f40ef81ee0bac077532f86321c5291cc04924714cb60138015018d46ae01d91ab04154cae85d8716892711ec249532987264c32993c39103360bec1e0531d8c0a42f27cacf951b82101c6d14f959f964c747ca5325879e10ea991c04707e54c762038dcca61b0cc41e052e981b622ba91fc30705ee04128d3c867115543c6007923ea1bf0cc486f83c0a16f42dc170508f824a04841cb8346a11300ec0638e99804e08221f2c46707c938e62a9839f0f1d37f61b3836d06b62e8a5adc25d1bf92a9e5ad8b5d15460d345534b5d96b60d441ab8b5c9be74c745a585f1169132ee13592c896fb2df42fe8b809927023c018811121e201625b2c5d30cf20a3c02384b707ed2d6e5528b5b06c62d92646c47908ee2dea63bd30d1c5d2dae3ae91a696c731dc5b98b63069a2daa63bcc7716ca0d645ae4c7786a60d945ad44ab8a7a12aa637c0d310c122e66a28dc111723572636cc6d18de020c63e4c6d80f602246494c2598be10246254bff9832366253cca791976323403e8c7694f329e403d8089192129e663d808318d929de71e80831be529d62db84b894d303740164a65a5d2423c84444e189c238e46fe80831ca113862708f7500fa3a62270c08900f63aba268cd290106360a267c4cf1c9e10fc72044cf889611147c644cd899a133c2688a67099229a2268c4d10996301a267c4cd17fa299426f8bfe899b13342678a7509b629da267c4e109ba3092266c4c7099a133c53c48b988a222e25e4c37106ae2f22847c083211d4c4603d8e9ca5ef00d497b530fa6224c3a990c4350856196a939c6db24e54c7e456889ea63b182c2fa8c12a63717cc304860d16ad4c6621a93178e121c1c33b531580920fd260fc03b0181306e2008dca880b306460d84051b71306e6d48c19880610346d54a718c2e1c9a443ca71110e306426584c5183d306660d84d71849221e26c888709a23062989c61321514a1e01d80c501860b5494353118c1218342ff8b54a61f4c3c300860b181d4c3e5a585fd168d4c3671b84a71c654c2e274845d10ad14de01f83e68a6314c421585368693))) (q (q (ReplayFast.packedGroup 6 0x4c428a53ff8ea24aa29fed2791b754fee9328ef8a53b4a7477c53f9944a21a477c51b1944a13a42b68143092246c2106c23904193d9e04b81269e730fec20390bf1ece022c79c53f78baa41ea89fcdbb227e37129fac17509da151a9f9c12f268547560a1849123a94fb627a8122a17f4fb41fc804707ea175c9aa8efd217e4b5a9f7d3ef27e336fc1ff8da8a7df10241fd8db0a7db4ed420493ed0116363a9f6cd73081235ea9f5cd45091e36e29b5c4f526d5493e27a924ea7d305140a58ecca7cf0a148b48391059549161009244a7cb081486582cea40f004c90353e3847a0b8c10253e1828a054479e538f82de4e3c0b553dd889600cc09d93dd27bf40bc02c41938086064a9eec4eb0276145a9edc7070e1606242b153d9885610d433053d7808a446a9eac0471dfa060c88d53d38e121c2c02383f6a7a305f40914c9984d616fc11f92a5040a0b5464c53cf82a2052c76753cd88fa12625b4c47916d14f2e09c814b1a7946fe0be883f09ea055c83a8123003602649e38347106e46fa9e4c14b091e43ae02c90eb07b148de225803302720d0491b8058a78f0a140c38076a78b13ac2748d62900347a440091c29fe3117c22e8ff09b6b117c22d8db4a78715a42c08de099333264140828523be33a61da8243059d326681d91690592010c0c38ffc992f3264248848b192d326664c848f19d14f0622d845d1b5d4d7e144939b25ca18dc33d935f05961b241dd878ca77f47a48759182a77b0fec6b84f518ad216047a853bb8e120fda909c45324254ee622e93b789da20ba9dacdb9081636fa9d9cdbd1b86497e274863524bd4ec62768175021d4ebe16d82d702494eb62bb858b1fe54eae038818d22352086406882104fd4ea60a88058a74f064403853a582ae05f49bb9074a74721642a2520189fe48029b5c05121ea056c9b5539b831245a29cac0170056080a9c8c8af0ac54e3e0498126a6e70e3441b51dfa22e477a9afc2890c6e037e7e0912f0cf60b24165916901be0e7c1979014a6b31c2c070830ea54b1c24952534f864e4e3a9a4c3b5059d4bde24792f6a377035c88d517981ba45e28d1c153234546de01a91baa0f300d483c4dfd84aa46da5aecdfd16b9324e0998c92a533114c94c52638262498a835c44720d54d1e2759358941304a450442b1a06e0ac298dc59926e506663d48198884300342104c1b8806306a978c3fd25e137ce98d8df2a5b70c9c96d52d18db24b428e9c04923a545f613591caa087096482149dd806a45f2442c39113b903de25f80f68a6f17a4442446788ce14da519c38714654b7e36d934e94e31bb453852c186324b7a8c1c44f230545fe0c0917ea29304dc8a448a78bde229a953c195073a01da031c45500c54a163e39104a4ef036c87645b98c7a16e2887c70b221d436637590d8a4db18d41284fb99f720812431c3ff10c548de3f3863526b5485627a81570a6546d61c78296a32b13a42a3517981b612c49af516189160ff499f51538df2171286ad0d50ced44de0bf83af03ad444e2de86d08b4f169c30a9002a207165c29750f582b644da871c14324ed32566738c8b00fa3252866d0f5091e2014422933ea18f09cc03650bf87360a42852c3390e4942462239178a0d7122c8da501d807a25da808c0af00593d2628e843a9d6f264c8b04e83a41618b273dc4e90a2d38961e891529c43004c00b9075031e49325adc45502ca024c27a92c125592976095926c9487029452e4a3f82b244ca51dc12b246d28de3768720944b0f342748463105d287627d92a6941b11f425a49f789d2497a4f3c40310c527760e2930c938b0d0431a92849357024c08f4993879e012c8ca497788c648524acc053009e384a07bc53d01ed02f637d80bd2469250605b8eb6910b08543368884926f1b5c302892786461c4a471c3230c161c6245bc6650ee51bfe1c39390856710e40288e8305250a8607081a0849744043bb41998daa182c38940d5a11606649ca826b01a908b63e483332041066606a8439085e197c06a8439085e014c16289dd0cb607bc83989ab069a271206ac2a1045a249c4ee80d5035606dc49b88e301ae444a06ac24b05360a8411682b31356249c4ee831312b20afc4a08993126e0df40cc80d50a72290c37f87a5214a22da4acc0230022082a4a0c2bf1326019c4fb939a84970a841258e2081ab014c028819921220e7c8638a1d032e289406a8e250996238a493c05121b6264c02790bf138a249c16282708567014415989dd21b642fc4c989c503de249e1238976921f02dc08042b383de25dc1b4834f147e438c4e2422d85424e5415989dd128224dc49389e7272a0acc4ee890f147e06ac4ac831b056e0d4c4e2901116b6290c4c9879b04220eb441d88110459243e87189c5141a4b3c487494185424e540118011056627744a0820893cf008c0088208928325044f389c5141a035c08080b7121f0d444874a0d80a6238c0db83411aa90ace4ac8053009e008c0088051041242fc13889c505360b04169899304220e0c159893722060e440cb8a1d019a035c38188e3064240749a442b3a17e271403389f7034e06b40d282b311c527de029805109a70d0473d42b3944a243c05b90cc854328dc4fb8a3b05420cdc9ca42a193ee28ec51b908b26fe0a8451282b309a608fc167908a93ef28dc9bf82a1144a) (ReplayFast.packedGroup 6 0x411c9df884b1b761fa49d2805902663572629c2e318a54c167899400a607212c3f4928d82960162931cf1322da000a62bc3f918ad39ee2b68e7aa4230cf492751ef868204428e1c15727d946de24884e9260946560b08530a303055c27a93d091734a840388dbd02e205f445c84ed1ab9118e23193b6a2db02146b94fab9f563f828aec6870d2e3f82898c3d303c200b2893c2d5018d3eae1ff8faaa24722fc3b950798266355a3fcc0871ad9124e07887f909254156193830e9e2702240014ce19e260ff47884c57a806011c80793b4811b13ac8db400399c202340018c571aba216642c912699c3315c01c808d0006315c6708efd20aa44c46c38449079601d4a088dba99c3000c82a8c57011a361c0c48171089244c41e582631b7a36ec276813d0ea20d049a18ce1230141560468dc0a08f00d48f74feb812a126279cc59709de457262bc08d1a21314e1388202947719d4313408d811a101c6c4869d1f2921ae252930323852166007884382fa01c22a3c0710036030419381d2894b13ac24881370a290abe17180c4811b000c51d808d055e44cc34e82af811a37a43488d90811b02346c880391b12449c8988d571b1613ac2bd848b094a011c6c2845b087e0f2c15744a5891615ec21f83cb2542363422e82af8c6620bc95488410c8e0f5a046c69d1b9a02340078037254201c46a78ddd02e205f497b845d0ade359c42084ed10b212942a3408da5ca01cc6318c6523be0bec6e691272262359c6ea84eb10863774046801b007a011c1578db3109e25da046c8431bba11746e691311baa15ec0388171011a21dc8ca84a5894a50cc2538db2908744c46ea91271ace13ac972807318c631948ef82fb03124cc49508db3003600f422d82af109e0f9c2e386a5224637aa157cdcd1baa122c2bd8c6518c610fc43588430a2a0abc09491351a9d158638587070ac1307603992e505aa0c9c8ef408da5ca318c632807323be200c42191e91a9e00dc8938d6705f6057c6328c63226a02349a34b5b880e344a51dca3b1a151c76187820d0e3a189a59ac341154928ee34e8d1a911f1efc842485782fa4c1a2e6c0bd05ce1bd4298457780a20f3c96b8efd030e445c10f8225221e0fda2b9c4eb2685144e1c783be80073ce42bb800322d9139622483db20aa19321d2c7510a2509de30983f681db009c60f40e98c62119442b402f891e28ea001cdc11b0e50046dc84491ae60f2c0748003000200bc01a8d4501da36f42b988651b7613a424592631aba056413a84631b52011ca19904722f2477213ac63327fd03b651f8d5d01da36ec275921110d2093643f934681db096431983a5106240cc9b240e99b7211246b98b5b083a3fac6de84630ae636a40239433094a2cd46a2928d24e2139442480e901da1f646d4804728664a3488783cf00a200dc01681dd1b7235cc6de85730cca314c62b8697049a36fc139827504ee174c82482f301c2223c25b85cd08fa307483c859ea51b00dc6dc8489091641e46dd4feb9b723fac4248847106a40b490883a51b75484684881430262351451f8d5c96b735cc9088dbd08920f2c01c863316b6210441793b709d24ff46ae4b5b9b7211241e592710912122c9f58b5b1b7548466dc8449079618cc7f58849108220d441784e7074a36ec2bf84eb0d3635746e28191147e1df46a294390ac50e9601c83a524f235721d2c3a508aa0964224812b025e0d046a2869b06ee05946e2874925193fae6dc92710912122c9f58dbb08aa13bc0b2852f0d3616546e24b5b96b63fac6ae516d8aee344275bc03b1d6d15de79c9423285250d42bb91338d0a364a83cc165208d162609e936c8aef50d4a148589008e311c6b68c49087e0f2c02880390c6641e46c6845d0aee3624a1984a5221e2cd490889931a82355c0ac904708fa12dc17d941322f141e60239433096612bca048047188e312434a86991b1e36542e9820d0efa41e433b871f22d91626a1494351ada361422d843f079618cc6c484110b121a646ca91331b1a129c59a92111a82355c43281591b16167ca1dc14915c144ce6c486331ada0f2ca1d8d8b091650f489993fea87b36246b68d41093603fc0758a62a87713bc4328595238a3504a1cc4a516694c268f4849102864ab69848846a267139c8998d8b09d64ab2899c05108aa05948998d57068204bc4818acb087650de3a1834aa55b4ab46ab5435a8523642a19c3f307ee174c20c54318bb60fdaa17c41907e9411e88780c901860cac823542d89124222a14c08b285150ae2b48d78a8531a746be528d89de4a32a13c02701915096013820aa55b0644956488b8b4a222c2e55423a846342a8b6c6270b8245b2a11c08b1a114fd61e7840ea4a7064477e521189da48449fa4b3581d62cd283cd25700ee4fdc929412b811e04ac83c410d800221fc08654218932031aa0fc391077950763be85950fa9506e85d8712a8330b5416c82089ed3116c22e8f689fd713b49f94b35806a123c27242afa5ee47a47f5429f855e0a7c59a5417800e25daa0ac0d7061d504e20d90f4a82313aca07c13d2685503634a86851ef93fde34886a31fed44762bb911ca817009c1015409832a501e14690489d6f01440ad90f5012603240c6818f1d6d4dde0c89377024d50161ea8518a8031a1c6e150bf89d6500279cd0bf1e72500e9788da8a803)) (q (ReplayFast.packedGroup 6 0x226e1bb825f0d0632a4208874b0a061e4c321889b0b3a377c2b587691811226e1bb825f0e961e4c44a8033113616bc99f4ca98e9622549988efd25ae05f41448ddf0ad64f746b4437786ee0fe444a8ca91b574d542664ca986ee1a0c60ecdc3080e373a266d2f12806101c6d543778f26225411f8377051241b489792e50d924b5c9cd82cd0306071400d800f085a10d431f83b50382072425d878d0cfa1044384937523fe30742e086110d9e030424f84cd0d3214bc7e24377847e097c44a803308961a643418fd51f9a1d3434b8eeb107e0ddc78d489b847e4a84998800f003a104474182088d930a249cd92e5262e19ec8ff86c90f1922666548cab061d225644c93051b8a4c149b2825f1d5222649da823f07f200cc22594030ba6403c31986290c56006c00785af24161d343268895113621143f483dd00b2122409480c927d54dd6314862d254a175439286bf061d4d969828dc3260a22643418dc4a68f1a043418fe2a46b1be491a530780fa34d2981c40726f93f26981807d0d2e3f22981c07d1dcd46e68dc91e898bf318462f830ea4d748e425983f6a443136438b4ef180fa36fa761c1511de13aa644c8ec300fa37147548ec300fa1a4e3498dbea3a31c1c33e4ec39d863aa444c8eb30d263ab2761c8991d521a5434c8ec2802b009c00a80c89de7052c0a88ef2a26b024c89a48359a8a4efc6dd4377827201643f3883502220d04139926b06ed44ce963867aa03b0b8c91c4fb789ea1db487a4ea984be3edc754807d24413aa67db88990066112c98193651d513ede9a38899260a40746dc86331b8a03ec01d823f00663edc6d4874d26ce13946dd85af02c24dd4316501da76e4c149a3823f113200cc6e2874d203a171c31984e50b5e18b49059307210244cc8e88466a76f4c146965375a4161c9410486ed284d4d1e44c8411260a48849a38dc51f6f316462a8fb721314886019844b27d648846a25347882237143a6901d260f174c84cc6831b85407601d823f0066112c80e4fb781f203ec11f8fb70ba64264879923920f5407631984e50b5e189c90591330412212c01387e9203a307a982c07d11324c0e34c8d3aa03b04a402c50198e0a1c1c3ea4899a03222646df901d081636e28acd15903b5407644c90191b7e407412f85b10066112c93183daa03b097c6df85b10066112c1ed884b0fd20eec02c8dbb0252166c0ed9347203a14c284ccfb72131456606b81d6a26f14c40ed901da6ea1f5a80cc07d11321a5469a4c5789161244770489984be315c44c823f203201f462c8c55203a00cc2258dc30b360eec13e9137059940761fc823f203a500a80ccd2d080e34ba752d201024d3a8e7528ea907fa3a8a752c40707f63a9244cc23f0776406462b915911324c1a8d9d31b09660c3a44cc23f07760b34139807d0c6600cc22583cb1b7604443a881511aba01643f387e10fc622643ec93b30fe2193493d8599143a06041ea8009236635128acd303077608fc16682730066112c1e5863300fa36ec0a8811100b235743f0917f1b7a11ac8ac53039a6218cc62b823f077600cc22582cd04e61d440a8811100b2348c3f387e522fe22648168d330c9a13a4a024c57847e0eec80c8c56a4434c0c9384c57a4424c1462b859b047e0eec019844b059a09cc03e91378222357427a815726ae076c89b829905f24ea49278102a75320dc92087d298af16e411f859b07762dac019844b059a3edc139828300fa316462a8633022212e462b8d5ca60b08fc1dd9019244201f46dd930526db122c6dc53058066112c98253678066112c9319160a44308fc1dd901924424c1e9838d2ca6cb4f2473953478e924cfe31984e4a60f1a1469c5221a44216e411f83bb059a3edc14182730b362dac019844b187230ec25c86330222348c62bc15726ae0c3c8b2871f0e92315c2d784e4a44308fc1dd901924414c16938926390961fa49d452218066112c698815100b21f8c4229271091634ba83cc5c10dea081280ec5d3201e18ac98a804b0e3e0c3c143877f0cf93c4e879928698af28ec3ea4111868204e408892fe8aef088c10f4187806614b42998489025243aa099cd510922375a001c1331b2204cc6c4800304be3c4c0c38c570266000c203844b0066350497b93bf1096362c3f493a520f201620c3c00304be00ec62b84070266000c22583cb1e26312462386330d2a363c80e804726623bf46c68187030605f410685771aae0b8c07d93b9108244ca80ec1331e26000c0198c57080e18cc34a8d8f188e312401d844b0796361422d901d00e64b948ef90f305c609048998841109620bc3f484e700b247ec0948d570a8e4ee40c48d8ca267112c01983db267e16bca16501d98ae04cc8994f1398ae000c09987f898af04cc6c34c5390961fa445cc14500b11a5e22580332791099602c85af244107760ee923682673c4c6e08f131b723c4c982800304ca498c099869718a6011c45c4c5398ae112c6de8d451b52411c420884d203a22e234bc03b02664c149318f1318aa316403992e523be43cc17d82e30d2e011ca19910f26ce12da34bd30500063c4c931813300e6315462c92e523be0bec6de8c5704ca01542088da90976129c1388b7882673c4c9828c5700060994931844b006601540c492a122d2064c9728c5518b2003c00e92570d2e36fc1068c531a8a) (ReplayFast.packedGroup 6 0x493c87a8397068e20dc31d865a847741547ec825b1a4a08ec22580331a62122c271d26307b108ee6968161089600cc61d8c3904760f6442088471096213442d87e900b22de4208908108b63edc2db85bd097204e46918a1d249e43d49ab8d33072e15bc2538ffd09c644fc1f14fb782c2114c94c8d3b02721a346918d39249e43d431b8397106e196a5bcc4530272348c0298a1d249e13d491d8d3923c61a3469d83bb0ebe166c3e9423b987230ec0b08453089600cc24491630822420422d823b0b5e16dc2de83db0972212c29785350fd2165c32a80591a6604e42538d2316f24d5c25d423b8912058422580330e9618b4312823b0486171c7db8d230272016457387e1098621341f15163987230ec0b08453089600cc8b185af0b6e16f41ed84b9109614bc3f4859b00b234ec09c868d1a4634e4029923aa2c705843a592991a76458c11f86269f6f05840498fb6a2c7174c882c68d1a711d2e0b0929908a647e407d9105252e1d2a89fc5c70e1a18aa89ac7b117bd403e3a7851a9fb304b48078fd8a24f024c0a980c0a0ab021c696500f80fa37027ecc12d1a6d3aa690587250dd60822741c30f19520b346f0c3930cf532a61418ca899fb0b6c8934ce78e121c143154ce585aa0b641014ca9850e0c3a64fc0430722093a635d1bb00e1314e9b38d7497c305cc5e348b9824a026436848359ffa0b22127d2a5049d1d2e81087250dda14d2231c03b283200740219162849f082409fc2d520a904b60378033089604b409f8d731b7e16c41ed884b0fd2097c45c413f825a01bc34a80871af504b60378033089631ac6b9825f027e31ac3a5824f106a41246d4806f1ae6097c319812d1b7a00cc22583cb028a01643f08463144a357487a8dba906b31ac0378d7304be00cc225813f02e231ac0378d7304be04b46de874b0066112c01d814500b21f9c3f087e30fca1f6443f8845205a2f849388ef91aba12246dd809302b6063406180c905c60412127cc6b00de35cc12f8633025a1d2c019844b079609cc144824f027f351409f80590fc621149f59270849f22e46e18dbd0fce1f843ec93b324c2093c6dd92111ab904b63a5883522d231ac3a5806f1ae6097c019844b02e206446ae812d00b21f9c3f087d910fe2f1a41acc6b0e9601bc6b9825f047e315462c8033089609cc1408289050a370c64f819300e20c3c62982e3106a140c2778683022244fc6ae924126ed314e00e800f0066112c10485af18a60f6a64fc2730066112c0c8900e98d7021c3a58c6b047e0a240378c43188a31a489782cd0086416434c8d8098d701bc3428d7e98d301149fb4be182722f1e1a092f50012042a44ac7c724151d2e44a874a9137021c6c0489980fa34ea44ac06f03391d2e03786c99a5a0dde03c8d7280df22541bb92d7099a01ba1bbc37700de11663a593b486ef22541428289050201bc1fc864300aa08fc1bb83bb14da094c22c80330896133413993d31dfa4f540be930488b3014417d82fd0e3e46a49988efd008e05f422c4377912a0a241bb8dc50d0a37b2037c6c9112a01bc836818302fa0a2496b92e500e600cc209889907764614165825f047a07cc8378633113631a42d88be109ca0d4c5e34c6999b633748ef489b8d2a317a44cc6c9112a01bc14492d7082641b40be92e500e60ddc44c82cd059608f40f9889b20de16c434a918d178d22661da8c9f0d2a339467391de8d93225403782890d9208fc8c246c9912a01bc144939b25ca0ddc364863f0f1a19f43848c6b23fd01be0378dc300de226434a8de4913301bc1bb8899047e46146f6489980de0ddc44a8281047e37b444c8e8318d2319c7548894913308fc44a837704be01bc6f683bb14da0a14140827300a2190c019844b00aa4cc477e804702fa060c22c8111113111661e7871f23ce166c0e38459067607a40fd81fd05c600b4313809b0ba21b1c24286410875327e1dd83b5113733f467f911680df226c44a806f27364b5c25188952736327c340844b079632a244dc89500de4e6c96b84a3047e461444a939b06ee226c64fc17d22d1226e22583cb1bc2226c6b5426582a204e478a406f84ca2254139803304be1a04321844b00aa0f2c64e868519b6337464f924b00de3f6497f8fd2993f00cc2258c9f201f04446ae4c9f8066112c34a81111ac93276342934684cb08fc44a828104be44d480782650d0a3a0c64e8c9f0e121c1466cc4110c55327e44a8285050200cc22583cb274a477c66b92ff19b132761398033089632740888c9e993b112c0198273193a3aa6142828123bd3a0e17e8e8284cb0eec11f803308964a840c48599001e40640eb8ea902520994a0c500f912a09cc1bb86430066112c02a83cb201e492c3428fdd25fe4e947eb52ffa4be054497f524b80a2492c9d28458a26b08fc44a828504e6097c1bb803308964cc49e98efd02fa403c1dd9135260a4f5264ec11119394c160888c3ea26b1c7c34291e70b36071c19d82e31069403e019844b022235aa037c59b00dd3a0e38f8e829d530a141408599257a477c208833923513a0e20891a88d27054c89a43778d320ddc3494ca99bb6359444dc4ed02724d0a3a5c409080e372a1bbc377112a1a0c26683f926aa30721bbc3770e961e4c44a8033047e097c3418ca90822226c144906d25ca1b2416681830c5e0ed427285af26e9)))) (q (q (q (ReplayFast.packedGroup 6 0x3f7682b8c629b97310c0438c348d9b190c62386cd0d7e0b6416a82690072372c2e2820a9b9709a401c8dca9f7b0fec7ec4dcb847e3392661c453247504ae203812a96d70a2431b867895bb13ec9bb49f795ba0d6456440098066112c12d8059246e1f84004824c8fcb096c97f45d1889e112c7c4445188a648743b0865c881b16f490943dd847e09ac2df9335040a18b43b0938c831b0634203840d1b4106366cd84091b9500be6cf84091bb5002e34281dd1b5200bc688800b1b32099c0a2845118aa011c9e9812d00660f741fc805926460fd43f28db9096612bc2e885d7205a1a0c6e29059031a36ec245857f1f7506362ca8b6b26d2330a005cdbd04ce051422886311b320f2c096803307f201643f0800b13ee35740c68dba9d6f011c9e98237047a3ada005c87f24c2002c8a24fbb829240ba75bd25500e1330e3eb87d30e3e1e04187418da1ea063492782d727a64c8c25b84951d6d314e8ee853496ff16a42ef49c59fae15b47ee46818e3e0cea017c685005e34446cc83dda76a04b2017c681047e27140ee86651a8a34446d48c5918aa3664018909904ce0164023812d1b8a1f8c1fc87f1108a4fac6dc83dd01d600bc2d78d5d0c5a1c7c9d549c588923eea340d3e90282381a0eec68103ba271401b9267249635ca4e2c1dd1ae647e40ee8d091ade27146be868107be1994938825b18a635da4e2c1dd1a1235cc1ef8d6f277a04b242dc5c916fd07760ee8681006e499c42d91bb006e499c4328465079a1a146d18dd518ca318c21f863502922714129805b02b2359c1a088331bba1a340c992311bd5271601b92670c6a21946ea8c1b1ace13ac1a0885d138a207c004926c983705648d6485b83ba1a0401b926710ca11941e68dbb1b8246b47de81591ab907760ee885b1836330a42dc1dd25160f7c0ee84130d0219946888d991b7e00ec42d51db899a36620eec1dd252e1a041ef8087246608fc01d866504d616fc10381e123b54a5e6888dbb1b32096c8c7d3671b7107768c781dd2517021c931518f8cca0f7c34081dd24e2463a53ac5bd14e949c6229803b047e09ac8be85bf0c72081c8edc1df0bca46928c7c685010e346a822c3fb0259077634083df0cca34446cc803b03ba4fc42098dbf10b704b42e48dc104d62dfc083d04526ba041c10341dd807608fc9458dc104d616fc42d820704b607746ae510382e2463a431c44b220520ce27691db27611a06340883320ae218c925c6851af9218e41990570d02218c3428d4e90c720cc82b8681237620cc82b868110c60fec8d8c6851b45218e419868120ae09a444e8455007208fc67291b11b463754632868d21c637ac4318ddca3631a143404863832648c2340c83320ae218c3404cc387be4fc46cc46819b821a046df48639a8a35cc4198269007208fc672889d08aa10f48d6905723623e3c6618f8910c6064c91886831f2546c61348039047e339444e8455087a415c62c8dc11b7618d48d88dbd03261a0c6e29231847e48c2431c129079a3e2c3a88e7a906720cc4318d108b9b0cac2e6486390660f7c332924b1ae636fc2e48d9908264fc40968dc104d618d4431927126ba2dfe12d8b7ea4e309ac8a78dbf0d123712431c44b1a8a11941e68dbb236247a46de8841109a20bc43184eb007a4e9c6ae524b906649c4925528ba5e204b289fd13f0fc549c6978812d1d763702925cd99106720cc92592638d163462925c8331d7648ce3428d1aa46329b4164828120b1484627d81910ab920ce419808723f31a2c6bd483390660fec043812d1d7635f28ddc6850d16378a8a7c75f0cb929760ba8a5d09da453a8b1d3a71af120ce6b780871a190dd641983749c431154028927909ea0574710515f864608ba817c7510a3539ee92f88691cf501ae0a69183205e01aa8aac4e90c664fea649c34119253ef6275844d27e53eee22884431c79199e33383e28977455443440db81b612ea5e3c25d178d3eae7d583fb08123ef2639cc731fbe0ffc7d44c7387f610247dd4c7198e631c4187514f900621dc2a4513f908a0f72881c43f088e392a714c12f1c513b2e09c81511d95427e2778453089616543af8186a103160c9d650558b0a3f427fec6c1213d3f26093816c9e4b05140a58d3e84a3114c8af410b8216043c004842504a13ae609c81511e4939de34b920690034a2c0924697847a08dc18740e7a3d2211c81687f30922200404784a502e2039c053423b9cee1a5c11d825b1f9139de34b8eb90d2e08ec1bb8e769de301f403c8ecc9d7709ac75d4e79843e088c1874697847639e47788d450d2e36e2778c07d1a421a5c6974e799cf208ec1298ebb847e16fc9f2933485330be414c4e79847639e40968ebb04b601f434b8fca9d7704b403e8ee89cf304b473c812d1d760dde12d869684770ddc778823a89c73cec9b38f3c85330bdc14c437786ee096c7fe8dbb26da112c01984e28edb1ba43b3474ba78637442ba8dd887b31db4090437784760f6403e837687b33f642df825b1fb2112c019885b1ffa41543f1884507b2122411f874aa0ab112c0198059027235723a5d2a502c21d2c313862d082217441f48c5520aa10dc21a91fca0ab114c91985350eb248c27fec07d0475107620e841f230d08ee11d8d349f6f13bc0b09102847708ec6974c3b889600cc0a893df16f31d3c8a7485b88a6) (ReplayFast.packedGroup 6 0x4c3c8028709171e3ef480883ed0bc2178c31e8e82971f17ec8a18bd521960d7c61846078bf6450c16182c503ee181c5ea8ba1048e2e42487c1cb121d181e1958105046e07dc16285fb06560b540e883af03960eec80a8b89235a309c2f887b3171e2c1c02b8c8a8bf70cac16a8607245e0ebc80a85fb182717a42ff85fd1825303e05b900a96af2d5c6078dff027a382a607c13521a52d5e0a58eca8bdb17b49654b558656040a5a9c2e70d7a026a477c15102963b7a307c14f1c1e1a3470346078b5e17ec98746038bb6104a2fdc5e7083117de48a860511dd17b62fb85ed0c0e180c5ab45f78c1e17dc2fd8b548c1f2d4c3078c2e981b30342f98609185d303660785f1181917be58785ef153d2006400811e9f7b08847de4405879e179c20a840513f217a44fe5259879e179c209840524b227e2802d3ab200a4ec461751e586560b541e792392021439e6df8d3500fa34627dec22720213e667ec90e696933f4c72d8fb31f7a3e625a3cb49168e17d43068c0c968f2d245a385f316a52d262f486010bfe2d228a1c38d262241748a14cf999e632148f28cf8a6234c4452651e584ce1d445584cb3996631d40a48c80996705440a28cb2a2874fb41c691e5228641ba8f2c431085647929fdd0110862450c6b053f7871a0d1a542ca8527ee2bdc2a18b04a7ef14fc29e8afa950b2a1c542853b151d4fce022828100ed4fc639d92dca7db0cac1c682e726231ae41a34e2d9c6a020c6fc4a779c5a29dc04493109c5b38b47ab807d1d154fae9f48f630d0a3d5a9f4c69d0d0e3e429f2c04500ed4f7e1f488aea7bb19b4445535b8ea2053c2488af298bf0cac16a830f18be086c10b90118176404290bc21b26b525de1fe906b242e25da93ac44d24e94f5631f843aa79300e479043db88960f6a073c44701cd4f0e39090370dd2196a125c24b07594d6e10b802ca5671b5c2fe87128e7b1cf43c4502b8c664d6a77dc3cb088e497a14bc219052d3a1e028902a81cf04dc0734e7f885a4aca0bbce871df605dc73f53bd8d721b1c82f849e9e1f0d0478753b9976e0d345f5482d8aa220b29dbc6cb0d8a14029dac44709164b3428d53b38db2136485e53b18bea2d529d6c5fd17532ea438953ab8c1617c42fe8b52a6fb17a49bb46198c3243829bbc66b26b94dd69ae936f8cca401a9b6d3ef1b414da6337860b17523f729b2c66f26bb1dcc35688c79142231a359c66d0d5a227c44688ad0b961acc3894f2986823ca28f2d06f068e024c27f924c90e7216c4395113a226196a88cc85b10b9295e0aa805c9487295c0508a4294af295c0518ac4851b0a3403b4c67911a227a5d4d31f0d592e8e10882a50465198e2fe866297130b54194830e970f0e748f2436d970e0d541b7836d15ad2e1e5c38ac106e62ea25c3c35d06b62b1a591c36f06ba2e8a590c5392232319a58fcb1f170e2c842a18b8c963f2e2458f853b16452e2629e853f17114d1e1a7836906c22ea2435c44710d53d663d08f58a27f112c89f51c588a64712095c43f025501ae227806a98d308e463444a5888e12928aec69d22b945b6044916c8ff302243fc4ff78d3a3fda99fc69d28194c160e0941ea23b068c88e4f518b063d4294bd3d327a90236223808ca4d3165c94b45ad8b7616b2373c09324d10b8637382e08ba311142e84f3983163ce297bc40725ed4bfe37693cca4a309ac99a4199864606624eec44713b9477607091dc81bb03749284caf988632ba66fc6c319bd4936029924c917b406445e528380764a0a937c43524dd4bee39e843aa26b44d460452f182e604362bf848b088e13ac84892fd021a21a2958c7790ced4a5e27792e0a51701cc97291de87431e1c1d783a08b6f1f843f1884d108a119c2f483da881b16dc20645ad83c217642d652718ebe4f648e2526d82be46b241ad12f00860a249f38834a37b057c8de5261a25e01cc958524b84de197a91bc67721aa467a8eec55123b9039e01a80e6a4670c1c147523184c24d9a7aecf031eba05e47455225989e0a42619c7b518653de63ce87a50f2e2fba619c7b118653d663ca879f17d53b5e7ac8f7909223b5a8eac2c3065e144a89fc033227e01628e4c44723a919ce339822516fd47163af9224a30f0a248c2517790be1e2a88ac1910abd43be2cc917690bf114c42f45ab844216ac2f0502f88d6129c8e483e49fd3027c96f4fdd8c1649ca5aec3330dd62b263e6872485c30c5c05182e0954f2a9c5ae8ac915820d3c5614ac986c20d545644c2d9fba3fa45f487a518593fa63d187b917e13f763da87b30f3a2fb206cc0d701b201c2633cc671fda15a47e74e339eda38cc03e8e9098cf15ac2ba8fc498c744647f78fc70b023fa22d6c6390b59317e18592fa98bb13bc8e290ef2279313e81d839b00e115362a6843a987b114c3af92c89873120c06e809a984b1bb4392485b9016207c8c34843871a1d1a361cfdd00fa30e47ee8089188e3f746318c4b087e310c16a91bb04d630943618413008e4cc48178efd1086317401d8171187e30f412d91148d874d7c3618c6705ea0c0c17f830118be487442d8c4ea43b011c1fa4fdd9fba30d28fcc6bf0d9e0b5416d8499019146ee135823f0b7e08128a2c7250c4d0b6616c82d50076082284cc45720c140be02882d905b60f3c9b74dcb8c6e114c9624c439886022c6e586cd8d9a)) (q (ReplayFast.packedGroup 6 0x2ec111895903f61c2c2b08a8519d51b06478890713e61b645c790bd0426244a303d37f0a5e2d5405d89c1235a04040cb8251009a450c05e832b05aa2cec5988bd70c0e1b0409f8b2f166a32825ebc23f03ca4fd48084b31a31604141d78b3096774dfc386829b06560b141608bd713e6041455783af027d2abe05780bb132630ba4f9c8f711e21b24483452f96aa0b9419589f30a5e1c924f9d37f16aa02bc4e081972286245c91781d1075e07141dd8b0115162cec0fe9245155e30c40fd813f162e158429f89f298632b54111824715752cee16a804d04a2065c4e08b55245e0ebc598891726fe02ec8d68b3b03d22f5c09f91e5185f3ef4613c62708292f5e9528cec96772cbc5574b31847e33b434b4b2f8d8204fc12d8c7e94130cac5aa80af20ba2e440fe80bb0ac225624f9c7a31fdd270608081cb016e05a40b388f388aa2272080c101181e46b2080d1430656040405b905b13550406195810106560b9c37c86ef0d721af435b90cb032e09441fc914305aa07441d781c503960eec8e18697223e1e344798fff04a62a145708ff31cc63bd49df8f9a92b30cac09f8c5f0aee0b224a0ce1d027a396a0cbc19708320942499c1290b9a2d5a479d207023d23be2c38d15027a341a2c3c1510b0d1b060ef82068c1f23cc0a881391945065e11f812904a2450c195860f0df218742df82e7032e0c2436087070bf623bc3b587cf110a4c344d591ad11e624cc0378eb89267054466248f3861a0c24640813d18e123be195823f0c1e1be40cb85fb0d8216fc09480bd0a621d94297c3bb020910e621484310a5d065e195823f0c1e1be417381ed0872065c12882c9071e4794208460f88720cac16a92a50c1e189c3778fb92416077c82c460f966210e60948251017a0b1491781d1075e07f48d684390a62106411692a511e510e60fe9143009a09441fc82c1245e0ebc0e283bb08720b14905860f11de04f464088f31cb523be1958e1d11de31c2479c13f11df189c2eb84108c1f05449179143009a09441fc82c1075e07141dd84390b0f04e46b044398252470c09189ab223e10d48cf9169235a19ec13584390b0e053c7258e5f0d3239722c3ce0b0c1e384221cc23b11dd065e0948251009a450c05e80510042013c029842f086e10e40f7858703a2065c4ac8b2f0a6a1bd494287cb03fa09ac98685a30c4e1d941c985630d8e4f7a2c3c439086e10bc029804f025202f42978e130776161c13587688b0f014c0278437085e02f4094852f1c2610e40f78023002200640268a091ba60ebc1608251082207f49b8824e887304a48a188f3065602f41288439086e10bc029804f172204a42978e1307761da48be841884a309444a091430b0e240423b88fb00a645ea2c3c251128210dc2178053009e01348a180bd167610dc2178053009e14bc70981c50776161c4f989c1126611dc0848f1502a2385a2c3c04f26fe2f5c613813d1bb2161c7254c2780a6013c70b857b1c312f5e029813902a235742c38f26967707444ac8b2f0a6a4a1459d46c98422457c19186d9265506760ce86c897ab07746b84ba19a0634440408d08972704e40a88f22969307ec09f870b0ac233dc642825b163d2aae5558acd06ba2bca4bfc18d08b23e321f6ca8900ce2ae2128c3ed065648bc17383bb24162cec52681d1038a0ebc05780bb009a450c05e82d512fe09ac5a4919504a21d6427892b918c24d4a5a4c26b16760b9c4d591ad1692077c4c9936d172608dc103924504460b225c9c90312e20d6c4dd4b4983f604fc7fe8cff19e6329c642876702762b824bfc32b245e0b9c1dd920b1676450c52681c5135646b41d780af017601345d0876912fe0b041618b49027e33cc6538c85027633e25a4c1df0446081c89885c492ff48bc1dd876906560b9c9058b3b228629340e289ab03a20ebc05780bb009a02f44bf8bd70e1204fc5ea8fbd172610cc33d497fa35a07ec4c993f317aa3e645a48e1d027a25fa5ebc769167619f45c98bd5027e33fc6798ca7027a2b825eac99326d92e4e8d68b9317aa04fc9f98f9897ab33fc67d868d19b92e86195922f05ce0eec9058b3b149a07148d681d1075e013405e91950eca3ff49f990e69727399464e8e66967708fc316862b03fa2cc65c782c8965f2cbc7148e1c965f04e40a28f00961f1c1438387ce95cb16fc3164ae1939a1ebc3cb8b04939b2c543d98b0292ff2b7c574850b15c101362f3938b009917ce2f98a95120617d47de8ae48be718342f988f11f7a2a722efc9930bbd246648c860b0be22a7248cca9f0bea2c3a0cbc391032d23ce479897f139a0d6c48c4801877648ba303c3af247d121e24387470da117ee0e8922e83f71c1c1c9813e809b17ec3038801165e0b240fe832b200a07a40fd80d5261e01341138b3120220fb41734b318c16256a1f6c32b05ca040a026c7090bce0cac09f8391075e013408080af226240441e785e0809b0fb48b4804c965f2004303914305822e3c80286f9149a182c2f88a9d165e0d6c59d48018c0e20045c790050df229345984b8f871e1c24112813e9663200416086070bce450c19582d5171e2e845c985f516612e865d085f5161e0d6c5eb4ba1953e0d6c59e4b8f8e1232a481c48018c0e303c5c782c8832f20040cb4b9183a204125c7c6070bf6179c19582d503d207f406a8a3d1612) (ReplayFast.packedGroup 6 0x450c05e86ef26f21f2417381df01764e2c2f785f3090e040402285f7054e0e141f68ad716322a84581873307060a9454343ed8cfa0ab43978b0d07da19bc74d438594fe2acc1c287528e5f191c36e82ad27ba2b4c5898aff0e5e0e0c54345f78c5207f402d8a648be70c1400c82b320f517be0ef830d044e422c24345eb8bce4e2c461832b009a041418283bd039607140e880bd0bee17ac5c793e50bde17cc86545ef955a14c43cc85ef15222a8453e8a970a1613540338eb49187179c195804d020a0c141de81cb03a202f437c82e727161b042f9c5e7271617cc48c93f51f79035648880d5005921d64808903005917be3028b0b15722a24577850b00ce17ba3cccaf1162a2aec57e8a9f0a1617be1528e928bd717ac2f78b088bd71e6454d85eb15391e662fc8605160d17de2fb80d484a319bc976413f9a1245b43fc8f2a820b041409f839104a201348b48a6481b714e406d8a848ea72ad453f8ab3157e2af455c8ab70dc61cbc29f87990a164e5c46188750c8e1d4a2bec647118e1aa2269c4d50f3e2aba153c61d271507ee36c86df16290416607810508aa28220bbc32325a104162be813f07220de412881fb228602f408286f5259e48b43b4876b0f261f2c3e4872b121e2a04269817715062ad457a8af1152e1bfc1088323054e182c9c288c495032c1455b8aed16022a6436c866f22461eaa487c039259e07bc02d47ab8c16249a0bbc105259e48b43b487c90f960b5409f83092242432c487857d07220de412881fb228605da269ca8115b22b2456a853f0eea2314456866311c62b440fb8a9282ef1bd4967922d0ed61cac36387690f2600e482f805b0c1e07f40f791690f56134c0bb8a7f151e2bdc54485fd150f19bc23c935c89a72b545458afd035a134a3d5c4d5097e3ffc57c41058afa04fc1c8825103f6013405e8105078607440e587ab24162a1c58b8b1509aa2c0a58bd20b164213542858a8b162e2bf43cc853f1d7e4e6c7f947ab8786072c0e880bd0f562a1e5768ab515e62bd43cc8b1e8f570f0c0e581d1150e482c3d58b1516322af45818b1b0f3e019c7f7939b1d791eae90587ab16432c1455b8b010f2a2c7e1568d948f57142c7f687ab0f322c5a543ca8f151a2a1c3cc850b1fd92c6e5818a8d0a7e2c62082c32b05aa04fc184912102092b8e54d860d15c52bf654580671575282601c805c921f04fc1c8914306562824215890f02452b3e5678afd00fe020c7a04afd9d5a022c7444a098656243c5044af785760ab458d4acf9e5a3a5c0408f72959b179c2f085ec955f1c4445f8a32955b2c0457e8605153128261289143027e0e4408f801b00ee004c02689f380ba29924e0cc131819181e22b865a8afb0cac5c8857c890f0b9405780bb05aa4044898843108664dec243457d8afa48ba2e6c9c11a2915f609f839104a201348a183b30c0e04a42e6857d007201742159169024627364e689f31cda28240418ee2941339b409a80831e2927ce76c81351e0d273648a8e6d0106053c09e8ec6922b053c09e8ec88afb04a42e680bd1266047c88f801b240627cc0a889150afa053c6f7457d829e38147048e11091615f44e649f39382382c72c8e571c6a397c71f8df9091e15c44e6c279173d27064e0807b02963b624e0c14b1ce924560a78e028c0f04fc094839104a201348a189ab0c0e241448a49599ac204e468a4915a2d2362c485cd31010636ea482d169027a355c400cd5d0106348a35bc151027a3852307c42b0abd181e8b485fb90ca299209fc32b009a0ef409f86b705ce450c0e281cb135607441df81fb017a17ec35b82e71882158409c813d0c0e316c38588650a621d7c6438c7904e2098c58f46079906219467845fb8ac21c14385860684a307ec0269143017a0cac1c78b8f077a04fc0e881c503961c2c35b87050ac20b9c4d5828f052209442fd8607950a33ac5668ca48bf7183c97c8003198a04f464d42519cfe19da127c071051d07a61fb8c268223096c0884197838a0e440cd4101871e088c09f404d8bf62704026832b03d2417408283af02020b1410d91ad047e2d22080c2511382093c2fd81e9065604141dd920b075e41745aa80bb020220042158429085e065c0269143017a181c0fe82c912b227cc385870722562b2454283411949181e82e8aaf03f604fc2af870b150a181a0f4cb5504a20404400824f085210bc922901117ae07a41648b8f165e1c2c95283f70829200619580af16a51d8e5908c628d832454482937e8a5f012ca1843eb8f522732127c80107d6270405e9143032e14bc90585fb0ec6093c23c8acf15910fae12780bd2286065c4e0852f1002482c2fd8b311591093e05e9143032e27042978801241617ec1288ac906562d5417286c1015e02ec4858b0115da130c57b870b165e2adc1238aad058a07f40f4802d07d6041412784148ec717ec4e081970a5e20049058b01122a0cac05e8b5505ca1b043d187af162e2c541c9888f258e1cd49868a0923e63edc3b14b318f6611e45674b2f815e02ec160838f12b12b3e080918c849f0ebc557824e959b0d04564cacd15aa13545674905920a135448546c1920e4dec48484c3097e245c564890c8c0f4a9467b452f8a5e2d5405780bb1382065c026829b017a0cac9bf860703da07f40fb86c1005a2e44082905d075e0b244f9d37f015e))) (q (q (ReplayFast.packedGroup 6 0x12623f9c7550eb63892055c08f09d612448f48841108e21fc3f9902d01552a2622b927e950f1cdc89d4a83860a0bdc12245578aae4cda540c6d7263929fe1c8819e85470844151822e94fb2dec5d8836117bd29a62748469255128be24883cb0a2a21a4436882f108a18bc8ec89dc941349e40099075257e049429a8397277a0d1a499c2171a15249e25783f68097012c2ed83f4923307cc312490f806604ec27592fc920b10649914903851231a411f912f22d20b34007801d193d240681d804305924f9c34b4493898a03442d1859d0346140c24945258a4a3d22463c39d0e6a4b1c84287671b961d92461c7bb258d2206199872290f30e4c8cf4853873650523fcc6ed214911d60dc847511011fde0dd83810f4e03c43ba90ff0fed1e6606880f48ea71efc1df472f8dde4e32334c1170689038e0718a68895b0b141e140f381a211ec05184ad215603ca333c73d21a21982212c25525c5107e2538425083e15bc33388790cd21512333c401094e107c42986668d9b17ec62546c18d86330235bc521093117ee2fd850e8d6718d4232885c8c1b18c4236885c8c1308fc10245fb98aa311c621806f0d9a30d22fcc42d00b917de2f889fa8be73de46198bf28bdf072403845eb8d86336a2e6c6430a1d164e023942e8aef1b0c66745318b2e06248a0408598f60214657450f8d8631520bbcc4718aa022461a40db82ee036a285c50b153e1834573450b8c16182454a43eb8a160fac580450b8f661ebc58a44ab895638047788e6e895712ac6f780811c0d12ae77880871ce5121e3a38e24870b0e4c3c642b3833a2e82153c73f20510a960018a648473022468f417782ee32b40448cb084474db49f78bfe843f022c71e421b838a01c210bc7f922da361a0fdcd8b011236ea0fac00309c105de04280871979041621b84310059040e0bc886a81b731d463c808b18f902ee18693d6815f382c77180891db1016e0228070809b0cac8a1804d020a0c141de81d1038a072c0bb805b020602f42988219042e086c04e80bb015e26ac06d81f5120a07ec845802c83f710a482f80251a2a04e49fd41f58d82485c9bd890711da246c4868917121207ec28584d501a612aa06dc2392715016e0828177043a085c10c832b009a0c141de81cb038a07441df830d228602f486587bf0f9207bc0fb81f5015e016c10f86c123ca485c06d84050bdd087e18283bd038a072c0e889ab070a088a0bbc32b009a041418283bd039607140e8830d228602f415281772196077c05d80af043e422c1118f2120c20a9c21485768447422c4d586b71b1610e453280450059087e18283bd038a072c4d583bf0f7e0c14186838504460acc10f842900e2417c5324385a7ca24142fd890a82ef0a94195804d020a0c141de81cb038a07448a180bd0a6205dc377937905ce26ac1c2848727ca2414485448783be0c1418682230566121a1c2c32b009a041418283bd03be072c0e880bd0a62071418691432116121c08082a7935624146c54177865601340828305077a072c0e880bd0a620a941df87930346450c15383850a1e2f445ec8b3f0a1a05da287c2a5009a450c28885930a1e2cf22c9c6df054a1444195804d020a0c141df8793077a07440d191430b9a2ce426a8d8b08f20ab415a859316662cac43e8b8f03fa22cc9d587108b9b1444026850f8576362a1c2c2a506be0a9c195804d020a0c141df8793077a0744107850f18562d445188a2f0db20c8c5aa8fbd185217e41c289268a1f0a94153850d065601340828305077e1e4c1de81c50346143c5948b1d02ef13542fb81768a1f0a941538109228601341958105060a0ef40e281cb03a202f4298850d0a1e26ac6b0450fa28601341958105060a0ef40e281cb03a202f4298850d0a1e24cc82b8f0d00062732287c50d023e048c009801b085601c402e85cc87db10ac02e42a7854a0cac0268105060a0efc3c9820f228602f41538c23179e2d3c191835b170a07f46108605126e0e164588813057608ba153c32b009a041418283bd0396074405e8531054a450c153835f17990a9e152804d228602f4153850f07090a9e1af8b36854b0cac0268105060a0efc3c983bd039607448a180bd0bd60a9c152874907da2bb45788a970daa249c45888a1057611e43578aab0c8e07f457743ed865601340828305077a072c0e880bd054a1d2429882a70bd60efc3c981a303f617cc28583ed0a16135438885f7916621f423c85928be7083c5808a990f560aec19184d39162204c11943ed953e0e1623c82bb1edd0a9615385eb065601340828305077a072c0e281d1077e0c348a180bd054a0e1426990cb0f7e077c05d80af0be6264c06d85ef2022040455a8ab3156e2aec1f68abe8bdf23f4483891f121a0fb448b44d3841e02f45798b1515422c0c0fd84d5057642f21c2c32b009a041418283bd03960efc8a180bd171e134c55e42a586560c141de81cb038a07441df80bd04e64f941c284d3151a2bcc58a8aa11606019c26a82a51d21134e11081cb038a0744182830d21961efc3608fbd23ca23f4483891f121a245c06d83ed8db2134a1c2c32b060a0ef413983bf0f26072c0e8820f070a1efc33e83ed055a364a1f6c66f0cda2c4a1c2cb1515422c0c5888323054a11e435942a78bd60cac0268105060a0efc3c983bd039607140e8820f061a) (ReplayFast.packedGroup 6 0x5ec7b342018b7e106410044cf8d3e3652188c447261108062a6803b03f200e400b8011001e16fc32786530402133c188850b0b9a0bd418090d71be642a421d854b07e5173601c81f90076153410084cf0622142c2df864f0ca62c9458c450b8b321f1c285431183f2133c1008b1f0f8e37cc2e683108a1705bc285814195de05140a481411c152c7e100854d0b390c460fc8039001e195418882c9163740ec5324b19a78637ca58bcaaf215219da188c5bb0b7e4bbc11283112151133e10085650a9a00ec01c85bf0ca619543a485af16362c5c58c8dd31b4235346ed845d099d2c5e58d8039001e16fc58b4b1b840200ec01c85bf0e9216bc58d8e4f0aca113c7738f8d029a124495689dc963715342df8fd29633396c7068e411cc213a42238491267a2772267c4e9089e053451742018b7e08046df82010a9a00ec01c800f0b7e194c32a84cf162f3464043807d1af64a8469a44cf899e32346e98d191b4235346ed805709d215a422e8a2e960f0a241644b038e121c146f943118022193c329932526320c4253ec07d1a610c46008864f0ca62c1c992873926a5092e3e4888084031534100803b0b7e195424d8b03045a092c5868b17054e3e247c3848d1db50a9e62b8dba8497193c2df865316064f0c3c986f10e4e0c44153822d0076153424d82010caa063453e824b1a921954329864f00760804153854d09362c0c11686f10b7e1c9c18893c30f26063453e824b163211e45fa4b19891e371a125cb1909222fd45fd8bdd0d161a8c2c185690702092a58ccb1b162f2ddc5d7836117b929f66ce8b171dba15ec53e4b1789364d846cd4b138af62fd2581c03b0a9a126c0fc85bf162e06345898b1916062c7c6ce4b258e12005c008864f0ca610ec39b8b2189ee4d4a58fc48d1b352c0e24d8edd1dbe2c0c2bd860b180d2c662a6803b16322c6c6a44b1d89f24d4a58dc48b1a8d2c6624784910a9a371a58bc49b161a2c5c58c8fc51dc21244589cb1316852c665818b130916123c7714b1789363e247c38edb16061234589c60b17ed2c460c68b0d88b23662521cd4d0296290c56f454d8ebe16fc81b854d03f2005c00885bb0c9e194c378843b0b9a12e43848df318c11e0674b823b1d4115362df8418854f190c2878653054e1cd4383820103f216ec32786550de22c449a942a78b76193c32986f10c8615343c3877d0a1e0a9a2a6c1f90072003c32a854d210a0e4c1ce92a7161915363c087bf0ebe193c32980170022153439a93a916252c561678a649627080401d803900261954553816d02de13ec0c092aa96231cd4383803b0072004c58890d1256a478c3af87bf1d4a2c4a588c03b0072005c0088b110ebe1dfc3df8837087613f4589c16d154d2c4639a800f054e0e141cf839d051a2c361638a6496170c142f090d4960f004400783f3090248ea153d2c7002e004438382a708752c0e5a58b4309aa2d12580c5e10bc616a43c3867a95ff0c7478f83ac95fb09ac2e2485d879610fc42e4af99e8e055472a4aa1866a2a823b2c7350dd21eec3b24af787120ab49b24af58a52471a579c31925652bbe9e78e01029e389a55ec73b0ed529ae12f8f42903b506c11a4717864a4304175449d89f644521b5c391071e45a2175c6d924410a8e19086d70c0a1c5a0ddc38f05860f120d7c1ad00ce3a1207ac4c501a20baa078c655103902f660a8be7063e06bc5da80bd1162204c07880f5170607f460881bb182e0dac1a98aeb179629340f786b9169a1814151925b173906ee0fe8c11063e4b3c0f78aeb169a0d443028abc81eb03c40d78bb517ce0da41b38c17259e2baa078c0f1169a302c5f38a6b0376305426f81af176a02f445a87dd11661f6c3db831f056e0eb417780f481e3302c5f38a6b037630540d78bb5017a22cc3ed832903de2e0c18f836906ce2bbc60b8aeb164a1bd406780f105cd02f65f38c0b0f6e0c7c05e8a6b09be1c5436b8c1111c607dc5a640bd97ce0c7c60587b725a202f45fd41af982a2f9c60587b7063e0d8c1b2834d15d6305c5e591f506922e7459281af093a22d43ee82a895e314a481f449da73a4b449978a6b17f6132405c85290de61272577c36915de305a078c09d017e03c426c8bfa95df0d3c1b38bcb06922baa154c2a906fa0eb2576c32f058a0efa56cc1cb22a12b5619782c50779127624e847d18012b4e19383bc95a30e3c16083bc95930ba417683ad218a24da55fc31f075a43149594abd85462f2c8fa8b9c957719b429b8c670d592ae691c83f68043008400880c0956f433c03b4ab5814a0284469471789be1c5a559c327077d013607c804c955f19dc112867a955b16ac2f083d300592a8e31b8676832f035c0cb47ad86b22a8a3cdc79b0f592aae31b8453262e389425c8e86886f10dc7434a9d953a3572550c21910a52a7654e80871aa92a7654e81511ac12a760948aa10112355c54e80891aae2aac6b5859b07761d7c89b4aab8d3e3592550caa11abe2aac6ac8129187e310453a8d6b0bce101c11d91ff0d1a35a2555ca9d154302246ab4a9d953a359a53ad1c514ea4a6254ec06f1ab12a66385870907e12a5e06b839f20292a4e327865308751e6e3cd8b730f2a2dc23cdc7a10f362e523d6cb9916ea1eb45cb443789e210dc2064a91864e0cbc1044a8d88660f4c1e885c10c264ac43684a8b8de6)) (q (ReplayFast.packedGroup 6 0xaca5e7c64712f1290e214801700b9210e81d82b285d30ba468645ef8aa620aa178c01f0bdd0ba60448d98846b0ccc219843126f2210c1df407780ee0aec1784077886610a45e780770cb508c611a82e9046101de5e78a43197232dc178822b050210cc21483d30056005c0128e8100ee082485a873524162e4203bca43179e2f641df8393071a01da5ecc02b002e2a4203bc4330862007c01483bf0a260e4433d8077024e30425e7ca4317b216fc7af43e193d20a041e883cf16ea42bc3d7879713c2276c4f583e117f62762316c4c3143516ce01580170b7e0822178cc230b660bc4810920b05ea0cdc4a4876d069a252a2d9c2f118462f3c6098281086610a41e983cf0b6618b4804865f0c4e47d40f787b51107272c1a689b08dcb073407f462d850218b45c845b38c5a0a045c88c231826190c1e887070e6a1b0486e42f1982610cc21491cb0c5a2534611828105e2305c5c842f18c5a308c4a681ef134219544ef86e5179e2f64321828107a60f3c804839d13c2421496385a50cca16cc44188890b960ba41788c27182e2792613c53907a21ecc4ed854f13b221844eb86b78de61ada611c62d18260a046118c2116e9308e3168281129a1ec44b0476d8e0a10cc21483d3004a1cec740876c984310cc214861f0cb5305e19b9020982b0af44c44bcf948610a400b8bcf04de017a608ce8b1ec63c0c13e8341130d2f3e6088a6492d310cc21486790c2a196a316c62d065e304c5218969077d2be621984290c3e197a4b4ca43003e0e3c1c8807715f22992316c62d12c63054140879d045a257a316c62d148625a2316cc1518260a041e782fd05ea0ccc4af879d12c62f3c208862c982b0a044b084330852196c3d487af12be2d744ab4c1397b23682608c01f2075303e17c9050981b0f4c1e789e121c22532600d3f514012ffe1e983cf147243844ad4bfb8a9e12d25f9ca470bfa28e25ecca4317b20a02585c43307a60f3c5854bd98d421a7c7ab4bd78e0e1cd47124b39881e2542521c29b0d9a10cc21491f1086610a41408b3914862f5c3308bf307a24d4c5e78bd897e733243448ccc97b32ce41408a4317ae2f640158017215a2f9e86c820297b310cc21482811672290c5eb86610e760f3c1e985dd086200a45cc8b9117ba2f6452989d10f6617c451a8f9f06b60d54787866d123e26d4093899d07364b6a5ecc79d17b2272c161824713312f76523879d14952f663ce866b12be17d47cf4bd7879e0f4c2ee8afd0caa1bac5ba8be7058a2ed45eb8b531f3e09f47504bd793321ea44cd4a4396720a042198429079e4c5c5ec8bd7198e2fcc5fd8b17179e2f743308baf16ea1be437b826d07260f0472081cf03a2103c062822314852fee21491f297ef1ecc4f24bf396722f645eb8cc708664c5c140842907a60f3c17c85e10cf23f0433b8ea117ce2f3c32f826d21ca39025f3c433085219841608b7497bb10cc2148e250e6a4e1a5ecc43308524f0a391c2f50d7e1c8a5ebc2810d3e36625e7c43308520f4c0128e81179b1cd48614bc785662dd45dac01f058240ea5d7cb9d145a1ea45184ba192361ea448b4b9f886200a40df8fc8973b1ebc3d98a4e9733260c3ce897c8b0b16144ed4b9197221e943da8a52972f1e744ce4b958f4a1ec452a4b9193d61e744f24b7596ea27a43d489e496eb1ed43d88a4e96e71ed4516481990321ea43d88917039e279240cc91b149e073c3da89e89007200c40c8bc682170d0408549f1865e06ea263c9f109b6131c50f49f1940213244f84b7188624dec2b14b538bce0f4c5b8895d0c02182c51c8b53148d2dc61e985f10bea17a44af8b5312b52d562f885f512bd2d4e3758afc966308742f2428196620a0444d8dc496a31bd4104489b9136347a598cb311b892d3e00b926707852d364db88ff06ae07bc4d04b4b93420d644db4b498a4602e424d4b31966236545a2c42911392d0e5a1896b06de273a5a1c35506b2260259dc70906120c34383828f0cfd2cc604582811b012be621984290b7e492a140cda715f23654214889d1a3e0a046e28b3b1662379c1e783d30bba104c4fe8db70b9237b2598cdc515f2365400f912f11310a066e28b3b08520a048308b30967b0c8c40e42818bce2be46ca8dc516760a0411d8d1e8503007c57c8d9500e2060c3668b3d003e40ec14083d3079e44bc2f2802b002e08fc95282090c4e0cb488d4b3d967a371459d8af90d9a365421483cf113a2d0c6458cd3208a34025a1c01f00e205f41a28183079e446c1da8ce903fa10444ea89bb069a268a59ecaf91b2a2ce6219842922f92be60d18429002e0f3c59c8b431caa3e4c7d68f2120c201747eb8eed15f23c7459e80aa9687369c2148b43047241846a94b439672347c04e8b3b08522cc600b8f2100ba05545984b3f8a7212f259ec3fd1f9d2cee1e78b3b1f0a10047cb4b3b87f6101c7d84b398112371259bc9e913660d344e74b35a416031a599c6d90e212cc66a98d6b1bb202ae09a80aa965f282c26f8a128157111c01a80aa89bf0f441e784df099223749748a06830f112c0c34b2b80a213e49ea456da23a3f142b68fc695af1a643468f7e93ef27dc1a6836515ad2ca602984f519852c963bc8746963f16048074b198a96423a577c52d017e14ca327c0c51fd603022e6c5bf1a3115363c292888a970b6c04c93528a17) (q (ReplayFast.packedGroup 6 0xf3c30582f305821f448048a490426134c4b0860b0f260c8c38683d3079e1c4c3698cd915f90bce16982cf12c210a44c09293002e017c30587930c0a0c8c386829b272a1be417987cf0706285c36c881c87071e5c29188e9123606c402b8d0885e7182c3c9832307a60f441e787c5201242345188a49139e084c8af835b102a246c45a8a1525a2285a169c6050e1a0f4c1e8828105721a0c4f48a5507260b4c1608baf13024e5437c92db211a246c1ad89ce85a7266c3418a5509821d044e7838305a60ae44f483930f1e2584108828106461bf43868baf1c72153c305893f1442034c37682f28c0b258419186fd0e1a0a6c52086051086266c1088b9d05020ae4260868313d229541c9878f0e82273c1698383175e38e42a7893f1442034c179881322bd2e764b088431336084452086051739210e4b08a410c0a1c3414d83d3079e210c3c98937116222845d1820f042629242f290090cca1f4435482c10c9226025d1ca4112c218144218b9d8f2624dc458881306460a6c11948438056005c15c89e90582081a21ac43522210c0e18188428dc7053c37144878726121a453c565114d2d763758c3489bf135426f4ad78d4a2b5a54bc335152d1d4e1c987528d670f343594b2386d22c8a1edc7a518650c9601983da85d70c941754339867241f25a2c1c1269d2cd63e593a085170a2c634424b8dd2092a2abc4810aad223e1c9888e81e71d240794ab5888e46e2521c25d17c1151e07d85468b1321fc2c445b787fe16da445c44725f91f9622787e488c70114231484385f649aa371c44d236d1b7e216926e8d57339c8d4461988a649c230bc13125e10436098810c8b2b165462e400982720022301c44d1f75002e0d1800a81d30f3407444c181e6258415c89e90cca10cc21483cf0982190c330865b0582266c33c90af149e0c8c305861708ee280c98986130c05185e14d86ab113e20445d144c18982370403b84c1168a007c89782b300de3442260c0f3003e44bc26082b913d201dc140869908ee3f6468d8a43039e4d346be45b5839224fa2d2cfd91a35130607982b913d20a042198429002e28c45ce84c105860b044c0866100be11e42d286eb0b6a187444045b5879e280c84182948b4b00ac00b820689830a040798a31173a10cc33c84c10a6b0f4c1e78618898303cc1e790af00ee130430b84cd140513060158017215a0822079c0f3039b0f3c20841bb803e0cc463540f38b4a13045ae80f3039a10a400b801f0a6a257c19781bb058a124a29acb5d01e6130414086830a6a280411585b5039a0b245e38477169e1d346e045b587a60f3c804862b0445169607981cd078514d63d48a52898303cc19981cd0d060f041c9838d241626d41ac89d08927017c42143e18422084c4cb40f385720a042498c57057214d44d086e1050203cc4ea93f5209a18742f38617129a277c4f083150426191c2d285b50d1e222a079c2b90d0627ac2a989d9093e275c03b83d50982277c86c86eb07c22534852831501e6235a29ad20b18ad148e1e880bf0a462ad2288c3d513ad073615c828117ce0734249c7af13b5073634182b917ce27ac371849f0aa6275c4ec86df0a22073446b85350b2e482c4d083170146124a29ac1cd093e005c0148b35093e275c0e688d7098a0a0490589a101461d3c777451197ce0ae4371849f13ae1a0c4f5855313b201dc2188429002e007c01488ff0a6a1444612920b214a41040e389a101921bac2f3807100ba02944ef8e751c160f5403d823b1db1309647f89d7002e00a446b80c3014213147774be78dc61a0c5f382ff07260e3424389d10dde0d644da4be797ce1b8c19983be97cf1b8c5f382c5184d2f9e371920b17cd2e565ab88f48dc71b8c5aec7a90501228e094802908620484859480d85e22992371c2b913ca0a04371868314a60a0448b8baf0bde404c1af89ca8dc7073c5d7468385021a0c37147f9848e272a243c43308620c241c684868f2f0f444514701879e4fba376c81317451b8e3ce8797149d1a0e03b82810056005c34186e3093e1bb490587f916ba29041ea870114051fe63cb82808e03413410446ed8f2e285a371c7970f4628c2341c2b905021e5c4f442b985020ae43b78b9485730e8c1408b7518e2295414083d307a20f3c34190d90dd642bc4b0908d1492319c18d82b90426273c38085f50aa64294169837b144223a4068923c8d0731c403b82811482319c24f8a170dc60f5450193f5209a179c30b896114920c6c15c82130b4a08bc2da86831019127e00b83d100521fe43768c25187e0cb424f4c7f940a29141ea8a1898e31ec41404c3f87a2148c61f4ab58df6128204fcab5134a027c46e48a797f6229a633c7b10f7228c23d3c7a7234117be2188029024a17bc0904c638de60f4424c4c618986235c9bd89d898bf1ee45164c5796ea0a02625c3d322a52fee3dc87a514692f9e015801717ce082a3dbc7b916e51e9e3d38a350f4228b23d3c7b70f4e294a453c7a313d5154e1e883cf17f5067e06b8553033d1a0e4448683114d30fe3768498986b0f4c2e2861f2729308e0d58c22893f030424f4c318de60f4424f4c2f878630a65da82b2984f00ac00b83331d51308e0338d2496a300ac00b86f116a101de14080770d32366260bc43318270e3c6f0407780ee368a608c9cb0f52273a5ecc2c100be) (ReplayFast.packedGroup 6 0x67c34182b913360ab42198e8f00ce24fc29987d70a6a19e44518a488a670f3c7b285991eda20b42998f708d07068c3c983cf08ee11e45018a310f82103c52785e70c421a0a0cfc9e9055a0594611893f033e35b2299c4a71441067e0db81bd11d2067c518410993360ab400f903b02ca0cbc08487c5146211e47478067127e0ef40b284310852005c0e0891b00ba14cc71881511edd0426197899b055a007c81d8165086610a414083c50212293c29a90d90cf2292432d8ad7114719b47bb41098502266c156870d175e073c0e488190bde24fc4518067139e042473e4a1b85f60c2c12244df93b62644611893489af2cbc26f84d909ae28b226fc8e109be239a262ca1b11be131446e4a1b943613142658a0a9437286c26b8a0681c310c41e883cf096a22bc070855e978f086499d4ba3863242dc9974b439686259a5cec3d1079e038425e46e1886200a4093930502491b5637086d51361131626284bf11c12d4e0e280db15412ce6214801715b2017257ec67125d92bbe57781b70372276a577c8d7037a238253fc16514c9285e9128292940b40ec62791728d070c7c1d6883b115a1c4c36a86d714810afe74583fb1d1d0ae615c80f313d1081e079868314a905960b283d3079e081c2f390e1057e285c2f38701140a17c46004a17857e0f3c1e98165040e179c87084c127de179c50285e927ea27e2502d3f513f924c652089df06ca26b2260c43308520f4c37581f30981236e23c8a28857f0f3c1e98165040e179c870843308524fd411189fd0be217a450089f911b61bac15f84c091b727f4219867911b6262a103c165047e081a46dc66d1b4922de1e78411099a27e2433c4771751204631181ef0afb1bb44d144d393120d94264c1ef1309081e2198429040e196c6f18433079e0f4c0b290e109920afc33c801f20760b1410384290cb615f45208a3913be26543368ec100ce24e42698429002e01743348353138d15f61e783d302ca438421486471492266c44e84d28993081c21984290cb6378c1c5c38b179e26021c5c64b0c922902103c165086610a41e983cf040e1e4c15c80f30d0627a452a82c505860e4c330823f21c2171433c86b90f15081e103816507a60f3c81e857d09922bf4369840f079e0f4c870936d14020e2c4fe44c9886610a41e7866118963e749f793f5140613244b8457d847e0592264c36f13450e2e14d82c5057e27544c5831f0cda1c4c98f86a8840f059411f820685a70d944ea4207879e07cc9fa936d1406192c4b841bb8cca1aa20ccc92906b224920b2c2d301e615f41dd85a5040e0a6c0b281bb0f9a1f142f380f30f260f3c20886ed140228140cc82330e5a22a410782ed21fe22dc35541bb879e104437689f511b606be0dc81ae82cb0b4c079857d0776169410385e70f260a6c21883d307a24dec0b287050f9a1f0c38d855b0d9a06ec368872b1262132451a8a1b126a0e2c2a19397118a204414d823089931324433493181ae29fa433c429002e0f3c498894308f214ec57b8fc71f163e9449183fd04760b0402f8e4c899306b40d7c4791ae505962be82d301e605943e7870705361b340dd83bb099228b423c8867133206bc82e893c89930a6c16982070bce03cc2d2937b02ca1f3c2be87070d9a06ec1dd8233041e084482c80d710ce248c4c8898f035a11e42648f3a90cf0b4c079857d077610a400b8bd882cb15f40b282d284670c8c119416581e61f149bd83bb086210a400b801f20ba03fc03885630566167c0b2805c908719b452547258e0a284a377c36506a6267a2bec57d040e0b4c07983cf07a60b343e89009039a18aa119c23321760662308c3531391181689782b28afb0a6c16980f3040e0b342d286050f82073438286cd07a60f44079871b0da21cac2f387930dda2754502831b070215f44fe82130cd608cc9c187728afb179c079879307a60f3c80386110cca27e42be87728ddb0f3c179460587a60b4c07982070e360f443e9908d079e0b3480482cf0dda0f4c16980f3040e1c6c1e8908d136e0f3c1669009059e0d6430289a08ddb0f3c1a98365133e18160fe91a48b4b0f3c20882f312a1153e23b841112a10e263238fe4840f081c1c1c3cf04462ce2103c433085200ac00b8383040e080c3308c4a87070b4c14d83d3003e0f3c1c1903b05122ed41118413200e27544fe8b530636084c117880f10ce0d944d181fd13f21b743239000870709ac214889d05a603cc1e783830b4a1d442a74383886210a41e9802b002e0e0c1c4853320d208245778a150e5e1f5a2d2c5a51c7e3e2403e8e9e8b4b0f3c1118fd91a29153e6d18c730b490e2621884290a5a0e0e2cd82b285a70b4c527802b0706005c10486ef065a258410394190a9e1c943c985e70e0a0f4c1e886d10e560a6c1c489e9059a1bb452a860508ee073450146ed8f260f4c1e7900924821f0452489cf1462084c1bd81bd214d18161e983cf07024d749bb8665200e29221c4c79305361f3416087c31462266c52a847907124d922a7c2d3149e00ac1c1801727160822269c01f079e09cc336903b1f3e3eac7ec8e6687070b4c527843308520f4c375838315fa130633085c487070b4c52783cf0c3a280c179c47723b50b4e4b0829b06461814169879305e6266c10882c90c1607f44d984d31fb90bce169860512c20c8c386829b07a6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4354264828e857f03cc1e983cf0fa2402415f84868bd31c1438387d089b70a4c0018fa31f1e1a4426d45b5885200ac00b805f0416138419484c88a6710cc214865b021208640b2832f0a6646d40018ccb099114ce19784330852196c084821902ca4c5c86d84c999be007c0388003222e3d8479a8f8e898310cc214865b0212059400f84c1071e2ce4264807109c113261c78b3919be2d4a260c335086610a432d8cdf021208640b2801f09821c14550807109c248cc83144c1886610a432d8cdf052e03cc084821902ca007c3e88707073a2a84127448792621b740798793090e27844f289a12002469c579448794be121c1b289b0890f1b7407987930e260d9445889af10f640021c4c38b03de191c49842ed9afa37546ee8da321c6353a15fcbf30bd217c451e4297839a0f3c1e98109052e402417682bd13d20ad44c0816514064de41e7891904450a5e0848433052e086433b82bf0dda280a176c297021208640b28433079e0bb433b82bf07110bb60b283cf05da0e2684b8a0285db0f3c1e98109201229240b28c4708660a5c98b866508524fd42f386210c46196c5208a4f0dae0e243c982ed13d21f1451884791eea2ea41c58319090d0bb618f92b31152222497582ed157e06dc0d588e9154224fa1c4c39d05022ebc2a98388857f0f4c1e782be8713086400f8029057227c419781d103921ff214bc10902ca10cc21483d3079e401c52483890cd629541ce82970982196c26484db80064fac7b044c982ca1a4434380031f1d13062608165079e13245018621081d132623b8d8689830ad40f989808713042410c816507120af499d89e8890f07bc4d9438982ca364a084c1650866042433d8507040e1e4c24381990712266c5248a4114aa0ab433785e915763df423b862314050e262198429090e066432d81090cf6141c0b28389033e1304525899d09b62912260c1650866042433d8507090e0664214865b0712067c260866f1efe191c7bb8477267e188c4fc44c1932e265433585b4871310cc214865b040e19ec00f903b02ca1f3426086831322265c4ca866b08f20e22260c4330cf628d4299899c890f042410384330cf6141c00f903b02ca10a43e887cf090e196c26084c91496267452282ad09b719b42da44c98f26007c81d84c9132e265426d866b0c8e3b147bf807f1ea5132639684c914720ab433785b58c8e3dfa264cafd118a223433882ad0a6e3a6c51e80670be224e457b81c901023cba260c2070f2610cc33d899b1492290452a82ad0cd617a455d8e9b0102019c2da8f2e890f10cc084867b0a0e007c81d81650f9e121c4cd8a490982293a243c1090f9e1e4c219867b0a0e007c81d816509920bfc1bc8487071a0e4437c86110cc6292c2608a528cc7141c331893b055a19bc370c0671d35198e338832f0dc20ab42608f090682272a308c99d1332265c4c2866b25aa150e2f888bf24e5132619784c9133a0ef426dc4310852005c1e88029079e16642cd81cf039212d402e88f70242248c4c785431c351326219867b003e40ec1978507055a136c33684c11d36019c264893c89b70ab4525866f1d36019c49d84c983920ef2260c2ad0cda17c47be8e9b0c42019c7bb8477010224b40e48f2e8333187c260410982120e4c15c877f07320e7c00f903b02ca067c0cc898913360d4c4c341998a0e06640338e9b0cda292430889e0833324fc495835312510426383816508660f4c1e7810901e61e4c0cc87c50f86132433286790ef208742f085e70c3618544b485bd0e220ab44c889991316265426d86470cc64c7c353471181e61e4c1e983d1188e1ab47ba86d1113e191c36988ad13f2289c51e84db0e2116f623b847913e9132608480f303321f142de91e3099220b423c89908993141c341898711460ad44b28359099116f62838165021203cc0cc87c50f861c1c00f903b0ef620b44c88999132e11e42f885bd1eee3ac415a807f00f625947a288db1ca516f600f903b02ca10cc21483d307a2246c6488e8f1d5a1b4434385bd1d5d246e197801f207605944518687056a01ec4b2891b11b60ef248dc43308520f4c1e88a791c9e444c27045bd8b7a196a46dc429002e01740aa81ef25ba26141ac8986914705946c3482d8a0e1a0e00f903b02ca10a400b82ad0a6628a43368f771d3601f404080671c763cbc49a81c100b914ce15684791eee09f4747450787a60f3c5984199833e06640b28d6d1b0e007c81d84d38102349a169c21d057f186c2f0419f855a30520ccc10901e61dbc00f903b02ca0f441e7850705a615942cc859b1ed212d4299819914ee38cc1fd82bf00fa38dc63b8e2d09d2067a15fcdf11d2a3a4c8b084e9094e4e8c420419982ca007c81d80f30b3214cc2cd8429002e017402f815520c2070c80981ef09a606640338f5d1cfa0afc74980ab1ce114ce1e78d8485a7059400f903b021203cc2838433079e1f5c29a86791b0a03cc3eb853511b60594219842905a6130432d84d10b921a547bf44d1a67e3dea169c429002e188c53284d100be0fec0f782d31345141e0798433079e3d9474785070fae14d433c8f7704fa265c2e48f730c3e30844ca86471ee9141e1e78f65007e3d5c07983d10aca16642cd8f6d096a3dc47b783fd094e25dc283819f931e019c8174109803e40ec0b2899b055a042415c89e906fa) (ReplayFast.packedGroup 6 0x5c249805d21ee0f0c0e592e120c2135c1568ed68927007c1398b1a848f1c3406a888f058a0b0c5cc9373172e091c3ce89d087c3035424982c507c24dcc16184d1133208fc85144d38cde210a1f0c07712fa428c311861f07c1134611f824b0ff1132611680d48927141c06a888f065e007c28983bf20760e441168a4714a6266449e866b055a1b821f0c97907aa25c21c5c1d12619081e06a82810f7e1f2c3e4838b0bce0f844b1895712be11e426a8b33116621f410381a30b220ba6174853f1241081e06a82810f960e2c1f089570f92257c26a85e708f21efc4b18433040e19dc4ae866b1f99081e14087cb12ae1f244af84d5166622c445084790f7e258c1e983cf040e0a6c35686650cde401c4a3420785021f2c4ab84790f7e258c1e983cf040e401c4a384e10cde3dda103c2810f96255c3e4895f09aa2ccc45888a108f21efc2448433002e00a43328c170cf61ab415a894515a22b4c1988207119e031c0dc80a31d990f8606a82810f961efc219832f09260f84384821d0a0e186c60b867b0b7a0ef41978489002e007c147807123be07140e08cfd198210e464b43e18502124c06a87c90852005c26883e114ca017c1e784c887c30ecc06a87bf086619dc1f044d181aa0a043df84330cee124c268801f1409134606a82810f9210a400b83cf0566017c264c1f308221892249c429002e007c1dd82c509250e2e06a82810f961f243df8429002e007c1c583bb0762132456a84938586124a264c3cf07a606642ee896312ae16cc4ae866b08f23f821c5c0d505021efc1c583b307060f3c1e981990bba0a04264840509a613447b9915d1fbd13467fb84d089a7035432184d30bd61fca269ccbf19ba022482b8c84899303541e986f10b8a13040bb87f307c231b46478c7900fa32f21f0c01f22e640ea1c5c3cf07a603543df81990bba1f241e8838b0b66101419786f10b8a13043aa80db26a60bfc1de438b803e2b3c62783bd065e0e0a1b8c1bf00e10ba629c853b173a255215fc08b1add07d6001829682cb0a9417440f389a635b206ac2bf01aa03cc0b28433085207d46c842bf81e60f3c20886ed1406191c32589f903fa25c211ac9d70366241a119c8dd036e275a0fac65b03fa19820e6c1f51ec1035607980d502ca10cc214801f0212170419382bb056a13844a2838f03fa2b4c32d895b039a0afc4a5835f0b6a4c140388296839b10a400b906f14ae09c2079c0f30576035407985c1040e0dc42da835902120594219801f129613841c681cc840f0aec4a441cda48219a4038824f155e0a4a0ddc1d1203d03ce1c584c90bce08d406a816501e625844d98a4f0a66280c3098a490426457c4078815104e22d4939879316ea2ebc1e181d110323fa447440f38992179c11a80d501e61b543c983e101e61e4c10384c90bce08d406a83cf0376257c93988b11142153c35741bb81e61e4c11a8207071613242f380d5079e14cc11992731162204c450915f041e07340dd86aa84670c5407987930bce28043098a47042608bc40a88a50d520d6433589cb2482294a103c0d5046a13242f38207046614ce0b282b9879e425a103c20705721b541b883e192922cf44d842b992c226cc52786db1679081e09487930e9a2ebc10385ef0a6626ca119c23502ca08cc14082b9174108ce26485e7046a03543c983e10c8608ca243c03324b908ce06a802b002e080c11a8165085209c402e8233090d0f864a88a0314021b5459e423382ca31241c58c470992007c54686131b2608cc14984db00e20be498242338992179c11a80d502ca007c81d8d2704fa251c4cd899907c208ca264c0d509920e222e0c0d505762582270c2bb055a251a264c0d5099213822dac2bb11e114ce1ab9013182113862708165046a035429983d3079e17842ee807314fd16ce5aa895d0c16291a299d3f51be6363a270c4c10d721382243c7d12482121c59b42b985020ae487b8bae89c30f3c9fa82231406268c1b2835913aa4fdc4dd44c187a614ca11ac3d307161bac27084c1046a14ce82b85c4846b05941c586eb0e0a0f4c1e884e1188e1b4411a861d0dda280c4d1836513aa1f342de8d8689c30354264861d0dda0aec4a844c985760e0a260c38b0dd60f4c26484c10b8913260b2838b003e1874376893314ca280c4d18071189e0d640be906f137508d611a82b8898305940158017003e00a41e784c10826088c50189a314ca0dc41ac807110ea19a44dd44c181aa16ca1c5c0d5071300ac00b8208857f191c4b042979b82020c69b41998866005c012801f00520f3c5578aad0ced042615d82bd129903560b2810904320a5c15f84c907120e3c0cc81f30c8e007c4d6837106b203544e38669049d06660848389071e0cbc26482bf052e03cc0b28429002e017c1c5819909821f3c079843100520ef432581cf03a207242cd8c1f02422e52260c38b071e03cc21483d307a20f3c80487c50ea20ef4325897512f625f45a184790be2423480985c10dee4adc7e9438989920afc14b83890c9613021c4c2bf052e07cc1c444db803e285a264c2bf03de132206ac02b002e007c014864701a913260fb838a898325b41b28966890f1bbc5a542bf885210cc15f81f30cc2005c02f816509c2000c6d142bf852e03cc29985e9098210cc214865b021208640b284db0b6a07bc15f8535066e)) (q (ReplayFast.packedGroup 6 0x31d41ad86d10e76270a0dac29b01aa06bc3e586cd07620eec2148017019e01740da88f508f206e41168267048d06e60cc80cf120e06bc06a87cb0f7e10c401483cf037206b446588ed032f49dc2ad92bf032d091e65887f31e8506d62188429005206d41168479228e23049f0422d88f2388a0d7c1af050208b426487a3062d08b60d7829b00ee17ec06a82470de62f5c1408a350f6608b45294247835e0a6c03b85fb0502066406a8a0b0f461ecc50c8a1304571ba45eb41af819e066406a81af045e286448383930bde08ac4d293f106ae26f2117c0d503770f4435b41af85021e7406a81bb035e1da20ddc19901aa148411741af853601dc2fd819901aa10cc21483d3004a06bc29087251d0106be14d80770bf610a400b80cf00ba066406a8431005206bc5098907250a1db4061812516ad06be63180d4819f035400b83d10052033c162829b058201dc2fd81af0a4e2cd40dd8b4f048e4b6c9868a8b018d06be162829b058201dc2fd8281035e033c06a819914161bcc2948bd70ed228d45a7824707820ccc18bc79d14590b060d780d503320f4416042c5835e033c06a819907a20f0c160c7cb0646282a123c433086210a41e9802506120e341c88e81271d06be1238317035d091e06a83d1064603540cc82c1048e0a02160c199062e23740dc82c512e60b0406780d5195e11e46588e230fe629aa18bc565019e03540cc92cf09a226942568a1909a61e4c3e48b2f142611e4997838b115243fc18b44d3943215942188029110a4c342af892f071a06b429f81271dfe26f2256c7bf26510b1616080cf01aa066416284ad06624b3c56884d30f261efc3e484d108f213842998a1889a302e4268453392a626944c693691425134e25680d5019e0b040cc8431110a4c341c68393271e14a450c8479071512b606782c1185e033c1608c2901aa033c16082c507a6005c1e8802909a60ef456982fd05ea2d443688757284205ba162c4ad058a2b54269c30905fe12863f98270835f007c16080cf01aa06bc3df888f0c0a0f0a160c0d507a212844328a8b058106be0d788ea8583005c214805f0aca033c06a81990582134c3c987c9165e284c23c838b07220c5c56a88c512a622b4471438b8ede1594218838a89431594067819901aa10c486584d1134a0b043b784d30f261f245978a1308f24cbc45490ff062e0e2e497855f035a14fc79f4317869226f451985390a762e7450342c1819e03540cc8a190f7e0a045a787b30eca284a067c0d5033210a400b81cf039607041c584a120c23c840aa84d11416237416090cb134a0c5c49780cf141610c43b7855f0a7e134c3c9847508f23e2c7e88f1701563b92269c7a3050113463798206894303540e781990942282c29480d50332318c50544a1839e007c0e0807101aa066421883d105821dbc2af8323062b24bc23c87a30a7e0a047268eab077601ec7b842c18332035416082d5142a1bd45eb8a18858303541c581c10396068c0cc83150f261efc3e488eb136a0b0452987ff116a4e7218ac0d5062a0e2e0e581cf07a208b426b83238de614a424c4315850203540cc87b308f208b466a8a1314a61bcc5eb42c19432250c47586f3040e033c18b90b0848f1e7c117c22d1425081e1e885290941066606a822d033106ee06a87cb039e149c59a8b4f02dd06660cc85e7040e0aec06a82470f9606ec16089b1062a08bc118838b11cd08c61708829046108be1e983cf060a0de41c78c1707220e4c4cc85e5127a08442698067104208ba160c1bb040e0aec06a82470f9601dc2fd848907a6007c1e786f517ae08ac182838f189e305c1c889990bca24f426980671a7108ae86587cb002e00a496d903103a2030a0ddc0d5040e091c15d87cb00ee17ec0cc85e70502122419186d90f3a06ec11586f521960c9c5eb84d10d9242f45cb820f04260e3c5ee92db20621c24789422b8f9626d41c992c7202e419c29c8532837703541238207057606642f3822b16a21f2c140879d0db201dc2fd8bd709a24b04364854f11562e5c4c18827071e0b0417081bb11d5134626c84d08a9f2f5c3ce83d307a242f4109835517ba2744384873b0da114ce4928c6f134d066606a820704560aec12387cb00ee17ec12582f1050214cc0cc42f187a60f442d992590e12124c378909c833303543e580770e02092c2fd828108522d445eb8a530332124c5ee866b1efa227473380d50f9601dc00f823b189e0bc45da9031272914ce15d822b0c161b643ce8b5117ae124c5ee8213276642f4268c8eb09864dec5114247840e0aec06a86cd048e182c19186d909a220743ce87b31469134611583e0848f081c15d86cd0456035412383e196a22f5a123c4c9145a11e410382bb0456294c3d18281048e0f84249c3d3079e06642ee43e1840e0aec36684c9145a294c3d1828101aa08ac23c82470e120f4c1e885e7055a2d4436842ad87a60f3c395873b15ee272c4cc838726e9091e52986cd01aa10cc21486770b66291c3358f7719c63f847c887f30c563f941fc812d113a394a103c0d5086610a41e98017003e0f3c103879300ee16941238c17055a0b14161912f00be19ec33c92c721c2185430d85e723ae0acc3b488b7099a165c4b8823b0b7a192472842ad982e4532123c79301aa223c1f08247178e2e5c244879307c2091c38684310852) (ReplayFast.packedGroup 6 0xb7e015829b0d9a08ac140809f028203540e691570e760a4423c80e118c61314162cfcb1f0e39240378f3a8523035414d86cd04560a0404f87d50dd2276c4e1822d05220d344d4872f013a0d4448692cf043e238457f80e109890a4604f89db01aa2bbc0d9890d259e0d344d4414180560a6c366822b0502027c06a801f0f762f5c37886f50522050451689a9144e0c7c57988a9116a22243ee834d138647d481d82cd13220aa429b81a315de28a454b84de82830a4406a802b05361b345eb86f104560a040e68735207e1eec0de8141058a284c5078abf06fa0dec4c691f51379050614881bd01aa00ac14d86cd17ae1bd41158281039a1cd481f8431002e00a40a082df0aba0bbc0b7937b018d0bbe218855d013e4dec0ec42df852206f40a0802b05361b34115828101aa027c3dd82df03b20bbc9208b9e85df0f441e780f9097a10442de84c71b710b7e00f80710565050614880d500560a6c3668bd70dea1bc41158281013e073439a903f0f7610c400b80290192075c09081412026355448b891111fa0cfc55f42c5852206f406a802b05361b345eb86f50de21b4c1158281039a1cd481f87bb002e007c014839f058a1e44332912f05de032417e81410956245c48888f905be11e49d642fd803e035439a839f0f2244bc04f84310052456495f81a085df005c01483cf056606fc06384d7082216f41538f86858b0a4406a802b05361b345eb86f50de208ac14081cd0e6a40fc3dd8559058a0bbc0b5819105650bbe00b8029037e06048ce42c58a72005c01480c9058a0504174c18116ad0b1648b891112120c7c2fe8abf05de2182148c0d500560a6c3668bd70dea1bc4369822b0502027c0e68735207e1eec4ed89e513ae277c4d084790bfa0c6457984d5175222a44598665210e21f413885390b22068c148858f11fd0a460b7809d174509c61e883cf0f224ad4183892b097a03dc4ec422b813e035410d822b0361073604f80d520321fca015c09f01aa0f3c0578281203200ac4ed8479039a190c3f98c470d82335c63d8ccf056a4d9c66a41cd805609c40e6402b813e02bc140901901aa00ac3f980a1857a311a042c0d50de21ba437a89ad13620af455f402b84e2027c05782812032021405080d5057a311c3f9802b0dea2f5c55e87d50e5e054c148897512d611e4160c3411e090a461a7825b138611e4718402b857a027c05782812032035462387f30056005c1488b5d04150a4615e809f05020354623802b002e1f545eb86f10415099e36c89a4845b0e041bd89d0843f02fc10340cf870222a445a90ff0fba1dd41d682b7019d02be04f80af03631edc5fb89da815f1e4c04f80d50dd2424c10d4085815e021404f80d503622f5c10dc8a717f6276a0d8cc47188632bc66b83ab0b09021614081b1013e035480c80850fe6086c0e682bd037a11e479541cd813e25b415a825d039902166238c430109086e04f82812032128406a41b98cca19ac0dad00713c106c604f89db057a24ca0d7cb9d137d069629c8b9d0305066638687b30331036e1a689c281a3135c597937b01a102be06a86e9015e036c04f8281034a1ed44ed41a58f660a0206dc09f0502317c4f240d189aa18b2057c0d50dea1bc4015801704161d6c13840a1813e035400b8029015e076c050879301a21b4c37986e90dea48a426b81411196241c48b88f901462e8a068c1af013e02bc57781db195e03545eb80a10f2610c41e983d10052036c47f88cb123e06943f986d1157a1cac0928d5501c20c7448f84310ab6242426580d10a761fdc799847501563d2a0d2c4310e1644a465a853b1211036e050809f015e2bbc0ed8caf01aa036c1e983d1034906be050809f015e2bbc0ed8caf01aa0f4c1e8890d196606960d286d08143027c0578aef03b632bc06a82810142276c0d78bd717f506be486809f03b6005c01492290281028614087b9013e02bc0ed8aef01aa318c46b88ff002e00a406189d70a1a02847674199813e2dcc4ed41978e0a1c1c3d340af815e00a406a8431257d02be04f80af1c2623fc48681bd027d02be06a809f03ae489c2188017005202bc5ab91f926f6318c06486f517ae156c70d8197138626fc29d89d0832f027c0cb835113b5065e04f83510307276429d89ea819f0ba44b140af813e23fc48682bd01aa4dec6318909120e12fc6c4409f813e033c00f8c4f032e08b204fc1970852005c067805d01aa027c3e5880d0785027e0cb8429002e033c02e80d5013e0ef41e181af05ea1fcc4998217027e0a9410f409f832e10a400b80cf00ba066406a801f0306282c48384390362286423c809f038a2dc40388314813f005c01480c32196027c05781511c0d06c6067818308720664483819701aa007c3df92c7077e464c9508181037227320c1c19701aa1bcc0c187bf17ae0bd41df4183803e06d410d801f036206d481d80d5032e033c0dc83bf0866005c01480c103aa0b540c18b8f0cee099c3f9830d0521099e0cb824780064fac6d1422d8852005c4f941b9802e00a440b41b5832e10a400b80cf13e506c661880d4835f0bf418483bc834b10c4014873b0eae04947094197835e0eec2148017019e0174614829b01aa06bc3e586cd07761efc2148017019e01740cc843100520f3c0da890d141625d43798057037206c40d288e1032e24d20dcc3d307a2))) (q (q (ReplayFast.packedGroup 6 0x1dc0cc819713ca3a0439182d70bf6042486c862315f2277c4ea8b4d15ea1442015c02b074e1b34115402b803e03541e983d105021d743ab802b0da2027c80c828080570af4366401f813e035421480170056017402f801f05aa1bd4967821f03de2f5c5778323015e0a0403382df157a08b40208a3511d628644b1831d056e0eb457f883b013a22b439792d114a50106033801f05aa035437a8bd7002e10a4015805f00ba02bc14082df157a08b40fe92cf0646027c57781ef008223844ab89c3144e0adc0428ac91501010606a8017085200ac02f805d003e1bd4057828100ce0b7c3b5872b05aa2f5c55e822d03fa4b3c191809f15de07bc10f80a1063a010406789bd141e254c15180848143235446782b706360eb441c90ff0dfe28cc46685390a762e7446f404181aa005c214802b00be017400f86f5015e0a0403382df0ed61cac16a8bd7157a08b49678323013e2bbc0f7831d019e4b4405082b7010a2bfc02089ca8143035400f82d50dea2f5c2148017005601749678323013e2bbc02f81ef12be1cbc83084791e75021618e83d1079e0adc1d68aff107620e404e87fb21fe4e04397879914660bec59f8a1e80cf02bc06a801f05aa1bd45eb8429002e00ac02e92cf0646027c577805f03de087c4ed806711ae275c4a689eb136e0c8405088c5115a1fec96880ef13ca010604e872e803f035400b802b013e021407089eb0e0e050406d801f24ce06c414087f30efa0c0462384db033d007e06d8539013e021406a8017085200ac02f805d01c227ac0a089e50e6a03c44ef87071342276c3b48af10ed61e4c3be89d701a21afc99788a9116222cc23c8889210e228443e85910b1a2bbc0d685090a0a24ac2ac89d908f64b4c254804101ea007c4ea83d51f0d007e4ef89e50bfa1abc495801f07f23f3423280e9109e0f9c2e3853713122a840f440f5813e0424550819e81b70f441e784b5013e021400b84290056017c06a805d01c227ac39a80f113be05044f281830ed217f44ed84790ed61afc57889d70f261c1c4d089d901b622a445888b3210e22843ed827101ee199449586ad0212067c5508aef01ea235a0c1c09f010a268406a8017085200ac02f80e113d605044f283190e6a03c44ef89db0c8611e40d882810bfa4acc0e688b105fe22843c886650d4d050639a86e923c1038604f808513b60354218876f034a086c140875b01c2156c0c18140834b1dbc04f808500ce26dc4d089db01aa005c214802b00ba10c43b487930142231445680e10ab6060c06d86b90283027c4ed80d5002e10a4015805d08f2050410384d120c22bbc79f4141813e276c1078fc681b703543b48793013e2bc43b5820f0dd24cbc4f240a18e660e1c3b786ff0eea06944954067813e276c06a8017085200ac02e801f0e760d248fa8071125626240d680671a4a05541a54085810a26a406d80a105020b7c06a809f0e7606bc8ab40a181aa005c01587930ed208ac93380a0810b1ee40de80d5002e10a4015805d05020b7c0a087350ed6021418981af069a035400b84290056017c02e828105be1cd43b586d301e22bc43dd81bd057a272c4de89c701a211e496885fd157e22cc5d4837d10fa19944c385910a722e1a0d7c09f07324ea2042c0d5010a0dfc1bd89250692267a0a0c02b01aa06d40a086b90e561cec11683230552297c4418317115243fc0d7834d136a1dd437f85390a7624945ce89a6835f27443ba85390a7e14ec0d7892885530aa406a81b502821cec116872b037a027c2198315058a0a6c0848535043219dc26d42c5862608b40de83d3079e0eb41a6883913a243fc1628772862b234c17e82bd27250aa606a81b502821cec116872b037a0c54469898505fa0c7488082a8862b0c4c1a683152202274412889868647038463184c4862f1c5499787190dae179c26089ac862b0aa44c2834d130d0c3610c84da82830a0416f814085230d344e541b585020b7c14881b485bf005c015926701420732148c0d50852005c0158281037a017c04f83d3079e1ae4395873b045a1f541488313069a0af44e883ad107243fc1288773130e0b16332866b200e2722148c1bd136a0af417788c90fba0eb418d894910220f1a0dac2810283027c8ab402b80560a6c04f80d508621b341158281039a05048ab873b036a0a444ed89c3069a26a41a882c512190a4623c8290858b4e3c96781d8852310c406a802b05361b341158281013e07340a091570e7606d42af802b013e03540708c63058a131416f820f06a20d3414884bf134a4b3c483429192124b3c4d3420f93b212fc4eb41b581aa00ac14d86cd04560a0404f81cd07a605048ab873b0e561f5437483cf0522083c4f589b708f20e1c18685e715ee4d749bb89890cca06d2162c56d05890c364f583d3092617144f0937d13bd083e015814105361b341158281013e073406a91570e760a440de820f08f20b1416fc0e118c626fc25f89bc841f0d441a6834f0056050414d86cd04560a0404f81cd01aa455c395873b052206f41168479041e23e416f88d3063a0eb441c90ff05fb26d4177c3d3079e09443b989850cca19ac80389ae85bf0f3c0df8f311e6e138c711420f8056050414d86cd04560a0404f81cd01aa40648ab873b052206f411687d5065a0b7c96788f503de07f447882cd1222214c300820f214d) (ReplayFast.packedGroup 6 0x1e344548379073a2c2c86a87df1312186c108894c8053005c015802500ee0a0400f80d50f6a0af42fd8029202e2f5c02086e9142626c451e893d07aa0b44189837f1402154c50f870301a601740338a47014226648fa829081430854336882280cf0f4c1e782d280bb009406a802b002e00a403b82bd0bf60f82014c2bd004a0a043d28077003e027c06a8b91136a127c9428a1918fe23ac826823112c5005e015802500ee0a0400f809f01aa10cc1e983d1079e1bc402e85fb17ae2e44382849f250a42bc36886770e76005c3d289b5069a274200bc0170052031c4f589a113ae235c4f080a30cd6354202ec09f02120af415a81f312d90106117801e8057035437a82d517ae0094140801f013e22545c8402581aa007c3e3802b00ba1bd406880af05aa0094020831f08661ef42e386770f260f4c1e4801707a2019c1c080cf075a06cc0db80a501421b6438988a9116243fc450866b0ee61ddc5d486a90e561ccc398847108e6021c36888331912190c3b59279195503462e38b5503ee1012067c83921fe20ec45680250702010418f802b0f261c4c358866b0ee5019e02e802500820c7c00f80d50f7a1e4c15e8067019e22d43ee83ad036606dc48f92cf11d5033e020802b003e03543de85f1004a0c7c3c987130db206ec50c406781aa009400f87bd06fa08b48fa899c80bb01040158025003e03543de879300ba26d42f882bd069a2744033837f12860d241b1891e80cf49cc45a87dd069a274418f83ad06c606ac48f83491285017606a801f00ba027c084829b08661ef401585c70cee0c340cf405d804a0e04020802b0f26019c067854300821b6c0128381063e035400f84330f7a00ac2e386770f2610a400b866b0be22ea43b9877724e61ad429c88a9116a0d8c36688890fba172c1d68213042a068c0db81ab010e034402e88cb11e223b447b8c891541034600f80d50a4e167a067c02500820c7c015801f01aa1ef43c9899f0be2033c17e86b10e2622d43ee83ad036606ac47c83491249033e18f88c5119222b43ee8713075a1b640d981b7134a23e45a488d280cf00941c080410056007c3c98733069a0bbc18f88c5119222b43ee834d075a0d440db85f111f2234c3898b4904cd0106012801f01aa1f1c02089b10522009400f80d50f8e01044d883130f7a294c1c0802b0cd60af42e3879307a60f4416b873b23ea266410a80670da21bc42028a3d157614dc44887dd104a0eb4040827e8083007c06a87bd0f8e294c015866b004a0af43c983d307a20b5437a804113961cec368806786120d1a020c3810e661dcc46487dd019e0c6c4af81ef069e25f2015c025003e03543de87c70f260f4c1e7802b14a6291c15e83810926179c033872b0e760ab44e58477069a28044d8861b12be0c6c02080cf875a0d440db8917259e239a033c01f01aa1f1c0158a470e120f4c1e8806713620b54042c6f50da1019e00f80d50f8e00ac5238709004a0f4c1e8834d13960b5c36891f50056007c06a87c7148e1ef4219867b0a0e2d42020c83921fe4e643b9936f133100ae012801f01aa1ef43c9802b00ce010404280af019e03444da89490702035c4d68937157e22a40d981ab21fe23e449282fd06921ccc4cf40d78c2615f2068c709019e02bc012831f01aa1e4c1e983d10db60d3406886f10d9a1b4439d881d1295034606780850711033e04280af003e03543de84330a0e186c30a86650cf6009418f879301aa47d406789ad13461b5c43340cf863e1b6c1a68ba908ee26ea057c2bd0049021601282bd003e03543de80250e121bd41e983d105aa1b4439d822d063e1e4c04288a9116a43fc3ee83ad0e121bd41e983d105aa1b4439d822d0e560f3c0d981b7035602bc96788eb04a21dcc9b788d0815f1cac48f88cb11da094419580d7204a23da052c5230f2e232a050c09f01aa08d49678232810b035438486f507a60f4416a86d10eae009418f8793013e4acc38986d92096283c30981fd13de29b415c40418056009418f801f01aa1ef43c98a4b057a0e0402089af010a0eb441d88ad0e261b640dd8a1080cf00ac012831f003e03543de87930926292c15e8381008226bc37a8067116a1f741d68085836606dc48992cf11c9019e3c983d325661c4c51c86d90b8a28443af8c6280830c7c93988b506c60d343ee891313920eb41a481ab127500ae012801f01aa1ef41e985e70bfa182c2498bff12ba1bc42e2865503ee25ec1b089ae804b007c06a87c7013e279401285e70be2182c6064025813e1e4c06a801f0f7a27ac01287c713ca019c1e983d1010a1b4439d89b700822314456875700562ccc1758c60810b1e4c04f801f01aa1f1c4f286f513421bc44ef8af31156209c37989d705c24b7c46b809d014a1b9447f406785aa0b5c4d089b706321b6c02088c5115a1eac38985e70be23032020c733070e0f4c1e782510ee606e44c44025813e007c06a87bd13d610cc384931713c219ac666802519ea33bc04f80d5091600ae63189d6804b027c00f80d50f7a27ac38489e10cd61c2c4ec8433262e1f1c4f2852113ae130c677401f81aa007c02082810eae1d74012809f0056276c1e9801707a2406423c86d1198217ec14d817700063c84648807f195d01063c98077004a08ac66f869b0bf50096015801f013e0354219842907a600943af87590502)) (q (ReplayFast.packedGroup 6 0x21348168b1f1a3e0eec8bf82cb1a2e0e0c863424d89d6122c2bd8199049a14521e0c491006a222a1d6cf571c623c14019844b02210eae62c8c49011230da17ec69f1a3d0b7e9f78f8c85a300cc088426788a608be0ab82de842f112c24340fba0ae16fc07d8267027d03ee2df90570c6e085c64c931702ee4814117807325ca0b4417e80fb1b06022468640fb88b6477c12082fb07f603ec349817d057601c48f4803d21e22104397884d23ee189a07dc24105f60dd46858d0704aa0d0409e8589015620c4682842301f60b8c68f91210d010dd6044825b00660c8c6ab82dd85ba016217ecd8b01123452117c637042e4c5c82b8c9902ee4814117425788222b92117cdbb1b32415c6888c991b0e095c8c74217a0ae08bc2f38a65042e0eb215bc0ab1a41085e15b8d03047634a209fc217027e24cc0458d1085bb16243f042bb9a82022468240a9857602a2117c06520ae16fc1178a65056609ac75d9251047e4ae49038153257d08be82b80650c6e2994159826b22fa4a8c92891bb047e4a4c164842f087a114c1d1874920f20b74139822f1546171c1d5807d05fa341c68a8467068204f41ba884e8757415c0328a651b323444032803302220eaa1d8cd8700fe35ca074c90b1edd017670b8e551c9213b402e40db81d2036a1d6c5e707be37dc74e8ea304750eae2f383df19c208ea126c869000209321d3ce1718f631f41ef863708a6081c7db81611e72392471e8497092a43f483783fd0eb20d044dc86d10b72103a1ccc13d1c2d0e360a581391d910e2e43c867a8713114c11584f3054616ec2e18aaa870f36e422983df0c6e0144115883f040e13c42798d5d1b7a12d4253834b06822f0a154c4530456095c27384f51926357206bc17d01ad09c61548270870713a4445853d07c90e062b58e5486ff08ec7c6437d812a024c280437b8e6a1ef43b342af8f7a4b1a116c67921aa0a3a0f0c349233d02d60f0803b00a2118c8988209045a02c405a82ae86f3014410790b50ece1aec374837921c210544e04379841216ac8024363953617f454f435b890a026a1abc2f50602091467243518456005c5904349860a42a486a433f82a23522191ca9d02762562190d237045508c61188ab6863f052c761431d892e487a0c7d0f5249e063c1a3431b891616c41eb43198f0622ea18bcf3907764064077913d283a061438f8ca926b2175496143158d32347a151c45305450c4e990875b04fd0c3627f91fa85fb0f7c14a42f1887e110471f42ef80263a6215cc63b05710bae342868d1cd503de14480f723fd0b8650684b509e214b216fc4f523810b5e0aa91ac85a716042b48d9522fe3632168c441087e3672162c58303050abe1579286857b10ac3c3818b0ac50ae627c81b8856f0fec694429d853a2e6a15ac7070126490475242ad873e4a22154c4f90c7e06e2151c63723d50a463a8913883d3024c37381e8850334dc0ee8de884ff083c138d317205206e20c1c1831ae1099e48182b2802f005c5954251802e2a4a11ac017150d08ce00b85248463005c73c40e3802e038a117c017118d08b600b90108457005c7434221802e408a10fc0171b95086e00b840c842b005c9224213802e4daa108c0172425083e00b8736840f005c96241e9802e49320e6c017250506f600b90268377005c80641b9802e10ea0d8c0171ff100b600b802c8307060c0d88d6f208a02246b641a59ea23d3a0c1c1a5036204fc6be81a5188631140dc82b30512060a0dcc0e1213506de1398110836b096c9df41b3a5724afa0d8cd09034b35c40d881a51ade23cc6bb83fb079a118482b8d7d0ea210fc12e8633282235548d6826902b234fc248803509ca1a542d780d11af506960d28d24836306940d641af90b621720d6cd25010635b20d5c4910a2906960d281ab11e635da0d5c1a501c244bc00792671afa41b41448d710c66110c0b8845b079a50443a88d55032235e427485692616289443b88690a92145c3b781290bf219ea0d2cd6f20ae000a0cfc42128210666245857b1115065e48182cd0b5e4984272874d1135029643687f10149034611f82cf0c1203448658b84830709ac480414189d215a4445410990b61aca07bc70923a1017e897800f106a017c216931681d318dc5b593170b9e03a207ad255156d036e06d925081e309a4144890081df13bc95740e9802e18dc0288453086e47f2070cbd51afd036e31b91bb051209ac11f867b058e1cd43df90b481af054c4d540d586962a9a069c21d0c2a42a2068c6fb2171033e24084832476177a057c6f7232102b60978a4281533b5c0548f5b091e3b62054c48b091a3b4a052c0ad000202a2051c0170442089c01640a19be640e4987409f802e467c97d878c80ef4c3c8548df280cf00c4946405d82f215c4817404180fa3a32015c2190cf100a617d9174804b4d2c6be401f9b660fec6e04017803e005c2f3802500ee0a0404f80d507a60f3c3508b910bf62f5c17886f121c2101200fc0170bce009403b80d50dd24fd439190fb17ae1c041c184930bea27f200bc02b004a01dc00f809f01aa005c01489a113be010424f928513ae235c1ea89d5209a0424118894c8083027c015802913420b4400b89df004a01dc140801f01aa10cc5c889e50e6a405c37e8319008224ac4eb83d513aa154c4ec80d310c2130c29c92c121a2) (q (ReplayFast.packedGroup 6 0x18dc98b829b0d9a09ac9c48b15047a079c0fc86972472119607183d2874318dc98b826b07060b7601d829b0d9a08a4060818b8832012c879409d8866012431b931705361b3413591f30cba10bc839809d08ca05b401d93e3031608a44c982dd061d062e143818b07410b7687982dc88cb09ac32e91f3085e18dc98b84750dea119c23290b925224e0223cc77d0b321f52232c29b0d9a4f8c2324475813a0124135865d20e610cc31b931705361b349738205154e0ebc239c697023712cc1e9409d809209ac32e907308664d8c04e816d055a046c1d78aa6855b1bd485c9381047a2c5208dc049013a05b4135865d086618dc98b829b0d9a16b497382050d2e0334963867b058616748ac40cd85361b343ad87550da212c41e9409d84d610cc1c1811b04d64f8c01d809d23e610bc32e843300924d8c31b931705361b342d682292472264c0e6830f21e6033415680e50962063420c8473265a0b940f2938b0da24c3c3aa87630b3a2fd45338c0709b21c5a239c6f327990ab631b931721e648e413581c303820a8415682cf05960fdc0f28675265a29c43ea8c2d07d3226468f411b84d6197408d846707d111c609e8e1e88cf0a1c944877f10791196114822086c70d8c30586011611046e01d9425023508a601d801b004e024434b820305c60c3c654822887d318dc98b829b0d9a09ac8f993e3085e08840488e76844300ec4c9830f247245e41e9411b8076307c97380c920e20f4a024c637262e0a6c366826b0b5a012411084fb086628748bf81810132170c32982b5012e152c0c6872f21721e0c1ed86770e8e158c08d83e906d20e8e7798e11029e397a15ac18109f6014c98b81211d4a4904201860f0686073c0dd82ce813318dc98b82b508c602620d9c3a316c62c8c5d68355177905fe049803b08462c6482580c880930a6c3668433009205fc23181b286d32ba4554836915b50f6e7bc85f307b61ea45f8446384d60bdc2189381087707dc32e41b38c6e4c5c21b809984d6197495c90cb01320b3a0bfc4330c6e4c5c14d86cd0b5a025c15a85c3240205fc14d86cd08660ad404b80530c6e4c5c0d981bb847a48e40dd41b38c6e014c2d6829b0d9a4c5c21982b50b8648041288097036609ac94982cf039e063420c876308710dbe21d836f176e0d845f5436f86de0da45d5443b96c22e2c1b28b6e88732ec45bd836f18110ad604b8637262e09ac32e92b9040a02640bfc28702fe490c94440998d2e20dc28540978c6e4c5c1358013004e025c04c820304164d4c11e8697195215320d9c4330c6e4c5c14d86cd04d616b40d985c324022c649ab812524820d0c5578ffd0d2e4d22024c637262e0a6c366826b0b5a024c0a9804903660a1c0bf85c3056a4a2221bc26b0b8607dc85c82ce836706cc32e4431850e10c21d1c3a3268e2d8a219d36305650126049803b05361b3413584230192030420c907107e600740248697040510c69448393058d10b680e8214855b18dc98b8429050e0ab2214d35924720fca211c09300a60b9417192010dce4afc91c82150cb9069684081a4881b0a6c366840c882b11647c9440d809e115c91d821f0c6e09b49649317187a3a042ec9236880b36846b280ab1a9906b66c5814f1a81022e079808b0359100e92090c9068d0ff631b919b22e10f960a4814f1a7d0f862c1942a87bf480491d43d7a58e4a22002c113000a01b21eac6d1095e0f4e20c83f287a306dc6ac43cf8ab20fda1e4c0891b090ec66958d0e874f02247aa4323888e0c8a1c4c05d00810e1e60c93ef1f05066620381988647277443781aa85bb06148e942a98d46133a0bdd0a90cf901060208e431ec901060208df5010638ba020c0890081017631b805d02f6415c09f829b04d60a2436680de82f7017482b82b281f70ec4696405d81f60f7c82b817b00ba0bf416e8223082634441c38d991a8a361c22582a885bb0e2402e905705fa05dc03992e50756477c17d817b01f60f7c11180670d2606d62e88d991b76096c6ae832300660b72033c1b51b3101760bd905701f60f7c532826b0446104c1c183c908a632ec41b805d00ce05849278d5d02720c9612d8aa880cf415c53283c908a647cc2d780fb07be088c0bd8d9900ba0c9442587e90896351412d806680bb415c53283c904d60e0c2298cbb106e47cc61e80fb07be104c111817b1bee0f3c927805d074e39321e7ce5518fa20dc3ac8e0704ce385c1a0813513722b2c10f8527258e2f143d18bca84cf152c13343c98712415c53280fb07be088c0bd8d99047617440198d2d1b76096c0a885b700b106d66dd81b51a890e260bd90571a210e0e14383af059505ee07d86430d8605ec17e83830112363c1e48389099d0f2607d838302f60bf40448d8f0806190c361807325ca415c1d583759b0602246c5844523be0bec12d8375277e1a4c15d438381f605ec82b82fd1a321a8c68542fd84d64d7a0bdd05701f60f7c532829b04d6088c0bd8c3d05fa01f43c0869f1a750bf682b8a6502f6114c8f985cd04d630f417e417b82f601f46988d2900fa096c9b38d2e82f7415c5328d0320ae0bc407d83df044609ac32186c31a1a346468a83831a0a05ec683813d078f0934689417b986e0bf401d83bb25260b2c11e8237050e32a4879817b23450e0e01f845b015612448f48035029e341c42088470fd6) (ReplayFast.packedGroup 6 0x18dc01085ad262e0d4c41b808516ae0d8c20c8051041e18dc9928b57008e4c5c2d6864307e6143c24085010da215543ad897f1bce2bac3ce8ae6810b05f49e8811f09fa1ce416d808505dd0ab61568bc9174a0d7c5d943438f661ee45f74127824e4904201867b06860a3a1a9c11d280d0bde92090c920dd0b961ad822a85ab0b5461587b517d50b761d183631bcd0b66023903b0fa219d42c942d58f621ebc3d48be8856b3bdc7d08e69277e3fd2156cae915960d6456242a1a5162992132c04714c903961b480e50f360dcc1b38be4839700cc87541b58e9606d40e542399b2a08e41c042298e164eea110d3d31675082e15483ad0d420e02060c0c127722f42060c0c106ca0d645dd40c1974e0d4c5d540218c6e0124010811d0181082608e93171d4a0d0c20141e583ca07b6557824f0cf507963a9837b03b103b617c81df00560822010c0490042024677e8a648043012405980210c6e4c5c04882e3247203b40b5811b07a64d641508559155d046e03991de81db02cc31b931705c602c401d8053132610642144091809202cc31b9317012e062c04840b38602046a048c049012202cc97f852f01d902ce04b80490166062453241a1955e030e147867a8167008404880b30092025c0e081c302a618dc98b85ad03ca286c01581a125b2442402381b10cba1bcc06187d520961d9a061c675018611f41fb41e5807618dc98b82090676077c88b8a6481230124010809702a600ec31b80c72112006c048809500560be40f2828f03424a242ac83d283cb4cc425b8904830b1f5c3bc91ec82370bd412282d881db443487881ec819b2e4c4a040218c6e008408e80490183501c53240218092008416a82e314ca18dc98b80c101220c3c92b85db0cf1030602882208057286c0158244804318dc0248185009218dc98b809701da286c060803b0b5a47e40c591270042307c06280cd004e0254837820b0236027432c86f3041e1b42076c637262e00eca0c8209031603b2060c637009203040c2c11d030907361d9851307264a220ddc0e50139061617b8305048a43c41468a64823b0e7c1cd867a8183012432186c30c6e4c5c01d811d0416009c0ef80c121e604fa08ec0970c861b0c31b93170076062c60f80c50036009c04882090236074c0ed91dd07a5046e98b8aed07724484015d0150055039607284711cbd03960a881391e4d030e379909c813b27dc5618ac706a62b0204bc13f009309ac04b809d009210c4233843a813b025c219826b26be10dc13582ad0cb9012604b8433009218dc98b829b0d9a09ac114818b05ca0b8c91c809d017e030c0fb821527120b3c94981cf049642d439a8a2b082a118a061c29b0d9a18dc98b82e3247209ac9af91f3085e07340f2841927164c3c7278f8d12fe08ea04ec29b0d9a18dc98b809705c648e4219818b04d608a401d80490b5a108c061906f03da033404e8215015e4e2447d87550e6a24748c6409d85361b3431b931705c609ac114809d23e5033613283991c9502661bf8e4e812f10cc1358383086609ac0248637262e0a6c36685ad01ca02642e180cd02da014c04b9201037648ec12882b5059e4a4c0e784190ec62c3421c40cd84d64d7c14d86cd019a046c41b83a1154e436c1dd8bcd25110336135935f0c6e4c5c066883707422a9c34b90db077606141eb40cd84d618dc9c493d9023a0db40668b56823b4c5c920906f023a2abc0dd934907b1046e13593d905ba046c5ab43a184d620dc23d83bb154d0b7613593d906da41bc08dc09702410266072843304d64d7c31b931705361b3432e809925ce081441b816d0d2e2a9c1dd90db2512046c96340e5886609ac0248637262e0a6c36685ad007608a416e8153087a170c0c580c7074208f434b81bb24724e240f680af01ca1d5439a81c30cf628ac13983819caa3e4c2e88380874300ec063829b0d9a080c16782c9003a0ed40e083a0887b10cc1358637262e0b740a9829b0d9a08a402491f30cba4b9c102843d046e1a5c87991ab0de603940e082cb04e63664688838185a235720e5ce4b07023932066c097024902762178220809318dc98b829b0d9a09ac024809d0b8603340b681cb016202fc0fb8a4d05c610c491c818d042a118e20c872726fe27fc46c84d913d9072e219826b07060124066816d007602742198637262e0a6c366826b0b5a08a423283b5039648e4231446584d60a6c3668637262e0124066816d045200ec04e84330b5a0b3c11e8237247243cc231c0c7088b412c057c0af07a50e8665480e5a79a03920f6d2ff07a5033621981ed019a0a1c1d784632512490422240cd83da02742e1936304d60e84024906f019a07b45ab809d086618dc98b829b0d9a11141dd83b5247211cc243444584d62a9a066c1ed013a170c9b1826b019a0e860fb90b9162907b601d809d08660e840f6826b05361b3431b931703ee10c411482e3247200b49c484450776013488590b4888b027421983a104d607dc16742f1888a0bc2066c43304d60e0c0248433013a0e845ab8637262e0a6c366826b20de033455383b52472121c0f381f90d2e475494492c727121192243c26b06da11ee32982012186083c23ac02304050db61b68ab10f5a2a92066c43326c618dc98b829b0d9a16b41dd847508f608f434b9239019911ee1358b1488eb10cc1dd809d26c6))))) (q (q (q (ReplayFast.packedGroup 6 0x2db45af834d16cd00560248015009600741b9816e803b012400a804b0c6e304c56c802d004200ec1ab809b01224dcc0268203003a008c0424091802a00b431b8049009600ec1ab809b0122304c98b8021259210bc2168015005a18dc024804b00760d5c04d8091259210bc4c993d918262b6498b80210b5a080c063801d015e025c609815307861de433d8747022e093a04bc37302d5024605880a880970054024804b02da025c08a8090812f012401080972116099410a409780420124025908b0b5a18dc98b81770b8600540b6920104a200b404b404b805a005431b93170042170c02485ad00760d5c04e82e3016e194c02582a102d502de05f80b1016e0b8c31b93170042170c2d692c927b210bc10a923921aa047410483ef02d60af490481d926a64e2c3c287d10b390276016804900760d5c00a8637262e00842e185ad013a194c025816b14ca422c0238071037e021204ec02d009218dc04bc09d0365021601d8637262e170c2d6865304a209fc107837d015e031a016c0150c6e4c5c01085c3009216b432186570a1e012c0b583730c6e16b401085c3262e190c287865700960bdc00a816d02d619540ff81fd03d60124532908b008e4cc49a8822b005a03041be873f0fa606d200ac637262e00842e18049010a00540bb908b012e42e404d80c30ca60804128820f04064d4c00e848107a5030e04280150042170c04b90b90c6e01240bb809b01524f6404e812516ae0db2054c0132815025e0248015211605dc31b93170042170c2d6809705ce48d4054865304a209fc025820f027e4d4c0e9848108324c8c88340a9802a008404b92350e5e0124532813f2662076c16c859c812f012431b8097013b299409f804700e205f417b4097810a2a9a026c2e30c6e304c1de804d262e4a2c91c85c3012e1d4c09381e4812f18dc609931725924f6421782e30c6e48e41df8215012a2c949a94015802a0b8c042804900760d5c31b9317054204fa00ac085009200ec1ab8637262e00842d680970136080c00e84450029026e541832f0055025e0108085009200ec1ab80970c6e0bdc55340978c6e4c5c2e185ad240205fa042c637262e00842e180490b5a190c0f581fd03fe195c32a850f00960bdc0428b57211648ec04e809704ca00b204bc637262e121461c809b26a614bc17d830700521cfc94580c2810b16b401085c30c6e195c321850f0092021404b8c0f211648ec13880a90716011c1c7828e8153021401085c3012e22040248c0f0caa16b431b93170cae190c287804b027e48ec138838b10f209cc1c7824f039208e4570820b0199025e0248265009200840fe86550b5a170c31b93170cae190c287804b05ee021409f81ff206e193c20c81bb031603e41f983f507b6278c0678787096d021631b80210b864c5c321850f03fe07f4024813f010a0ecc0c5864e810b190c024802103fa19542e18637262e143c09f81ff14ca025c327404b80a60f7a010c0a90092012c541808520a6286c01081770c6e00ac1948a65027e011c038883702fa05b40ea40a98092012c541808520a600840bb863700560ca4532813f008e01c40be816d01b1012e0428021009204fc02580a901fa07140e88331039a464a054c04b009204fc08f80a88097012409f804b06e6012c0248021027e0484865824b040a19641a98a648243012c0248021010a18dc048813f023a07241df833305ba0fac1b38b568153012c0428021009241040548419261e0b92025c0490042021409f812102da012c0488637023a06040be92c7024f2abc874867a80970084090816d0092021409f86370cb6197421582530832012c397930f12fe0ad404881c303021d8c89a404b809618dc17790f107e6071c77e8126838f05f48749035251104860248021010a04fc0e981db0b3a0ba405440d996ae0bdc04e4085810a012431b80d920ca0cd45418301005503660248085027e03640e2809081b30124042813f01b2047e0df809081b3012406c8a650c6e1d540108403009204fc2d6811f06b5036632180490042021409f8637262e4c84877850f0242036420c801b221e0fca090c7d722b20c7c19c852e81b3071c090835a812f011c038807301b2071c18f408583c618dc0108049012e021416d81ed02da0d7c1b442db8f7e0ee4557824483db021404b81e30c6e076c0e987bd155e19ec024824505ea2a0c31b931714362e243aa80210b5a100c1ac90e9008e075616d8aa6810b025c0f18021009218dc042835f03aa070486587bf076643c40f641d5804205b40248368810b025c0f18021009218dc04281db03aa432c12587bf040a2abc33d865906a643a2042c09703c61d5431b87bd0f962abc33d81d30c6e4c5c01080490b5a100c874808506b72d5c05441e383c60124010813f06b605b41b48373838202421b4c1d906cf05f4532435b83c6012409f8637262e190c0ed83b30772143c08d8a6483c7012432e841900960d6c0f181f1048a443454882d914c90d6e31b8049004204fc20c804b26420d6c1afd35114c90d6e20c931701522d5c17293af26ae4c3c89087c103a619ec08e817d051d02a620c80a912fe17fc57140a989362a540548ade863f1f4c3eb877f22dd0b9618f8e0d029e396a16dc0510cb20b940d8411f86b205f416d811e86b318dc98b875b0eaa480420188b886a7) (ReplayFast.packedGroup 6 0xab402e81c322d219d405b409f81fa09ac1378019013e033c09f8637018f304c98b83b90235027e07e826b04de04fc02e8015003203f404f8413018e4e2c072d30f1b61031e02e801504a609bc13586370446104c020919b05460bbc878807102fa41bc1568d0f025206fc0b6918901c9027e07e826b04de04fc00a841301fa195c0ff81eb003217a4135826f00ba18dc58b877926a6031c242809f1b62010408287c1008a01da063c01500ba08ac020409f803217a400a8637162e1de49a980fd03fe07f40f5826b04de0174278847f090a01040828043008a0c7c063809e81fb03f400a80190cba4b2401084570c6e017411184131b6204543e1809b01862cb208ac01501fa1974964802108ae04640fb8115027d046692081b2822b017400a80fd0cba36c420982232592008422b811500ee37cc11386751635045631b9317002a0174020928b01864904196801c812b025490c40fd803218dc98b865d2592115c07e8115059e49841594115802a034c5b582b281fb005400c865d2592008422b82fd0776490458a81f7036503e635086a51f4d033e00a83888187095412d8e2e817f3eb4723807d1d4d02f61c393ef1f0102c624180b0804318dc58b40198c6e008422990570032196a059cfad1c8e02246ca4021802a105c010409f83b2076c08c816c8043030c31b80bd0c0e02cc00a805d013e00841c983850d8a19741298aed181e2b3406c8fbe8043027c0618637017a181c00a822301660174020802106d62bb455983c3017e43c403881c10559008631b8021065e0c9c102402186d600841e2811b0e1217b4668409f818618dc05e8607002a02cc02e809f14ca01cc09f92e50f1a1b142f080b7938236c204fc0c30c6e02f43038015044602cc02e80b7013e01041d5813f1a1e01cc972928b05c603e204fc2530c6e181c00a822300ba01041d5813f00e602fc972928b055a04a406781f120ca027c00d8d0f01ca122406380f980ce02241ba40e58ba2072c1d38f80813f04fc84581b1207601c408a82730386027c11c40cfa1e20dc419d40b780ba00540598223017a030c31b8607019a033c8c58041075604fc038928b02fa02da06cce451f663ed461d8f82819f0ca401040cd8b3a1d8c1b740c3802a105c8568637017a181c00a80b300ba030c0208073221a43c481d8675168e36c2061d0ad0c6e02f4303801501660174061833320a60efc8788391051a0102061d0ad0c6e02f43038015044602cc02e8041027e030c05f90f100e20ab40e180c10e9636a2061c337004102fe31b8677155e17843628402817b415c00c409f817a027c7ac8be2816f0394171816c813f302c6048795180d006602e8015016636c400c84130c6e01040288349162e027c32b80b7013601cc03b40b7802a18dc58b882b00ba02cc2098019008216ec03985e1036607dc6f98db0803302cc31b801908ae09bc3304019802a42bc02e86370032195c19080408033170c00a8637162e20ac00c40b384d6005431b865d162e0d243c686c71976114c02e84130446167481b904b0ec612d45fa8c09180e2ff43d484c31f6102c607184bc815f06cc0fb8df3058e089403b404b9c8a08ec7c14019a15a22040d940158c86005400c850f0ba62a8c39a863721aa4c5c2df85ad00960c0c3be820d0c4e482c37490f1124e1b42025c6370ba6435455193170b7e44942d692c7055e230c3df8a3b030a090410684b11571006600a934524a205dc00a86370b7e174c551925121aa4c5c9a285ad00320c0c3be8783041a189c90590f107ee12bc38e828b14c9006600a86370b7e196c21793350ba62a8c92890d5262e4d142d680190ef229942e9804705160fdc88781b10c4e1c7c38d830f09621b4200cc5d321aa1e3436386b9003208b418584b70a5d00662e990d5008e0a2c1fb8b65221e0bec0d89144802b0054025821f0032422a04eca9107863ce41df4019802a012c10f80190452114c2d6829b23e632ec36685c30eb20f52025c09d0096415c0bb404b813a005422985ad0c6e02dc05f8015013a012c31b80af0c0e04fa057c0b7016102760258015081a10ca025c09d018609bc00a845323e60a8c31b8b290c8602bc17a83010d8631ec0598723048a196c66d838d0096147c1b140af813a005431b80b708a647cc05787610cb502be05780148187005431b84530cbd02fe8458e80813b00542d686430b8602dc05f826b0a1e027205fc015187a02fc2e185ad0186414c06683bf05fe0272066c5ad05ea0c9c25c8cc3002211d2061c0bf002a114c31b829b075e0ed465d86cd24721d64963841926a62abc1f984b1061d02fe2e180150b5a18dc32180bf04d6143c110809c817f170c00a8b290b5a02fc183830905fe12e4661801908320fcc25b86c70696106458889b912de0d3c4e940bf8b8600542d68643016e02fc061850f0971030e0258014817f005459480b7083230f481b84530b5a18dc14d8cbb0d9a0bdc3ac8e81258e4d4c00c83f309621a5c58889b913fe274c4a78a510c163ca205bc637262d02c62e180af8b5a027625c804ba116330a024d0ad209e0812016c04b005a012482a8f3e812f13dc58e40918f5e0d0a042c03500663412026d22d0565012e0d289c51e8d01262bc856b1e7900b62c58f510aea3d2a010ca831436091480a82190cfd005682b8014803b)) (q (ReplayFast.packedGroup 6 0x1d54201804d04461d7c00e865903e208ac6d88413138243849db813f1a1e449c1e48066809b2a0c50d87bb066e443480a82190cf9010602e80150046010404f404b80ba005431b80230152012a020c64300ba00542bb801900221eec3e387050c6e008c05480210ebe088c020919b155e19dc41b85e1016a1cbc10290f10cb208ac209804d093a05b45ab8acb158a0d3456d404da76e01c40be813e8047415c31b80150022190c02e857700321954010802303ee01348cd88370446104c00e404d802a0174025c0210081008e31b80150022190c02e85770032080432a80210eaa104c6d8804100a201dc3dd8b168043415c135864300ba00542bb801900221d6c31b80230f7e0edc0108677251216ac1618fb880430044011864300ba00542bb80190f7e0082011c26b00460a24165402380ba005400bc3b11b51004682b80150c8601742bb8019002202cc028821f012d0046321805d002a15dc00c80b308a6005c125804d043e0044011804b23e60272025c21f0c86017400a85770032195420780bd012225bc02580c280ef2c0c03b8df326a60be40ef8095014502ce321805d002a15dc00c80b300a2033c05f80c0819f0054321805d0aee00640598097812e030600b80c1049618dc04dc4131b62026c98740978ca6025a060c63704d60a2406f40b380ba00540598040817f18dc2dd85c30ca609c2059c04d0c86017400a85770032005c12582230826012c048930f13820b0c11b90e106321aec3b340918c6e16ec2e1865304e227fc30585f1129e034c4fd404d80ba0054020826b002e190c02e80150aee006431b82230826012c02680b318260b0c899404d802e190c02e80150aee006408292c7009a034c161867c809b0054321805d0aee006400b82230096104c135824b023201da00bd0570122017400a8017043e014405f82b1081e02f44e987b513fd005e067805d002a104c0208db10c86017400a857700320134048801701824c3a00bd0ad21461ba410287670cb2005a067c0910c6e4c5c135864300ba00542bb80cf05122dac167821d160208f407a40cf802a0134135841300ba088c02580b30c8615dc00c90a30183270487086bb0d8a1d9a059c205215a4c3a048d0570c86017400a85770032024402686370182114c8f980cf00a208cc05990a315064b1c61640cf809a030422991f3019d0306321805d002a15dc00c8091009a030406a82530cb207c405980d906f2010206ac0c10c86017400a85770032024405980c32146088c2098a8317022db496387a11705030600a863704d6088c20980c126be0a242d0802d0cf62dec5ef882b069e2f12060c0150122104c111804d0c8601742bb80192146012c2ce8763180e17f460140b7853e0a745a040a988ae492a048c04d00ba0054048809f88260392048c64300ba00542bb939f00310136321805d002a15dc00c86370b76170c329804d04e2027c02880912146034c33c8219045a088c20989ff0bee012a048c6370c86017400a85770032194c2dd85c3009a09c4028809f01210076061801c809b0054321805d0aee00640268653022a025e31b822b03c22c5a026c05d002a190c2bb80190446104c04b80b72146034c0608b6b0152149c02640a98c86017400a8577003202dc851865501520a1c16540a9802a034c5b59057015103062d0802d17be301460385f10f6a3efa05bc0150c8601742bb92230031025e00a864300ba15dc00c8655012e07dc05b859d0eb2149c28e80c106122c6406a40c183ee195441b8aa6816f025c00a864300ba15dc00c90a320ae0bf432a83830153005402e92c7185a02fa04bc05d002a415c17e80918c8615dc00c86551629006600a805d0c6e006404880970efa4c5c6098b17155e19dc30382a3264203e432e85e10d8a06841a3916b15aa2b4c05a816f082e02f415640978c6e025c32d80971976006405480ec812f025c07c8015082e0244394805d018202da07cc26b0cb9025e22b811d027e047404b801500421c1c04880c1082e1ca402e928b05f201dc07c411d812e005404880c10cae2c1a04bc0150122030432b8457082e0174076809702330a0c16440a9802a017405440ed802a006402e85bb0b86027c02040c18c6e026c13582c3046e483432e40918032005431b80910efa43bc58b86070cba09ac09f40b7a61e03e204fc637009e115c1384097817a40dc03b804a8123005420b8637012e181c00c809f002a017432d865d085609ac09f80f902322a0c50d81ef005607c407683371382178436586c5068e046c05b82a9018202447d6411b83124e4208cc05d002a197413580f90c6e181c09f930f215a03f687892a081f33efc07c8f6a815331441a840978b8616ec00c809f00a2005431b931704e22c5c1a4809708ae195c3c180fd027e062405481f72542006c08c40a9813e18dc2dd80510032170c13884570cae4c5c00a8b170f06025c1a4821f031202a4038928b00360b8c19592ab02da074a054c0a902334aac8cb81b281fb00545b580d3059d027e00a805d0c6e027c31b80fd002a07cc0fb8119162d027e303809f0cb9045682b804081fb005402e80fd2592115c58a4105860a0e4c1c7817a81fb09bc04fc26b0081006607e826b04de006400a805d0c6e027c0f98a8303de026c0158041066e1f443eb9241016f04fc00a84130446) (ReplayFast.packedGroup 6 0x114c44e826b002e006401f802d005200446e18d1108a61e4c0088771075215e40a2804b0b46199c04b8bed160a2c9c08b8b4517a60d545dc404b88a61e4c3b883a90af205c487a85a30022199c5f690df034e29ea014c26b0022370c3b883a908a615e43c980b50022199c04b8bed264e2c9c0ba825b1c2d005e0168579007e00643c980110b420ea400b83c300521d3c5f590d117da1dc46e140299faa1a3c7b740178132012c016803f002e36ec01483cb02921d3c73d402980223f540148e52809700fc6cc402d807e00640088f450096006401f8f31005a02c402e40b58f26168a058c453113901763c9802d00223d143b885a300ba15c479d405d9c46004422987930162014402e826b04b62e32058c19d1c45025e3338b8c805b00447a2802d00971a3c795402d9e7a13a43c9802d00223d14234809704da115c9338061006e04a40258ecc812f00447a28f3d0796388c03bc0330fc9017639e87890e7e06e201fc6a5007e0074008868d1b261a34229889d00223472013c0271afd00fe00c801d00221a3402e8d930d1a11742ba803f08ee34746eb926721c600dc6a8403f9c563d3422b826d24ce018401b8129012e3b42013c0811a71007634680190022021c6bf4019803202c46de4019807e1a3c05880b70032361c9158d108033007401f80b1016a02dc00c83cb0ee21e4c008844b006602ec7b2846900a218d412d80bd02ae215c0be883f2302009c03b8ed50e82052c02c8afb151e15043f040bd84b618d478282c109da02f205dc01d007e1dc43c98c99017502f609c81088177096c22980110826088c13586671705006634486cd0ee200646c3804700a21e4c0089297266648ac9e383b51c2e393c3c7906f068233a45df87b10f722f6c5e986510465006699992d704e600cc2258018816f02d4058803f003a02dc6dd84471a22216484c891516f23bec43440b7816202d412d8c3b1b7502d66cc80b18d1a00fa057d33307a24b5a01fc03f015e004405840b381123472058c08920ae3472057c0111b8602bc0088d92815f00740088c990d3e379204cc45711390076057868f013200746c340af813200fa054c0831a650266346801d002234e400880831b25025e274804a80bb1a346d2403f8022370a014c25b187500763c9829b0d9a005682b8a650022005400e826b0b7e08fc67492a320f20b248e68fb8803b004400e8029015236fa014c0290d1a3472014c07d220900660888d5c802b005499a826f24a2299200bc5d110c60bc471e4015802e00540b1922c802b299400a805d0039005613580190cba16ec1d783b52712004420c8a9924720054014401994ca005c229801104d6197433386610b860064209803f0e42025c0578de6812f18ec1a38397286e0c2487a8266807f01241ed4019802e114c13586610cba004433393d900920f6c20c8019058e025c6f340198b4e07dc1f893150366314c0ab9436802f415c53280110032128c135865d0b5e005c04c83e91fce3f8c7598e551f26172401f85d100660ffc8e740998032017602e80b105be0262058c01101531a246e1405d84d6197434f93070b9900761f48dc48033415c00e801908322a6200cc65d0b760064008805d20a64e241d7801480bb299432e85bb002200641da83af24721064014c3f525de0b2200cc0190e0a1c1c1ed8c948033006400ec26b14c90066008865d0b86006400e81f70199007639087630b3a0b546ca8293016e2dbc1558b58803319742dd801127120b3c0fb801503660e54165401583ce08f4801869703f2038c55c40118c860054008805d0b7e4d142dc85770032036c00e8029027e1df402886370b3206248b5860f062500a600880150c8601742bb801901b600a49a2813e8053006431b8011002a190c02e8577262e00a400a8011003200742df841115ca482c07e402984824a2a00ec01100320054321805d0aee18dc98b920501b616e49a285bf003a304c05880a90f7e1d6c3aa87cb0f921b4405983bd22a200a41978327040a1964115847f09fa1204443816b1c26066c5428fae8153004400a864300ba15dc00c80db0b7e02c431b801d18264c5c902933501660ef456a8ad3066643c42cf80a907f902ce31b80b1002a190c02e85770032031c00e40b1802218dc00c801d18260054321805d0aee036c1df832f0666095a054ca3b2075007605880a90022006431b80150c8601742bb9317240a036c9a2813f25164b941208837082200743b1859d15ca2f7c5e2832d069a2ec2054c0a90163004400c8637002a190c02e8577262e036c9a2813f25161044120871f15c902a600880190c6e0054321805d0aee4c5c90280db05164d1409f92e5251609042088ae5027e477c196801d0ec616745ef8c0906ca2ec2051d43705ed028622381aa813f052c19f409d889a0c6a04dc44d0521025e2f380a0812b11340cf4091889a504203bc0130161012681b804880cf112c0e5402186020082026c4f7248d012e2238a2e80832c3c8b2402b87962ad2011c44f121d008618580ba803b13346cb401980ba00540089345002d004600a80110c8601742bb8019003a1efc31b8b170496008404d401d808218dc010864300ba00542bb80110032008c054804d003a11e409f401d802a104c020863700422a0c321805d0aee0044025802b066a0ca400c80230152))) (q (q (ReplayFast.packedGroup 6 0x161c0198011087e03ac6b48ddf02220d0412d845d01e701640d787e104924a52075c033278a0664073c03307961f946e4408b8116032e68a8d07027a10fc1e3408b887e00cc2c3808b1ac229f40db939a811700cc008808b1ad213ac0cc8dce8117022c04bc68b0475022e22f843f2736064c142808b0d1a02ec6b5408b84d60eec2cc929320321a5a03bc23b1a31008e04b802300ee032c6ab8e210115004e22a886524f2004c11740cb80ee008c01d80971ada21946a0812b1b11025e01193c900ef025c03b8006812f025c01d8077000603cc6c580cb1aae28746a091e9108e40b46c5803b1a82124403b800301e6364421f81ad0ea21a1428d82d31b25032e6c584eb007601dc0018d2708c2364421f83cb281d02e6245857b09d610fc1e58751027a4aa432293b480ef415c011c13f00760a9404b80111b26032c008802314ca01dc229875f0b3602e46c28d8d1b1210442b784a705c22ff205cc0110046299403b8d8d08a6166c3af92151aae13b46858efd02e2114c2cd875f242a355c624803b0d9a36248668d4102c2471453a8557120901de9508531273601148a54023812e362c0088d93017236345328d0b0022364c6c4856908be00ec2458077004636149998d568173117c05c80cb8d1a365205cca652542011401e803b266242546c2819303123124366859922424ce40eb80b9057647a407388411aae21340659210817300ec05c8d89082202ca074c6730b2501369e980eb08a6014427781b9057209ac75b9251229e114490384af009a148421a40dda6c603a2064c34104ba107203ec4ef1f860624998859727b605849cd8193254203740eb90ed001e0404064404f88aa058c87e92690b2e13bc0279129046a01f42ca410789da4c02077c45d015d02de22f80b6812318cc0484029a542003c9cd8285031241840af842b0a8e4f6c014406d8512011c036904880e34ccc038403b8076360a03ec455009e081c31e816324d2165c87e86df046a12bc077403b80fa00ec4798d9c80fb1b34686807d1b42041c00886951b45041e03e8da10d16369203ec07d1a52021c6b78c4d23fe369464c91b081bf164c20c80df2645041603e8d3681fb00446ea86cd1a2a01f40438d311aee03dc34a8dd281f335dc0408d3081eb11746ef40ed9a06030468e40df88a6014427784af037218e433990490322154406f81bd063a059a074c41901d103ae0238051043612bc13b932281d34a5c90e932305f60be490740e58b360eec0239331252e4f1c38f91e681c709ac3af83bb229e1f5c45e82c70b860a6439340df89de12bc2a882110ec214b206dc181238500ee01d8d82812304c4275825d012103660a4813d1aa903560c18087051245a400880d5017e064406740d58022346c220915481a70a248b4817d01ee116c06986950185034e97280f7225e010c0088c6501a61a5c8c340d39bc61a7c6f540cf9a0e02bc68d40b5816a37a2066c17d23f61d1406b4071a7360a1403840c7802236cc836928f02fa4f040578d5a817704ec27580ba818702bc6b240c19a36002c68440bd9ace13ac05e40bf9a2e021c6bc40bd8a06346c6b38587017718d412d83410842446205bc0af1aa902d60578d68814b1a5468c40959b9a02546af409b9bba02546b14071831201c400d819309f62b7495592410d8e046a048c0b5013501860a180a50c0500ee01d80910d0a415c6d1403784da115c9338061006e05a2048c03b01223694694801108c2368c05b80af1ab102de01d809105ae34a40408d6e816b0d0443940af84ba0252048cda5002241b49b18da31b2e0f3422d80af1b3e064404840af8022368c9b18d97079a116c0578d6f0c6611049fc40af90b202460488d5880db174c1e7867c80771b34686808700fa35bc694825b015e350c01d806d1b4a1a146d1826b1932368405a82230826365c083901a80db00449b1906d251e368c0be93c100d902be12d84410062460c05787e11b2e21341e6845b016e3694342925f1b46367c64c92a11b4200f44f340b7802241b49478da302fa4f1494040b584d64a5c1da9290811b023c01a84eb02620c8c4ee808d035241fa002c4ed02f20012059c40709162c4a053c0a7094902c6230845d1bf5029e26e80a6811315a427483fb078101de2b784a70802107c1e684e92616213c43b83e30cd6151201fc3cb00ed001e0038d91000e0224003803f01e6361a044c0031b0500fe01f80070112361c05893c91b1502c66c18d890796122c27485690886117413a409d8816027204bcd83080e3622044c007054a360a003c0b1000e0afc0588d98800f001c9e480b11a1a022404b40b180060a5c34e800301f6001c00193c914c9001e0038da3000e07d2036c0951ab1001e34e8d99000603a400180fb000634b40b28039007e112400183cb08d613a4319825924fa09e442a87ed235e1f64003904300da0cf40b88179100205541f6812281531b8c43791e8813318cc9544097854a3662031c81b01290176274844d0ace0e9202dc0eb1b7100fe01f8d8c8097122c2bd92f7029e4ab201fcdbd0152000c6cf402d8166364a014c05b23bd007668e807d1a71006612d810a802f005c6de8017003a345a00bc03f005a005c014801900960574916404b84de15e400880631b861dc4234868f1e0a297476a40198052006409f4029802e) (ReplayFast.packedGroup 6 0x4bca00fcefb10d2472200ec00500ee005c002802300760f2c159801d26c60a2406a916903224f0200ec2b32142077400e8d091a1e052402393a7017e3bec434906b1a2500761e58033010e060c02387e522c5005e002802300761b34014801718b635841a080f9006e375412e80971bae4d8c8368dad068a0fec134883508262d9a00bc029000a005c011803b087e0f2c3668037003e0074012807d0b06024200fc05d26c6060c162801f188203c200fd06d02e244bc01e9363087e0f2c2758091068236cc00f810f08b620144038851084e0f9c31785c71f81017621f83cb00da01742c1806509d602441a08de90502117c31a8db3084e3bf4403910280fb34946aa8d7d08c215ca036cd7d016e35fa014c005004600ec03682b300ee005c1e58029017e4d8c22e80d4805342840ee802880db00141598005004600ec03e80fd0076008c002807d00da00440439363019e116c687406d802234246be8183025a01b40c6407d802e42840ee802900ef35dc0438d148053117c21f83cb0052021c6838d0f09d60d0431a8efd084e05c48b340299a1235fc0048d54803b35540408d22802f03646bb812f1ac10016011803b005200740028013274a005c03b80d316b501de00b93a51fb2346c18a8017274a3f6468d825d1a0601f40ab83bb0b360224682869500ee08fc68983bb08ba4bdc4248841230a075c3ec87eb04e605c47fd927a811313d492786e72751005e22991bf09ea055c8e2801680fb345c0378ddc800b00a4011800502c646b202ecd670d0a35a2002c01d0052008c01d86cd00ba341c68b834108ba13b403e8d0302f2001468e80111a360974319885d1016207c9a08112800b13b422e863504fa21743f7880b000901f603e8409052a34649b180e519320bac68e407d9a0e345c276845d068210fc1e5807d1a360974319927d020e21744278273103e4b5c97a8d13282e343a03ec0111932498c68e405d80de0174044810500ba0224204802f002201f400ad2510ebe0052044c40900de00cc21f80891ace032c00f4089805e004464c807d9bca01f46b2405d805e01747ec826b04b6085c2d7914f00290176017806f006610fc02e8d671bba117427681110682096c079405d805e3264044805d0d163592044c26b0022096c6f282170b5e453c34f8dec80bb00bc02e845f020237241bb8d4a80fb117c0808dda80bb3264135816101ba104c192402f82722a7200ec02909de165c00e818101b649042af401d8052008c479803b0046007403780290d9a02942cb86851a3a0c5c18a401d8052008c4798029004600ec21f801d1ace346c019811104e64e6c05e401d803a00bc008805d04d600442cb84ef087e022c03e825b1a3a1a3468f875f266a038a03ec011011201f4681408b87f20f7422c408989de114c10b823b213e061c2d785e7273e10645be407d9a0e341468e8d1304fa47bc420904680bb114c02893311f8614c49cd8193073a0ae48769176803b13bc03e8161238a004400e868d07d100be9e58d07026a3412014c05d0112008c01d86cd00520b5c21f83cb005e37446b08dd508ba13b49a18129235900be21f83cb278a022c3a8809f012a00bc69e8d63092211742b48098805f10240178685014603dc077825d01350256045809f081200bc8de8253012900be017845d0185025634280a3080e03dc04d845d0129026e69984610135028e07a80b4813f49b404f80ab015e11746a5409f9a7a02a46b140298046017416b80890d9a00ec011805d005237546b0809f1bae0d0412e8269235a1a546e9823f01460b3c0e78b68813f0224366803b0046017401480978d0a3752014c0290116025c203825d08de025204bc75124da025c23080af1a7a0974319803509221a542728269080a16bc0684097856e348a045cf951ace04f421f824d1b9900a6998939b0052022c20882850936025c059906f091616645e0876917f209a41ae8b7680bb0224011803b0172027c06380e701a6345c0588b5b1a36344c27485690ea210fc1e5848b00ba4aa432292cc81cf00ec01180c72666039c68d8d17052a02a40668d0481cf008c0be906d00760f2c019806f1bba1f946f440c7887e287403880c71a3634143a8804b1a25031e03780bd9f2a3f6204fc03b0046022405c809f017a031c069c06f0209031e05880ce817b00ec01180890172027c05e8d1708ba033a05ec03b0046022436680b9013e01bc05e8de926c6034c06340bd8076008c0378ddd08ba10fc05e40b99a2a01bc6ea409f813e10fc9479331011636d406780b5025a02f204fc09f1f2a01bc5ad409f9fb2346c6838d031a26118405c4089a0ae022204bcd5f0156351a044c03b0d9a008c044809716b602242038dc7013e022200bc01707d1032e0db92d6813f101c00880e71839025e01d86cd004602245ad86cd0076008c044930301174cc426640898112025c0088d1d0d1a347c1dd868b254601da044c0cb01164ccc0668085013e345468b8d051a1e053c044409f82fa4fcc9998011013e375c6d6825b193209ac6e984130bc6406a04fc0cd013e00440758ddf02660502075c0e700cf122c12d80668197022c0088a1d00e2007475d868b00ed025e00880968117032c04580110b0e03ac6eb8dd11ac23fc4080c4ed0682096c31a81ae81d700440758097812e0072075c08b278a)) (q (ReplayFast.packedGroup 6 0xd4001801e8073021c0604005800a015a01ad057027d00c651f80b0803f4fa4054401580a208c2000c24700ee415c01e81fb012e113c0a88015006e027c130803100b201ac3f380b10fb200042128083067a2b7200ac037002a0174918804a802b00dc0008083003e4b5a000c27b089e37f4000811080270044054400d819202ba003c077002a025c00880b9006a003402584490186001c029804f0076122c13187510026287404184eb027a1464434827923dd004e061804f00761d44025848b0892126c04f814f0026020c275851910d221fc0639148802705548bf876926b500360298037006a00e48d682d71e4204a4041803b04ba01a4057400780a600d40068013009602c401d8567009249b40034013806a014c16b8006801b02c4029803500961124009808308aa418404f834109da0974235808f026a43e49a18809001a40aa029c06514ca00f40378035806a00b201fc05309ea06e201ac03f002201fc01b803511e601941594035806e01e4025803b0796111c245803d006a02e4058846b029218cc94f4035891615fc01a80b902921d44301887110d209a43ec887f015a0974041809309f6056495f8ab0806b122c07f849b0172016c01a40878122021a040c091010500fe04b8015802a00fa030c44707964994848401580fe005401b405f863a06e200ac01500f200fa02bc48d014900d6134825d14b50056025846d007a015c2458447007e15fc00a805f08ae2a2404180350c2e18bc8be845880bf005401f857f088e122c23680b90c6200d460d8082802b00fc245850304d2005424d809f01fe016c52d90570286122c52c857f14de02e43a8806114e60d8459a8a6080af00f4479803a80ab211c8168602807f00540164035826205cc25d90be805702dc0488080802b00d400a802b009600fc0584049813e040c0414035806a415c01e4015802a01940d1805f00aa299200ac03b00920a6c36680350346019402f826b0056058400a8619018a2c4420c80570099012601d80a705361b3402581a300ca017c01a802b002a1064032808b047609ac225809f208e210443f921b0106055c30c804900af01f43878b8100ae2b9a053c02b016100d605a804b017201940d1805500be00ac0588567088e122c1e5803480f701bc01e40358c621d44534402b80f6415c0158687017100ae05c804b006e01ec015926d013d00ae03281a300f6015402f803500560b5c041407b807a01ec032803d0d9a012c05a80a714ca16fc2f3823b047e09ac8dd83f905e6462c57286292572339c1f9920b065a175c8d940a7814e00f205ac065007a01bc53240ab811202ac05a40bb889e02ea003c011000d006609c8018818b4104062402185f20082053c04b1622029c50e80330896020c13e8110814f0ddc04f402b8c62122c22383cb08da13ac0158137011e032c41787f510d2029a065c44d0c1903168568a37018901be05c806f0095016e02d809e800b0014153405b800a016a063c00522f5030e0028c54818300147f240bf800a316205ec0051ca502e60028dc0816f00147d440b5800a3ba2059c0051ead02c60028dbc815300147c740a5800a3b6a051c005198102860028eea813f00146a2409b800a3e4204cc0051fb5025e0028dc2812b0014785408d800a3b22044c0051e31021e0028f1a810b001478b4083800a3572040c0051e2101f60028dc480ef00146dc406d800a34b202fc00500be0a6c485803d279203ea02fc03b000a00f422a93c9113a3caa02ec0051b5101360028dbe809700146cc403d800a344201dc0051b7500de0028d86805b00146b94029800a3e22013c0051f2500960188110804712440464005800a008c34e803a804700140118da2800b009401180050536000c34e8d36804b020c0024023a0ae001414d8011005a1a44002401f861a496c06b4017a6aa1162002c02300761b340028017003e009427a8027004a060c04382b31a1e0a5461b81dd2142004414480731a3645a420d863304ba08f401480850d2a065c68c4029a49e063c92087430cf5009621f83cb11e6060c04382b31a0e343c14a812f08b607748508011051244bc68d803d22d205c41a08633100620cc42780bf07ce171c96186991135007e0118005002e00ec00f84f5004a009e22a815d1411009627a8053056601949b192d7004a021c0768453042606e475d80e8804b0acc21f8d0904b600cc0128f251a7e016403b87e2804b084c2298d751afa101c096401f8d9a00ec0118005002e23cc15993632142117c96b827327a610fc1e5801f010e341c060812f068218d441980bf009a037a00fcd0905a2355200ec4f502b607a200bc00500461b3400e801718b603e400f80f11bad007e82b8096802f007400b8005004600ec366801f004e306c0088025087e01f40408d210ea2012c6974027803e004421f83cb26c641b402e8183058a0fec0138751062209a48d6805f02b21a546a640278322306c176401f804e0f8400f875118361a1421f83cb0266377c3198028803f0f8460d83e5006e415c6f48d4f003e377201bcd7f1af200dc69f402780da009c82b8685004901f621f8d3f0ea2012c6ba4077908a4bdc6ba406d89f6064456e8193248245a477e8563050a46641a3405d80224d8c83681831b66064431993c1253a36ba01bc4e91df621a4050402988ba) (q (ReplayFast.packedGroup 5 0x4af4320832b005643c429580410b8900662cc818925760004009c011251e000c0098019005202cc00e84fb012a4a840238075015d00768b58011251e000c013801f016500669478051043e008a005c78b032a002a00bc0090059002e1ce91688013012c0068007001200dc479803d003202e400b800a8033002401b81a30096001c006801108a600d444e8047007a096c0a28033089601643f387e10fb221fc00c8083003a00340038453007e00440108ebb16fe164a004c0070346012c14d800320ae0022015c051040d009600380238006012a00bc12d07f2005c266401f8d361a3c009809a800f001c03640198222492400c4001800e0002006c007004a02e4036804b000602fc061803b0056027c2488039006227744248841108e1f6443f902d001a00b40a18023239249d404180b100fa494c00f8034801b001c0368859010604dc0064031800e01b40258025000602e42d785b10062013201cc0070096124405c806d000600f403d814d04be00b489f800b0b5e16c4481804c8057001c01280b900da012c001803b007200ac01e807b025a00b41fc8dab001500ae003802500da012c001803b005616bc018c903000100ae00380b900da012c12e87510c66111c015864d005a224c44b814910fe40cc816800d1df200c404140398172012c026802b005a01dc245809d0afe0152015c00700da012c001926d00f5009600380110001007e039828925864d8c930916922b616a4166925504861782004c29b027d00160b08453031213bc29890fd225a471484282ff08a60144277805f1f6d0006036803b000201dc004801f004a00ac42c80e100b603fc24d800508220bcc531402b80ee00040048025003e415c24d800508220bcc015825d04d22dda015c0ab0151009600f9057004a216451f815901c21044179859f0afe50ea012d26d01c215fc01581dd0071007e00f81a30afe013c02d80ff0092494c2cf8024809f306c024c01f1dfa05c482b857f010202a40448f950219007e00f802d1dfa05c402388592542027c041804b0162159c435401f805a4b5c1398efd02e2415c42c91bd04a602e4041813d00c50026000800900ed002e05c800b012d002600f80090069009624d800514dd002601e8009003e011c9d3802d028e025c05884e9004900d604b81dd00b900260048096804b11a431a80610095007e00f802500e200f412d809f00d602c2012c01f007a113c01a8025273500d601a84a304b60124050806b0131012612d80bb011a01ac0424035889e4b5c012c273013e0094041401f819a23bc00480bd013630740334009809600f400480828003000401a80030166) (ReplayFast.packedGroup 3 0x300020092001c001000600f4004806f0059000600b8011012e18d400080b108d2000c01e825b000202c4006800700964e941e5844b010600bc06384ed2231000e001803711e60032001c00720ae0a6c0114001800e4cc40098001000a3f0c0018013032646640054005802614c40004003800a003c36680a30536000a007c00f00324cc493b81890b32158499c40058032003c00a847d002612640029076802b003c00c933124ee06242cc85610d7e4ce2007c019031216642b080132542006c0078047008a010c00088af09de217c35e86c70d961b3c98d9121002a012c00186972536)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32644 : (runProg 6 (evenMask 217) (s32644,get4 s32644 0) p32644).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1055 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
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
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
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
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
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
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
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
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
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
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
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
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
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
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h4 h8 h21 h30 h56 h68 h82 h85 h98 h103 h104 h108 h120
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u18 := (R u82 Z883 82)
  have u27 := Z1360
  have u91 := Z1361
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s32644 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3441,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u82 Z929 82),Z4580,(R u82 Z929 82),(R u82 Z929 82)⟩,⟨Z1823,Z5767,Z1823,Z1823⟩,⟨(R u56 Z2660 56),Z6902,(R u56 Z2660 56),(R u56 Z2660 56)⟩⟩,⟨⟨(R u8 Z362 8),Z3764,(R u8 Z362 8),(R u8 Z362 8)⟩,⟨Z1180,Z5061,Z1180,Z1180⟩,⟨(R u121 Z2102 121),Z6080,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u56 Z2860 56),Z7062,(R u56 Z2860 56),(R u56 Z2860 56)⟩⟩,⟨⟨(R Z614 u108 108),Z4150,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u91 Z1384 91),Z5175,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2325,Z6708,Z2325,Z2325⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7303,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z754,Z4364,Z754,Z754⟩,⟨(R u27 Z1560 27),Z5470,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2449,(R (R Z6792 u4 4) u68 68),Z2449,Z2449⟩,⟨Z3247,(R (R Z7733 u98 98) u104 104),Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3536,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u91 Z977 91),Z4644,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1882 37),Z5805,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2689,Z6934,Z2689,Z2689⟩⟩,⟨⟨Z472,Z3829,Z472,Z472⟩,⟨(R u8 Z1204 8),Z5086,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R Z2168 u98 98),(R Z6268 u108 108),(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R u56 Z2877 56),(R Z7133 u98 98),(R u56 Z2877 56),(R u56 Z2877 56)⟩⟩,⟨⟨Z666,Z4192,Z666,Z666⟩,⟨(R u27 Z1402 27),Z5215,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2367,(R (R Z6731 u4 4) u68 68),Z2367,Z2367⟩,⟨(R Z3099 u108 108),Z7383,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z776,Z4428,Z776,Z776⟩,⟨Z1603,Z5574,Z1603,Z1603⟩,⟨(R Z2485 u104 104),(R (R (R Z6844 u4 4) u68 68) u98 98),(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨Z3271,(R Z7765 u98 98),Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3632,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u82 Z1030 82),Z4688,(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨(R u37 Z1907 37),(R (R Z5968 u4 4) u68 68),(R u37 Z1907 37),(R u37 Z1907 37)⟩,⟨(R Z2748 u85 85),(R Z6997 u98 98),(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨Z506,Z3881,Z506,Z506⟩,⟨Z1229,Z5115,Z1229,Z1229⟩,⟨Z2225,(R (R Z6538 u98 98) u104 104),Z2225,Z2225⟩,⟨(R u121 Z2935 121),Z7168,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u30 Z683 30),Z4250,(R u30 Z683 30),(R u30 Z683 30)⟩,⟨(R u30 (R u21 Z1455 21) 30),Z5366,(R u30 (R u21 Z1455 21) 30),(R u30 (R u21 Z1455 21) 30)⟩,⟨Z2395,(R (R Z6752 u4 4) u68 68),Z2395,Z2395⟩,⟨(R u121 Z3144 121),(R Z7464 u104 104),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z806,Z4486,Z806,Z806⟩,⟨(R Z1655 u94 94),Z5663,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u82 Z2582 82),(R (R (R Z6860 u4 4) u68 68) u104 104),(R u82 Z2582 82),(R u82 Z2582 82)⟩,⟨Z3296,Z7794,Z3296,Z3296⟩⟩⟩,⟨⟨⟨(R Z297 u72 72),Z3716,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u30 Z1109 30),Z5003,(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨(R u37 Z1962 37),(R (R Z6016 u4 4) u68 68),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R Z2803 u120 120),Z7027,(R Z2803 u120 120),(R Z2803 u120 120)⟩⟩,⟨⟨(R u91 Z557 91),Z4096,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1331 u18 18),Z5150,(R Z1331 u18 18),(R Z1331 u18 18)⟩,⟨Z2243,(R Z6622 u104 104),Z2243,Z2243⟩,⟨(R u57 Z2953 57),(R (R Z7265 u104 104) u108 108),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z710,Z4308,Z710,Z710⟩,⟨(R u30 Z1511 30),Z5436,(R u30 Z1511 30),(R u30 Z1511 30)⟩,⟨(R Z2433 u103 103),(R (R Z6773 u4 4) u68 68),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3201,(R Z7649 u98 98),Z3201,Z3201⟩⟩,⟨⟨(R u82 (R u65 Z866 65) 82),Z4536,(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨Z1773,Z5711,Z1773,Z1773⟩,⟨Z2644,(R (R Z6877 u4 4) u68 68),Z2644,Z2644⟩,⟨Z3372,(R Z7813 u104 104),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3447,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u82 Z933 82),Z4594,(R u82 Z933 82),(R u82 Z933 82)⟩,⟨Z1830,Z5772,Z1830,Z1830⟩,⟨(R u56 Z2664 56),(R Z6910 u108 108),(R u56 Z2664 56),(R u56 Z2664 56)⟩⟩,⟨⟨(R u8 Z369 8),Z3784,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1184,Z5067,Z1184,Z1184⟩,⟨Z2117,Z6096,Z2117,Z2117⟩,⟨(R u56 Z2864 56),Z7078,(R u56 Z2864 56),(R u56 Z2864 56)⟩⟩,⟨⟨Z621,Z4160,Z621,Z621⟩,⟨(R u91 Z1389 91),Z5180,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2340,(R (R Z6716 u4 4) u68 68),Z2340,Z2340⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7341,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z759,Z4380,Z759,Z759⟩,⟨(R u27 Z1571 27),Z5487,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2453,(R (R (R Z6822 u4 4) u68 68) u108 108),Z2453,Z2453⟩,⟨Z3258,(R (R Z7742 u98 98) u104 104),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3568,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z985,Z4656,Z985,Z985⟩,⟨(R u101 Z1890 101),Z5845,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R Z2696 u120 120),Z6942,(R Z2696 u120 120),(R Z2696 u120 120)⟩⟩,⟨⟨Z482,Z3858,Z482,Z482⟩,⟨(R u8 Z1209 8),Z5092,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z2191,Z6286,Z2191,Z2191⟩,⟨(R u56 Z2881 56),(R (R Z7145 u104 104) u108 108),(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨Z671,Z4208,Z671,Z671⟩,⟨(R u91 Z1422 91),Z5310,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2374,(R (R (R Z6738 u4 4) u68 68) u98 98),Z2374,Z2374⟩,⟨(R Z3103 u108 108),Z7394,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z784,Z4444,Z784,Z784⟩,⟨(R u30 Z1622 30),Z5596,(R u30 Z1622 30),(R u30 Z1622 30)⟩,⟨(R u121 Z2525 121),(R (R (R Z6848 u4 4) u68 68) u104 104),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨(R u56 Z3275 56),(R Z7773 u104 104),(R u56 Z3275 56),(R u56 Z3275 56)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3639,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u21 Z1055 21),Z4704,(R u21 Z1055 21),(R u21 Z1055 21)⟩,⟨(R u37 Z1911 37),(R (R Z5984 u4 4) u68 68),(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨(R u56 Z2766 56),(R (R Z7009 u104 104) u108 108),(R u56 Z2766 56),(R u56 Z2766 56)⟩⟩,⟨⟨Z510,Z3886,Z510,Z510⟩,⟨(R (R Z1250 u72 72) u120 120),Z5127,(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨Z2229,(R Z6556 u98 98),Z2229,Z2229⟩,⟨(R u121 Z2941 121),(R Z7180 u104 104),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u30 Z687 30),Z4264,(R u30 Z687 30),(R u30 Z687 30)⟩,⟨(R Z1496 u94 94),Z5377,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2406,(R (R Z6758 u4 4) u68 68),Z2406,Z2406⟩,⟨Z3158,(R Z7469 u108 108),Z3158,Z3158⟩⟩,⟨⟨Z813,Z4496,Z813,Z813⟩,⟨Z1659,Z5670,Z1659,Z1659⟩,⟨Z2600,(R (R (R Z6864 u4 4) u68 68) u108 108),Z2600,Z2600⟩,⟨Z3303,(R (R Z7799 u104 104) u108 108),Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u8 Z309 8),Z3742,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R u82 Z1133 82),Z5018,(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨(R u37 Z1972 37),(R (R Z6024 u4 4) u68 68),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u56 Z2808 56),Z7033,(R u56 Z2808 56),(R u56 Z2808 56)⟩⟩,⟨⟨Z572,Z4116,Z572,Z572⟩,⟨(R u27 Z1364 27),Z5155,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u37 Z2278 37),(R Z6630 u108 108),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2973 121),(R Z7269 u104 104),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z720 u94 94),Z4322,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u30 Z1515 30),Z5447,(R u30 Z1515 30),(R u30 Z1515 30)⟩,⟨Z2437,(R (R Z6777 u4 4) u68 68),Z2437,Z2437⟩,⟨(R Z3208 u94 94),Z7655,(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨(R u82 Z914 82),Z4548,(R u82 Z914 82),(R u82 Z914 82)⟩,⟨Z1799,Z5735,Z1799,Z1799⟩,⟨(R u56 Z2648 56),(R (R Z6881 u4 4) u68 68),(R u56 Z2648 56),(R u56 Z2648 56)⟩,⟨Z3380,(R Z7818 u108 108),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3510,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u27 Z941 27),Z4604,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R (R (R (R Z1866 u68 68) u98 98) u104 104) u108 108),Z5778,(R (R (R (R Z1866 u68 68) u98 98) u104 104) u108 108),(R (R (R (R Z1866 u68 68) u98 98) u104 104) u108 108)⟩,⟨Z2675,Z6916,Z2675,Z2675⟩⟩,⟨⟨(R u65 Z434 65),Z3792,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1196 u85 85),Z5074,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2135,(R Z6138 u104 104),Z2135,Z2135⟩,⟨(R u56 Z2869 56),(R Z7111 u108 108),(R u56 Z2869 56),(R u56 Z2869 56)⟩⟩,⟨⟨(R Z643 u5 5),Z4168,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1394,Z5185,Z1394,Z1394⟩,⟨Z2348,(R (R (R Z6723 u4 4) u68 68) u104 104),Z2348,Z2348⟩,⟨Z3073,(R Z7362 u104 104),Z3073,Z3073⟩⟩,⟨⟨Z765,Z4396,Z765,Z765⟩,⟨(R u91 Z1585 91),Z5496,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2460,(R (R Z6826 u4 4) u68 68),Z2460,Z2460⟩,⟨Z3263,(R (R Z7746 u98 98) u104 104),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3598,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1012 u4 4) u18 18),Z4668,(R (R Z1012 u4 4) u18 18),(R (R Z1012 u4 4) u18 18)⟩,⟨(R u101 Z1898 101),Z5860,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u37 Z2703 37),(R Z6974 u104 104),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z491,Z3862,Z491,Z491⟩,⟨(R u8 Z1213 8),Z5100,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z2211,(R Z6320 u104 104),Z2211,Z2211⟩,⟨(R u57 Z2915 57),(R Z7150 u104 104),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z675,Z4224,Z675,Z675⟩,⟨(R u91 Z1426 91),Z5324,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2378,(R (R Z6742 u4 4) u68 68),Z2378,Z2378⟩,⟨(R u57 Z3116 57),(R (R Z7445 u98 98) u104 104),(R u57 Z3116 57),(R u57 Z3116 57)⟩⟩,⟨⟨(R u8 Z788 8),Z4460,(R u8 Z788 8),(R u8 Z788 8)⟩,⟨Z1641,Z5610,Z1641,Z1641⟩,⟨Z2553,(R (R Z6852 u4 4) u68 68),Z2553,Z2553⟩,⟨(R u56 Z3279 56),(R Z7781 u108 108),(R u56 Z3279 56),(R u56 Z3279 56)⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3645,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z4726,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u37 Z1915 37),(R (R Z5996 u4 4) u68 68),(R u37 Z1915 37),(R u37 Z1915 37)⟩,⟨Z2788,(R Z7013 u104 104),Z2788,Z2788⟩⟩,⟨⟨(R u27 Z522 27),Z4068,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5132,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2233,Z6588,Z2233,Z2233⟩,⟨(R u121 Z2945 121),Z7200,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u30 Z691 30),Z4276,(R u30 Z691 30),(R u30 Z691 30)⟩,⟨(R u30 Z1503 30),Z5401,(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨Z2415,(R (R Z6762 u4 4) u68 68),Z2415,Z2415⟩,⟨(R u30 Z3178 30),Z7482,(R u30 Z3178 30),(R u30 Z3178 30)⟩⟩,⟨⟨Z822,Z4512,Z822,Z822⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5691,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2623,(R (R Z6869 u4 4) u68 68),Z2623,Z2623⟩,⟨(R Z3312 u120 120),(R Z7803 u104 104),(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩⟩,⟨⟨⟨(R (R Z348 u72 72) u103 103),Z3747,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R (R Z1145 u85 85) u94 94),Z5026,(R (R Z1145 u85 85) u94 94),(R (R Z1145 u85 85) u94 94)⟩,⟨(R u56 (R u8 Z2021 8) 56),Z6038,(R u56 (R u8 Z2021 8) 56),(R u56 (R u8 Z2021 8) 56)⟩,⟨Z2824,Z7041,Z2824,Z2824⟩⟩,⟨⟨Z588,Z4128,Z588,Z588⟩,⟨(R u27 Z1374 27),Z5162,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u101 Z2307 101),Z6656,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2977 121),Z7279,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z724,Z4332,Z724,Z724⟩,⟨(R u30 Z1519 30),Z5461,(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨Z2441,(R (R Z6784 u4 4) u68 68),Z2441,Z2441⟩,⟨Z3219,(R Z7662 u104 104),Z3219,Z3219⟩⟩,⟨⟨(R u82 Z921 82),Z4560,(R u82 Z921 82),(R u82 Z921 82)⟩,⟨(R Z1812 u103 103),Z5751,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u56 Z2652 56),Z6889,(R u56 Z2652 56),(R u56 Z2652 56)⟩,⟨Z3415,Z7835,Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3519,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u91 Z967 91),Z4620,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R (R (R Z1870 u68 68) u98 98) u104 104) u108 108),Z5789,(R (R (R (R Z1870 u68 68) u98 98) u104 104) u108 108),(R (R (R (R Z1870 u68 68) u98 98) u104 104) u108 108)⟩,⟨Z2682,Z6926,Z2682,Z2682⟩⟩,⟨⟨(R u65 Z450 65),Z3816,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1200 u85 85),Z5081,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R (R Z2164 u98 98) u108 108),Z6210,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u56 Z2873 56),Z7115,(R u56 Z2873 56),(R u56 Z2873 56)⟩⟩,⟨⟨Z648,Z4182,Z648,Z648⟩,⟨(R u27 Z1398 27),Z5192,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2354,(R (R Z6727 u4 4) u68 68),Z2354,Z2354⟩,⟨Z3077,(R Z7374 u104 104),Z3077,Z3077⟩⟩,⟨⟨Z772,Z4412,Z772,Z772⟩,⟨(R u91 Z1592 91),Z5508,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2471,(R (R (R (R Z6840 u4 4) u68 68) u98 98) u104 104),Z2471,Z2471⟩,⟨Z3267,(R Z7755 u98 98),Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3614,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u82 Z1019 82),Z4676,(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨(R u101 Z1903 101),(R (R Z5958 u4 4) u68 68),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u101 Z2732 101),Z6979,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z498,Z3868,Z498,Z498⟩,⟨(R u56 Z1219 56),Z5109,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R Z2220 u108 108),(R Z6456 u98 98),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2931 121),(R Z7154 u108 108),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u30 Z679 30),Z4232,(R u30 Z679 30),(R u30 Z679 30)⟩,⟨(R u91 Z1430 91),Z5356,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2382,(R (R Z6746 u4 4) u68 68),Z2382,Z2382⟩,⟨(R u121 Z3137 121),(R Z7454 u108 108),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u8 Z795 8),Z4474,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨Z1651,Z5637,Z1651,Z1651⟩,⟨(R u82 Z2571 82),(R (R (R (R Z6856 u4 4) u68 68) u104 104) u108 108),(R u82 Z2571 82),(R u82 Z2571 82)⟩,⟨(R u56 Z3284 56),Z7789,(R u56 Z3284 56),(R u56 Z3284 56)⟩⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3666,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨(R u21 Z1099 21),Z4912,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R (R Z1957 u98 98) u104 104),(R (R (R Z6000 u4 4) u68 68) u104 104),(R (R Z1957 u98 98) u104 104),(R (R Z1957 u98 98) u104 104)⟩,⟨Z2799,Z7022,Z2799,Z2799⟩⟩,⟨⟨(R u91 Z546 91),Z4082,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5137,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2239,(R Z6610 u104 104),Z2239,Z2239⟩,⟨(R u57 Z2949 57),Z7232,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z702,Z4290,Z702,Z702⟩,⟨(R u30 Z1507 30),Z5424,(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨Z2427,(R (R (R Z6769 u4 4) u68 68) u98 98),Z2427,Z2427⟩,⟨Z3192,(R (R Z7645 u98 98) u108 108),Z3192,Z3192⟩⟩,⟨⟨(R Z828 u72 72),Z4524,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1734,Z5705,Z1734,Z1734⟩,⟨Z2632,(R (R Z6873 u4 4) u68 68),Z2632,Z2632⟩,⟨Z3326,(R Z7808 u104 104),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u8 Z355 8),Z3754,(R u8 Z355 8),(R u8 Z355 8)⟩,⟨(R u21 Z1151 21),Z5039,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u56 (R u8 Z2031 8) 56),Z6056,(R u56 (R u8 Z2031 8) 56),(R u56 (R u8 Z2031 8) 56)⟩,⟨(R (R Z2855 u103 103) u120 120),Z7050,(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩⟩,⟨⟨Z592,Z4140,Z592,Z592⟩,⟨(R u91 Z1380 91),Z5169,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u101 Z2316 101),Z6692,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2981 121),(R Z7299 u104 104),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z739,Z4348,Z739,Z739⟩,⟨Z1553,Z5465,Z1553,Z1553⟩,⟨Z2445,(R (R Z6788 u4 4) u68 68),Z2445,Z2445⟩,⟨Z3239,(R Z7667 u108 108),Z3239,Z3239⟩⟩,⟨⟨(R u82 Z925 82),Z4568,(R u82 Z925 82),(R u82 Z925 82)⟩,⟨Z1818,Z5759,Z1818,Z1818⟩,⟨Z2656,Z6895,Z2656,Z2656⟩,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3443,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u82 Z930 82),Z4584,(R u82 Z930 82),(R u82 Z930 82)⟩,⟨Z1824,Z5768,Z1824,Z1824⟩,⟨Z2661,Z6905,Z2661,Z2661⟩⟩,⟨⟨(R u8 Z363 8),Z3775,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1181,Z5064,Z1181,Z1181⟩,⟨(R u121 Z2106 121),Z6084,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u56 Z2861 56),Z7070,(R u56 Z2861 56),(R u56 Z2861 56)⟩⟩,⟨⟨(R (R Z615 u68 68) u108 108),Z4152,(R (R Z615 u68 68) u108 108),(R (R Z615 u68 68) u108 108)⟩,⟨(R u91 Z1385 91),Z5176,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2329,(R (R Z6713 u4 4) u68 68),Z2329,Z2329⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7333 u98 98),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z755,Z4368,Z755,Z755⟩,⟨(R u27 Z1564 27),Z5472,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2450,(R (R (R Z6819 u4 4) u68 68) u98 98),Z2450,Z2450⟩,⟨Z3251,(R Z7737 u98 98),Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3539,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u91 Z979 91),Z4648,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 Z1883 37),Z5814,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2693,(R Z6938 u104 104),Z2693,Z2693⟩⟩,⟨⟨Z475,Z3830,Z475,Z475⟩,⟨Z1206,Z5089,Z1206,Z1206⟩,⟨(R (R Z2169 u98 98) u108 108),Z6272,(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨(R u56 Z2878 56),(R Z7137 u104 104),(R u56 Z2878 56),(R u56 Z2878 56)⟩⟩,⟨⟨Z668,Z4200,Z668,Z668⟩,⟨(R u27 Z1403 27),Z5221,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2368,(R (R Z6732 u4 4) u68 68),Z2368,Z2368⟩,⟨Z3100,Z7384,Z3100,Z3100⟩⟩,⟨⟨Z777,Z4432,Z777,Z777⟩,⟨Z1606,Z5587,Z1606,Z1606⟩,⟨(R (R Z2486 u104 104) u108 108),(R (R (R Z6845 u4 4) u68 68) u98 98),(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,⟨(R u56 Z3272 56),(R Z7766 u98 98),(R u56 Z3272 56),(R u56 Z3272 56)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3633,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1033,Z4690,Z1033,Z1033⟩,⟨(R u37 Z1908 37),(R (R Z5970 u4 4) u68 68),(R u37 Z1908 37),(R u37 Z1908 37)⟩,⟨Z2753,(R Z7001 u104 104),Z2753,Z2753⟩⟩,⟨⟨Z507,Z3882,Z507,Z507⟩,⟨Z1232,Z5116,Z1232,Z1232⟩,⟨Z2226,(R (R Z6540 u98 98) u104 104),Z2226,Z2226⟩,⟨(R u121 Z2938 121),Z7169,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z684,Z4252,Z684,Z684⟩,⟨Z1489,Z5373,Z1489,Z1489⟩,⟨Z2401,(R (R (R Z6754 u4 4) u68 68) u98 98),Z2401,Z2401⟩,⟨(R u121 Z3149 121),(R Z7465 u104 104),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z807,Z4488,Z807,Z807⟩,⟨(R Z1656 u94 94),Z5664,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R u82 Z2585 82),(R (R (R Z6861 u4 4) u68 68) u104 104),(R u82 Z2585 82),(R u82 Z2585 82)⟩,⟨Z3297,Z7795,Z3297,Z3297⟩⟩⟩,⟨⟨⟨Z298,Z3718,Z298,Z298⟩,⟨(R u30 Z1110 30),Z5012,(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨(R u37 Z1969 37),(R (R Z6018 u4 4) u68 68),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R Z2805 u120 120),Z7030,(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨(R u91 Z558 91),Z4098,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u82 Z1347 82),Z5151,(R u82 Z1347 82),(R u82 Z1347 82)⟩,⟨Z2244,(R Z6624 u104 104),Z2244,Z2244⟩,⟨(R u57 Z2954 57),(R Z7266 u104 104),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z712,Z4312,Z712,Z712⟩,⟨(R u30 Z1512 30),Z5441,(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨(R Z2434 u103 103),(R (R Z6774 u4 4) u68 68),(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨Z3205,(R Z7650 u98 98),Z3205,Z3205⟩⟩,⟨⟨(R u82 Z910 82),Z4542,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1786,Z5714,Z1786,Z1786⟩,⟨Z2645,(R (R Z6878 u4 4) u68 68),Z2645,Z2645⟩,⟨Z3375,(R Z7814 u104 104),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3449,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u82 Z934 82),Z4596,(R u82 Z934 82),(R u82 Z934 82)⟩,⟨Z1832,Z5773,Z1832,Z1832⟩,⟨(R u56 Z2665 56),Z6911,(R u56 Z2665 56),(R u56 Z2665 56)⟩⟩,⟨⟨(R u8 Z373 8),Z3786,(R u8 Z373 8),(R u8 Z373 8)⟩,⟨Z1193,Z5070,Z1193,Z1193⟩,⟨Z2128,Z6100,Z2128,Z2128⟩,⟨(R u56 Z2865 56),(R Z7108 u98 98),(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨(R Z639 u5 5),Z4162,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u91 Z1390 91),Z5181,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2341,(R (R Z6719 u4 4) u68 68),Z2341,Z2341⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7354 u98 98) u104 104),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z760,Z4384,Z760,Z760⟩,⟨(R u27 Z1572 27),Z5492,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2455,(R (R Z6823 u4 4) u68 68),Z2455,Z2455⟩,⟨Z3259,(R (R Z7743 u98 98) u104 104),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3572,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z989,Z4662,Z989,Z989⟩,⟨(R u101 Z1891 101),Z5850,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R Z2698 u120 120),Z6944,(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨Z484,Z3859,Z484,Z484⟩,⟨(R u56 Z1210 56),Z5093,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z2193,Z6288,Z2193,Z2193⟩,⟨(R u56 Z2882 56),(R Z7147 u104 104),(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨Z672,Z4212,Z672,Z672⟩,⟨(R u91 Z1423 91),Z5315,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2375,(R (R Z6739 u4 4) u68 68),Z2375,Z2375⟩,⟨Z3105,(R Z7426 u104 104),Z3105,Z3105⟩⟩,⟨⟨(R u8 Z785 8),Z4446,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨Z1626,Z5601,Z1626,Z1626⟩,⟨(R u121 Z2529 121),(R (R (R Z6849 u4 4) u68 68) u108 108),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3276,(R Z7774 u104 104),Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3641,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z4708,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u37 Z1912 37),(R (R (R Z5990 u4 4) u68 68) u98 98),(R u37 Z1912 37),(R u37 Z1912 37)⟩,⟨(R u56 Z2768 56),(R Z7010 u104 104),(R u56 Z2768 56),(R u56 Z2768 56)⟩⟩,⟨⟨Z511,Z4052,Z511,Z511⟩,⟨(R (R Z1251 u72 72) u120 120),Z5128,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z2230,(R Z6560 u98 98),Z2230,Z2230⟩,⟨(R u121 Z2942 121),Z7182,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u30 Z688 30),Z4268,(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R (R Z1498 u85 85) u94 94),Z5379,(R (R Z1498 u85 85) u94 94),(R (R Z1498 u85 85) u94 94)⟩,⟨Z2409,(R (R Z6759 u4 4) u68 68),Z2409,Z2409⟩,⟨Z3172,Z7474,Z3172,Z3172⟩⟩,⟨⟨Z815,Z4504,Z815,Z815⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5671,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2616,(R (R (R Z6865 u4 4) u68 68) u108 108),Z2616,Z2616⟩,⟨Z3306,(R (R Z7800 u104 104) u108 108),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u8 Z310 8),Z3743,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨(R u82 Z1134 82),Z5020,(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨(R u37 Z1973 37),(R (R Z6026 u4 4) u68 68),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u56 Z2811 56),Z7035,(R u56 Z2811 56),(R u56 Z2811 56)⟩⟩,⟨⟨Z578,Z4120,Z578,Z578⟩,⟨(R u27 Z1365 27),Z5156,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u37 Z2285 37),(R Z6636 u108 108),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2974 121),(R Z7270 u104 104),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z721 u94 94),Z4324,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u30 Z1516 30),Z5452,(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨Z2438,(R (R Z6778 u4 4) u68 68),Z2438,Z2438⟩,⟨(R Z3209 u94 94),Z7656,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R u82 Z916 82),Z4552,(R u82 Z916 82),(R u82 Z916 82)⟩,⟨Z1800,Z5736,Z1800,Z1800⟩,⟨Z2649,(R (R Z6882 u4 4) u68 68),Z2649,Z2649⟩,⟨Z3382,(R Z7820 u108 108),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3512,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u27 Z945 27),Z4612,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R (R (R Z1867 u68 68) u98 98) u104 104),Z5780,(R (R (R Z1867 u68 68) u98 98) u104 104),(R (R (R Z1867 u68 68) u98 98) u104 104)⟩,⟨Z2676,Z6917,Z2676,Z2676⟩⟩,⟨⟨(R u65 Z437 65),Z3810,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1197 u85 85),Z5076,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2140,(R Z6140 u104 104),Z2140,Z2140⟩,⟨(R u56 Z2870 56),Z7112,(R u56 Z2870 56),(R u56 Z2870 56)⟩⟩,⟨⟨(R Z644 u5 5),Z4172,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R u27 Z1395 27),Z5186,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2350,(R (R (R Z6724 u4 4) u68 68) u108 108),Z2350,Z2350⟩,⟨Z3074,(R (R Z7370 u104 104) u108 108),Z3074,Z3074⟩⟩,⟨⟨Z768,Z4398,Z768,Z768⟩,⟨(R u91 Z1586 91),Z5500,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2461,(R (R Z6827 u4 4) u68 68),Z2461,Z2461⟩,⟨Z3264,(R (R Z7747 u98 98) u104 104),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3599,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1014 u4 4),Z4670,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨(R u101 Z1899 101),Z5872,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u37 (R u21 Z2710 21) 37),(R Z6975 u108 108),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨Z492,Z3863,Z492,Z492⟩,⟨(R u8 Z1215 8),Z5103,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2214,Z6328,Z2214,Z2214⟩,⟨(R u57 Z2916 57),(R Z7151 u104 104),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z676,Z4226,Z676,Z676⟩,⟨(R u91 Z1427 91),Z5328,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2379,(R (R Z6743 u4 4) u68 68),Z2379,Z2379⟩,⟨(R u57 Z3118 57),(R Z7448 u98 98),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u8 Z791 8),Z4464,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨Z1642,Z5615,Z1642,Z1642⟩,⟨Z2562,(R (R Z6853 u4 4) u68 68),Z2562,Z2562⟩,⟨(R u56 Z3281 56),Z7783,(R u56 Z3281 56),(R u56 Z3281 56)⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3647,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1095,Z4728,Z1095,Z1095⟩,⟨(R u101 Z1939 101),(R (R (R Z5997 u4 4) u68 68) u104 104),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2796,(R Z7014 u104 104),Z2796,Z2796⟩⟩,⟨⟨(R u27 Z531 27),Z4072,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5133,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2234,Z6600,Z2234,Z2234⟩,⟨Z2946,(R Z7228 u98 98),Z2946,Z2946⟩⟩,⟨⟨Z698,Z4280,Z698,Z698⟩,⟨(R u30 Z1504 30),Z5403,(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨Z2418,(R (R Z6763 u4 4) u68 68),Z2418,Z2418⟩,⟨Z3179,Z7486,Z3179,Z3179⟩⟩,⟨⟨(R Z824 u72 72),Z4514,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5692,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2626,(R (R Z6870 u4 4) u68 68),Z2626,Z2626⟩,⟨(R Z3314 u120 120),(R Z7804 u104 104),(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩⟩,⟨⟨⟨(R (R Z349 u72 72) u103 103),Z3749,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1148,Z5027,Z1148,Z1148⟩,⟨(R u56 (R u8 Z2027 8) 56),Z6040,(R u56 (R u8 Z2027 8) 56),(R u56 (R u8 Z2027 8) 56)⟩,⟨Z2845,(R Z7045 u104 104),Z2845,Z2845⟩⟩,⟨⟨(R Z589 u4 4),Z4130,(R Z589 u4 4),(R Z589 u4 4)⟩,⟨(R u27 Z1377 27),Z5163,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u101 Z2310 101),Z6660,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2978 121),Z7282,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z726,Z4336,Z726,Z726⟩,⟨(R u30 Z1520 30),Z5462,(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨Z2442,(R (R (R Z6785 u4 4) u68 68) u104 104),Z2442,Z2442⟩,⟨Z3233,(R Z7663 u104 104),Z3233,Z3233⟩⟩,⟨⟨(R u82 Z922 82),Z4562,(R u82 Z922 82),(R u82 Z922 82)⟩,⟨(R Z1813 u103 103),Z5752,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u56 Z2653 56),(R Z6891 u98 98),(R u56 Z2653 56),(R u56 Z2653 56)⟩,⟨Z3417,Z7836,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3522,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z970 91),Z4624,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u37 Z1873 37),Z5793,(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨Z2683,Z6927,Z2683,Z2683⟩⟩,⟨⟨Z455,Z3817,Z455,Z455⟩,⟨Z1201,Z5082,Z1201,Z1201⟩,⟨(R (R Z2165 u98 98) u108 108),(R Z6256 u98 98),(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨(R u56 Z2874 56),Z7116,(R u56 Z2874 56),(R u56 Z2874 56)⟩⟩,⟨⟨Z650,Z4184,Z650,Z650⟩,⟨(R u27 Z1399 27),Z5194,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2355,(R (R Z6728 u4 4) u68 68),Z2355,Z2355⟩,⟨Z3089,(R Z7375 u104 104),Z3089,Z3089⟩⟩,⟨⟨Z773,Z4416,Z773,Z773⟩,⟨(R u91 Z1596 91),Z5535,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2477,(R (R (R (R Z6841 u4 4) u68 68) u98 98) u108 108),Z2477,Z2477⟩,⟨Z3268,(R Z7762 u98 98),Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3616,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1022,Z4682,Z1022,Z1022⟩,⟨(R (R u101 Z1904 101) u103 103),(R (R Z5960 u4 4) u68 68),(R (R u101 Z1904 101) u103 103),(R (R u101 Z1904 101) u103 103)⟩,⟨(R u101 Z2734 101),Z6980,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z499,Z3874,Z499,Z499⟩,⟨(R u56 (R u8 Z1220 8) 56),Z5112,(R u56 (R u8 Z1220 8) 56),(R u56 (R u8 Z1220 8) 56)⟩,⟨(R Z2221 u108 108),(R Z6462 u104 104),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2932 121),(R Z7155 u108 108),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z680,Z4236,Z680,Z680⟩,⟨Z1446,Z5358,Z1446,Z1446⟩,⟨Z2388,(R (R Z6747 u4 4) u68 68),Z2388,Z2388⟩,⟨(R u121 Z3138 121),(R (R Z7461 u104 104) u108 108),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z796,Z4476,Z796,Z796⟩,⟨Z1652,Z5656,Z1652,Z1652⟩,⟨(R u82 Z2574 82),(R (R (R Z6857 u4 4) u68 68) u104 104),(R u82 Z2574 82),(R u82 Z2574 82)⟩,⟨Z3291,Z7791,Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R Z294 u72 72),Z3668,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u30 (R u21 Z1103 21) 30),Z4957,(R u30 (R u21 Z1103 21) 30),(R u30 (R u21 Z1103 21) 30)⟩,⟨(R u37 Z1959 37),(R (R Z6008 u4 4) u68 68),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R Z2800 u120 120),Z7023,(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨(R u91 Z548 91),Z4084,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5138,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2240,(R Z6614 u104 104),Z2240,Z2240⟩,⟨(R u57 Z2950 57),(R (R Z7249 u98 98) u104 104),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z704,Z4292,Z704,Z704⟩,⟨(R u30 Z1508 30),Z5431,(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨(R Z2429 u103 103),(R (R Z6770 u4 4) u68 68),(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨Z3195,(R Z7646 u98 98),Z3195,Z3195⟩⟩,⟨⟨(R Z829 u72 72),Z4528,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1735,Z5707,Z1735,Z1735⟩,⟨Z2639,(R (R Z6874 u4 4) u68 68),Z2639,Z2639⟩,⟨Z3337,(R Z7810 u104 104),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u8 Z356 8),Z3756,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u21 Z1152 21),Z5041,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u57 Z2067 57),(R Z6070 u104 104),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R (R Z2856 u103 103) u120 120),Z7053,(R (R Z2856 u103 103) u120 120),(R (R Z2856 u103 103) u120 120)⟩⟩,⟨⟨Z603,Z4142,Z603,Z603⟩,⟨(R u91 Z1381 91),Z5171,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u101 Z2317 101),Z6696,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z2982 121),(R Z7300 u108 108),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z751,Z4352,Z751,Z751⟩,⟨(R u27 Z1554 27),Z5466,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2446,(R (R Z6789 u4 4) u68 68),Z2446,Z2446⟩,⟨Z3240,Z7682,Z3240,Z3240⟩⟩,⟨⟨(R u82 Z926 82),Z4570,(R u82 Z926 82),(R u82 Z926 82)⟩,⟨Z1819,Z5760,Z1819,Z1819⟩,⟨Z2657,Z6896,Z2657,Z2657⟩,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3445,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u82 Z931 82),Z4588,(R u82 Z931 82),(R u82 Z931 82)⟩,⟨Z1826,Z5769,Z1826,Z1826⟩,⟨Z2662,(R Z6907 u98 98),Z2662,Z2662⟩⟩,⟨⟨(R u8 Z367 8),Z3776,(R u8 Z367 8),(R u8 Z367 8)⟩,⟨Z1182,Z5065,Z1182,Z1182⟩,⟨(R u121 Z2109 121),Z6088,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u56 Z2862 56),(R Z7074 u104 104),(R u56 Z2862 56),(R u56 Z2862 56)⟩⟩,⟨⟨(R (R Z616 u68 68) u108 108),Z4154,(R (R Z616 u68 68) u108 108),(R (R Z616 u68 68) u108 108)⟩,⟨(R u91 Z1387 91),Z5177,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2330,(R (R Z6714 u4 4) u68 68),Z2330,Z2330⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7335 u104 104),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z757,Z4372,Z757,Z757⟩,⟨(R u27 Z1565 27),Z5479,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2451,(R (R Z6820 u4 4) u68 68),Z2451,Z2451⟩,⟨Z3252,(R Z7740 u98 98),Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3543,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u91 Z980 91),Z4650,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1885 37),Z5820,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R Z2694 u120 120),(R Z6939 u108 108),(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨Z478,Z3832,Z478,Z478⟩,⟨(R u8 Z1207 8),Z5090,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z2170,Z6276,Z2170,Z2170⟩,⟨(R u56 Z2879 56),(R Z7138 u108 108),(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨Z669,Z4204,Z669,Z669⟩,⟨(R u27 Z1404 27),Z5276,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2369,(R (R Z6733 u4 4) u68 68),Z2369,Z2369⟩,⟨(R Z3101 u108 108),Z7385,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u8 Z779 8),Z4436,(R u8 Z779 8),(R u8 Z779 8)⟩,⟨(R u30 Z1620 30),Z5588,(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R u57 Z2490 57),(R (R (R Z6846 u4 4) u68 68) u98 98),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨(R u56 Z3273 56),(R Z7771 u104 104),(R u56 Z3273 56),(R u56 Z3273 56)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3635,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1040 u68 68),Z4692,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨(R u37 Z1909 37),(R (R Z5972 u4 4) u68 68),(R u37 Z1909 37),(R u37 Z1909 37)⟩,⟨(R u56 Z2754 56),Z7005,(R u56 Z2754 56),(R u56 Z2754 56)⟩⟩,⟨⟨Z508,Z3883,Z508,Z508⟩,⟨Z1238,Z5117,Z1238,Z1238⟩,⟨Z2227,(R Z6548 u98 98),Z2227,Z2227⟩,⟨(R u121 Z2939 121),Z7170,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u30 Z685 30),Z4256,(R u30 Z685 30),(R u30 Z685 30)⟩,⟨(R (R Z1494 u85 85) u94 94),Z5375,(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨Z2403,(R (R (R Z6756 u4 4) u68 68) u104 104),Z2403,Z2403⟩,⟨(R u121 Z3150 121),(R Z7466 u104 104),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z809,Z4490,Z809,Z809⟩,⟨Z1657,Z5665,Z1657,Z1657⟩,⟨(R Z2588 u98 98),(R (R (R Z6862 u4 4) u68 68) u104 104),(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨Z3300,(R (R Z7797 u104 104) u108 108),Z3300,Z3300⟩⟩⟩,⟨⟨⟨Z300,Z3726,Z300,Z300⟩,⟨Z1111,Z5013,Z1111,Z1111⟩,⟨(R u37 Z1970 37),(R (R Z6020 u4 4) u68 68),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2806,Z7031,Z2806,Z2806⟩⟩,⟨⟨Z560,Z4104,Z560,Z560⟩,⟨(R u82 Z1353 82),Z5152,(R u82 Z1353 82),(R u82 Z1353 82)⟩,⟨Z2245,(R Z6626 u104 104),Z2245,Z2245⟩,⟨(R u57 Z2955 57),(R Z7267 u104 104),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z715,Z4316,Z715,Z715⟩,⟨(R u30 Z1513 30),Z5443,(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨Z2435,(R (R Z6775 u4 4) u68 68),Z2435,Z2435⟩,⟨(R Z3206 u94 94),(R Z7652 u104 104),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨(R u82 Z911 82),Z4544,(R u82 Z911 82),(R u82 Z911 82)⟩,⟨Z1787,Z5715,Z1787,Z1787⟩,⟨Z2646,(R (R Z6879 u4 4) u68 68),Z2646,Z2646⟩,⟨Z3376,(R Z7815 u104 104),Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3508,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u82 Z935 82),Z4598,(R u82 Z935 82),(R u82 Z935 82)⟩,⟨Z1835,Z5774,Z1835,Z1835⟩,⟨(R u56 Z2666 56),Z6913,(R u56 Z2666 56),(R u56 Z2666 56)⟩⟩,⟨⟨Z406,Z3787,Z406,Z406⟩,⟨Z1194,Z5071,Z1194,Z1194⟩,⟨Z2130,Z6122,Z2130,Z2130⟩,⟨(R u56 Z2867 56),Z7109,(R u56 Z2867 56),(R u56 Z2867 56)⟩⟩,⟨⟨(R Z640 u5 5),Z4164,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u91 Z1391 91),Z5182,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2342,(R (R (R Z6721 u4 4) u68 68) u98 98),Z2342,Z2342⟩,⟨Z3052,(R Z7356 u98 98),Z3052,Z3052⟩⟩,⟨⟨Z761,Z4388,Z761,Z761⟩,⟨(R u91 Z1580 91),Z5493,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2456,(R (R Z6824 u4 4) u68 68),Z2456,Z2456⟩,⟨Z3260,(R (R Z7744 u98 98) u104 104),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3575,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1010 u4 4) u18 18),Z4664,(R (R Z1010 u4 4) u18 18),(R (R Z1010 u4 4) u18 18)⟩,⟨(R u101 Z1892 101),Z5851,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R Z2699 u120 120),(R Z6972 u98 98),(R Z2699 u120 120),(R Z2699 u120 120)⟩⟩,⟨⟨Z485,Z3860,Z485,Z485⟩,⟨(R u56 (R u8 Z1211 8) 56),Z5095,(R u56 (R u8 Z1211 8) 56),(R u56 (R u8 Z1211 8) 56)⟩,⟨Z2194,Z6304,Z2194,Z2194⟩,⟨(R u56 Z2884 56),(R Z7148 u104 104),(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨Z673,Z4216,Z673,Z673⟩,⟨(R u91 Z1424 91),Z5317,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2376,(R (R (R Z6740 u4 4) u68 68) u104 104),Z2376,Z2376⟩,⟨(R u57 Z3106 57),Z7430,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u8 Z786 8),Z4448,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨Z1631,Z5606,Z1631,Z1631⟩,⟨Z2537,(R (R Z6850 u4 4) u68 68),Z2537,Z2537⟩,⟨Z3277,(R Z7775 u104 104),Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3642,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z4722,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u37 Z1913 37),(R (R (R Z5992 u4 4) u68 68) u98 98),(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨Z2778,(R Z7011 u104 104),Z2778,Z2778⟩⟩,⟨⟨Z512,Z4056,Z512,Z512⟩,⟨(R (R Z1252 u72 72) u120 120),Z5129,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨Z2231,(R Z6564 u98 98),Z2231,Z2231⟩,⟨(R u121 Z2943 121),(R Z7194 u104 104),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z689,Z4272,Z689,Z689⟩,⟨(R u30 Z1501 30),Z5381,(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨Z2411,(R (R Z6760 u4 4) u68 68),Z2411,Z2411⟩,⟨(R u30 Z3173 30),Z7477,(R u30 Z3173 30),(R u30 Z3173 30)⟩⟩,⟨⟨Z816,Z4506,Z816,Z816⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5673,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2619,(R (R (R Z6866 u4 4) u68 68) u108 108),Z2619,Z2619⟩,⟨Z3309,(R (R Z7801 u104 104) u108 108),Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R Z326 u5 5),Z3745,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨Z1137,Z5021,Z1137,Z1137⟩,⟨(R u37 Z1974 37),Z6030,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u56 Z2813 56),Z7037,(R u56 Z2813 56),(R u56 Z2813 56)⟩⟩,⟨⟨Z584,Z4124,Z584,Z584⟩,⟨(R u27 Z1371 27),Z5158,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u37 Z2291 37),(R Z6640 u108 108),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2975 121),(R Z7271 u104 104),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R Z722 u94 94),Z4328,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u30 Z1517 30),Z5454,(R u30 Z1517 30),(R u30 Z1517 30)⟩,⟨Z2439,(R (R Z6781 u4 4) u68 68),Z2439,Z2439⟩,⟨(R Z3210 u94 94),(R (R Z7660 u104 104) u108 108),(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩,⟨⟨(R u82 Z918 82),Z4554,(R u82 Z918 82),(R u82 Z918 82)⟩,⟨Z1801,Z5737,Z1801,Z1801⟩,⟨Z2650,(R (R Z6883 u4 4) u68 68),Z2650,Z2650⟩,⟨Z3384,(R Z7822 u108 108),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3515,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u27 Z954 27),Z4614,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R (R Z1868 u68 68) u98 98) u108 108),Z5787,(R (R (R Z1868 u68 68) u98 98) u108 108),(R (R (R Z1868 u68 68) u98 98) u108 108)⟩,⟨Z2677,Z6920,Z2677,Z2677⟩⟩,⟨⟨(R u65 Z441 65),Z3813,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1198 u85 85),Z5078,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2150,Z6168,Z2150,Z2150⟩,⟨(R u56 Z2871 56),Z7113,(R u56 Z2871 56),(R u56 Z2871 56)⟩⟩,⟨⟨Z645,Z4178,Z645,Z645⟩,⟨(R u27 Z1396 27),Z5190,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2351,(R (R Z6725 u4 4) u68 68),Z2351,Z2351⟩,⟨Z3075,(R Z7371 u104 104),Z3075,Z3075⟩⟩,⟨⟨Z770,Z4400,Z770,Z770⟩,⟨(R u91 Z1590 91),Z5506,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2464,(R (R Z6828 u4 4) u68 68),Z2464,Z2464⟩,⟨Z3265,(R (R Z7751 u98 98) u108 108),Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3603,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1015 u4 4) u18 18),Z4672,(R (R Z1015 u4 4) u18 18),(R (R Z1015 u4 4) u18 18)⟩,⟨(R u101 Z1901 101),(R (R Z5954 u4 4) u68 68),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u37 (R u21 Z2716 21) 37),Z6976,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨Z495,Z3864,Z495,Z495⟩,⟨(R u56 (R u8 Z1217 8) 56),Z5106,(R u56 (R u8 Z1217 8) 56),(R u56 (R u8 Z1217 8) 56)⟩,⟨(R Z2217 u108 108),Z6332,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u57 Z2923 57),(R Z7152 u108 108),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R u30 Z677 30),Z4228,(R u30 Z677 30),(R u30 Z677 30)⟩,⟨(R u91 Z1428 91),Z5333,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2380,(R (R Z6744 u4 4) u68 68),Z2380,Z2380⟩,⟨(R u121 Z3132 121),(R Z7450 u98 98),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u8 Z792 8),Z4468,(R u8 Z792 8),(R u8 Z792 8)⟩,⟨Z1649,Z5616,Z1649,Z1649⟩,⟨(R Z2563 u18 18),(R (R Z6854 u4 4) u68 68),(R Z2563 u18 18),(R Z2563 u18 18)⟩,⟨(R u56 Z3282 56),Z7787,(R u56 Z3282 56),(R u56 Z3282 56)⟩⟩⟩,⟨⟨⟨Z247,Z3661,Z247,Z247⟩,⟨(R u30 (R u21 Z1097 21) 30),Z4732,(R u30 (R u21 Z1097 21) 30),(R u30 (R u21 Z1097 21) 30)⟩,⟨(R u101 Z1940 101),(R (R (R Z5998 u4 4) u68 68) u104 104),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2797,(R Z7015 u104 104),Z2797,Z2797⟩⟩,⟨⟨(R u91 Z541 91),Z4076,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5135,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2235,(R (R Z6602 u104 104) u108 108),Z2235,Z2235⟩,⟨(R u57 Z2947 57),(R Z7230 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z699,Z4284,Z699,Z699⟩,⟨(R u30 Z1505 30),Z5405,(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨Z2420,(R (R Z6764 u4 4) u68 68),Z2420,Z2420⟩,⟨Z3186,(R Z7643 u98 98),Z3186,Z3186⟩⟩,⟨⟨(R Z825 u72 72),Z4516,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1726,Z5695,Z1726,Z1726⟩,⟨Z2627,(R (R Z6871 u4 4) u68 68),Z2627,Z2627⟩,⟨(R Z3315 u120 120),(R Z7806 u104 104),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩⟩,⟨⟨⟨(R (R Z350 u72 72) u103 103),Z3750,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u21 Z1149 21),Z5029,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u8 Z2029 8),Z6044,(R u8 Z2029 8),(R u8 Z2029 8)⟩,⟨Z2850,Z7047,Z2850,Z2850⟩⟩,⟨⟨(R Z590 u4 4),Z4132,(R Z590 u4 4),(R Z590 u4 4)⟩,⟨(R u91 Z1378 91),Z5164,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u101 Z2311 101),Z6668,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z2979 121),Z7286,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z728,Z4344,Z728,Z728⟩,⟨(R u30 Z1523 30),Z5463,(R u30 Z1523 30),(R u30 Z1523 30)⟩,⟨Z2443,(R (R (R Z6786 u4 4) u68 68) u108 108),Z2443,Z2443⟩,⟨Z3234,(R Z7664 u104 104),Z3234,Z3234⟩⟩,⟨⟨(R u82 Z923 82),Z4564,(R u82 Z923 82),(R u82 Z923 82)⟩,⟨(R Z1814 u103 103),Z5754,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u56 Z2654 56),Z6892,(R u56 Z2654 56),(R u56 Z2654 56)⟩,⟨Z3420,Z7839,Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3524,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z971 91),Z4626,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1879 37),Z5797,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2687,Z6928,Z2687,Z2687⟩⟩,⟨⟨Z459,Z3823,Z459,Z459⟩,⟨Z1202,Z5083,Z1202,Z1202⟩,⟨(R Z2166 u108 108),(R Z6262 u104 104),(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u56 Z2875 56),(R (R Z7129 u98 98) u104 104),(R u56 Z2875 56),(R u56 Z2875 56)⟩⟩,⟨⟨Z656,Z4186,Z656,Z656⟩,⟨(R u27 Z1400 27),Z5206,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2358,(R (R Z6729 u4 4) u68 68),Z2358,Z2358⟩,⟨Z3093,(R Z7376 u104 104),Z3093,Z3093⟩⟩,⟨⟨Z774,Z4420,Z774,Z774⟩,⟨(R u91 Z1597 91),Z5550,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R (R Z2482 u104 104) u108 108),(R (R (R Z6842 u4 4) u68 68) u98 98),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨(R u56 Z3269 56),(R Z7763 u98 98),(R u56 Z3269 56),(R u56 Z3269 56)⟩⟩⟩,⟨⟨⟨Z88,Z3619,Z88,Z88⟩,⟨(R u82 Z1026 82),Z4684,(R u82 Z1026 82),(R u82 Z1026 82)⟩,⟨Z1905,(R (R Z5962 u4 4) u68 68),Z1905,Z1905⟩,⟨(R u101 Z2738 101),(R (R Z6993 u98 98) u104 104),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z501,Z3875,Z501,Z501⟩,⟨(R u56 (R u8 Z1221 8) 56),Z5113,(R u56 (R u8 Z1221 8) 56),(R u56 (R u8 Z1221 8) 56)⟩,⟨Z2222,(R Z6464 u104 104),Z2222,Z2222⟩,⟨(R u121 Z2933 121),(R Z7157 u108 108),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u30 Z681 30),Z4244,(R u30 Z681 30),(R u30 Z681 30)⟩,⟨Z1447,Z5360,Z1447,Z1447⟩,⟨Z2389,(R (R Z6748 u4 4) u68 68),Z2389,Z2389⟩,⟨(R u121 Z3142 121),(R Z7462 u104 104),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u8 Z797 8),Z4480,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨(R Z1653 u94 94),Z5661,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2578,(R (R (R Z6858 u4 4) u68 68) u104 104),Z2578,Z2578⟩,⟨Z3293,Z7792,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R Z295 u72 72),Z3670,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u30 (R u21 Z1104 21) 30),Z4981,(R u30 (R u21 Z1104 21) 30),(R u30 (R u21 Z1104 21) 30)⟩,⟨(R u37 Z1960 37),(R (R Z6010 u4 4) u68 68),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R Z2801 u120 120),Z7024,(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨(R u91 Z554 91),Z4088,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1307,Z5146,Z1307,Z1307⟩,⟨Z2241,(R Z6616 u104 104),Z2241,Z2241⟩,⟨(R u57 Z2951 57),(R (R Z7250 u98 98) u108 108),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z706,Z4296,Z706,Z706⟩,⟨(R u30 Z1509 30),Z5432,(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨(R Z2430 u103 103),(R (R (R Z6771 u4 4) u68 68) u104 104),(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨Z3196,(R Z7647 u98 98),Z3196,Z3196⟩⟩,⟨⟨Z830,Z4530,Z830,Z830⟩,⟨Z1737,Z5708,Z1737,Z1737⟩,⟨Z2641,(R (R Z6875 u4 4) u68 68),Z2641,Z2641⟩,⟨Z3339,(R Z7811 u104 104),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u8 Z357 8),Z3762,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u21 Z1164 21),Z5057,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u121 Z2093 121),(R Z6072 u104 104),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R (R Z2857 u103 103) u120 120),Z7056,(R (R Z2857 u103 103) u120 120),(R (R Z2857 u103 103) u120 120)⟩⟩,⟨⟨(R Z612 u68 68),Z4144,(R Z612 u68 68),(R Z612 u68 68)⟩,⟨(R u91 Z1382 91),Z5172,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u101 Z2320 101),Z6698,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7301,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z752,Z4360,Z752,Z752⟩,⟨(R u27 Z1558 27),Z5467,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2447,(R (R Z6790 u4 4) u68 68),Z2447,Z2447⟩,⟨Z3245,Z7683,Z3245,Z3245⟩⟩,⟨⟨(R u82 Z927 82),Z4572,(R u82 Z927 82),(R u82 Z927 82)⟩,⟨Z1820,Z5761,Z1820,Z1820⟩,⟨(R u56 Z2658 56),Z6898,(R u56 Z2658 56),(R u56 Z2658 56)⟩,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3446,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u82 Z932 82),Z4592,(R u82 Z932 82),(R u82 Z932 82)⟩,⟨Z1829,Z5771,Z1829,Z1829⟩,⟨Z2663,(R Z6909 u104 104),Z2663,Z2663⟩⟩,⟨⟨(R u8 Z368 8),Z3780,(R u8 Z368 8),(R u8 Z368 8)⟩,⟨Z1183,Z5066,Z1183,Z1183⟩,⟨Z2112,Z6092,Z2112,Z2112⟩,⟨(R u56 Z2863 56),(R Z7075 u108 108),(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨(R (R Z617 u68 68) u108 108),Z4156,(R (R Z617 u68 68) u108 108),(R (R Z617 u68 68) u108 108)⟩,⟨(R u91 Z1388 91),Z5178,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2339,(R (R Z6715 u4 4) u68 68),Z2339,Z2339⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7337,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z758,Z4376,Z758,Z758⟩,⟨(R u27 Z1566 27),Z5481,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2452,(R (R (R Z6821 u4 4) u68 68) u104 104),Z2452,Z2452⟩,⟨Z3257,(R (R (R Z7741 u98 98) u104 104) u108 108),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3564,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z982 91),Z4652,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 (R Z1888 u5 5) 37),Z5838,(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩,⟨(R Z2695 u120 120),Z6940,(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨Z481,Z3854,Z481,Z481⟩,⟨(R u56 Z1208 56),Z5091,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z2175,Z6280,Z2175,Z2175⟩,⟨(R u56 Z2880 56),Z7144,(R u56 Z2880 56),(R u56 Z2880 56)⟩⟩,⟨⟨Z670,Z4206,Z670,Z670⟩,⟨(R u91 Z1421 91),Z5297,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2371,(R (R Z6736 u4 4) u68 68),Z2371,Z2371⟩,⟨(R Z3102 u108 108),Z7387,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u8 Z782 8),Z4440,(R u8 Z782 8),(R u8 Z782 8)⟩,⟨(R u30 Z1621 30),Z5591,(R u30 Z1621 30),(R u30 Z1621 30)⟩,⟨(R u121 Z2516 121),(R (R (R Z6847 u4 4) u68 68) u98 98),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3274,(R Z7772 u104 104),Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3637,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u21 Z1044 21),Z4700,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u37 Z1910 37),(R (R Z5982 u4 4) u68 68),(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨(R u56 Z2764 56),Z7008,(R u56 Z2764 56),(R u56 Z2764 56)⟩⟩,⟨⟨Z509,Z3884,Z509,Z509⟩,⟨(R Z1249 u120 120),Z5125,(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z2228,(R Z6554 u98 98),Z2228,Z2228⟩,⟨(R u121 Z2940 121),Z7176,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z686,Z4260,Z686,Z686⟩,⟨(R (R Z1495 u85 85) u94 94),Z5376,(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨Z2404,(R (R (R Z6757 u4 4) u68 68) u108 108),Z2404,Z2404⟩,⟨Z3155,(R Z7467 u104 104),Z3155,Z3155⟩⟩,⟨⟨Z810,Z4492,Z810,Z810⟩,⟨(R Z1658 u94 94),Z5666,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2594,(R (R (R Z6863 u4 4) u68 68) u108 108),Z2594,Z2594⟩,⟨Z3302,(R (R Z7798 u104 104) u108 108),Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u8 Z308 8),Z3729,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u30 Z1115 30),Z5014,(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨(R u37 Z1971 37),(R (R Z6022 u4 4) u68 68),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u56 Z2807 56),Z7032,(R u56 Z2807 56),(R u56 Z2807 56)⟩⟩,⟨⟨Z565,Z4112,Z565,Z565⟩,⟨(R Z1356 u94 94),Z5154,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2276,(R Z6628 u104 104),Z2276,Z2276⟩,⟨(R u57 Z2956 57),(R Z7268 u104 104),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R Z718 u94 94),Z4320,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u30 Z1514 30),Z5444,(R u30 Z1514 30),(R u30 Z1514 30)⟩,⟨Z2436,(R (R Z6776 u4 4) u68 68),Z2436,Z2436⟩,⟨(R Z3207 u94 94),(R Z7653 u108 108),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨(R u82 Z913 82),Z4546,(R u82 Z913 82),(R u82 Z913 82)⟩,⟨Z1788,Z5716,Z1788,Z1788⟩,⟨Z2647,(R (R Z6880 u4 4) u68 68),Z2647,Z2647⟩,⟨Z3378,(R Z7817 u104 104),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3509,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z936,Z4600,Z936,Z936⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),Z5776,(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,⟨Z2667,Z6915,Z2667,Z2667⟩⟩,⟨⟨(R u1 Z411 1),Z3789,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1195 u85 85),Z5072,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2132,Z6124,Z2132,Z2132⟩,⟨(R u56 Z2868 56),(R Z7110 u104 104),(R u56 Z2868 56),(R u56 Z2868 56)⟩⟩,⟨⟨(R Z642 u5 5),Z4166,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u91 Z1393 91),Z5184,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2345,(R (R Z6722 u4 4) u68 68),Z2345,Z2345⟩,⟨Z3069,(R Z7358 u98 98),Z3069,Z3069⟩⟩,⟨⟨Z764,Z4392,Z764,Z764⟩,⟨(R u91 Z1584 91),Z5494,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2458,(R (R Z6825 u4 4) u68 68),Z2458,Z2458⟩,⟨Z3262,(R (R Z7745 u98 98) u104 104),Z3262,Z3262⟩⟩⟩,⟨⟨⟨Z35,Z3577,Z35,Z35⟩,⟨(R Z1011 u18 18),Z4666,(R Z1011 u18 18),(R Z1011 u18 18)⟩,⟨(R u101 Z1893 101),Z5854,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2700,Z6973,Z2700,Z2700⟩⟩,⟨⟨Z488,Z3861,Z488,Z488⟩,⟨Z1212,Z5099,Z1212,Z1212⟩,⟨Z2207,(R Z6318 u104 104),Z2207,Z2207⟩,⟨(R u56 Z2885 56),(R Z7149 u104 104),(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R u30 Z674 30),Z4220,(R u30 Z674 30),(R u30 Z674 30)⟩,⟨(R u91 Z1425 91),Z5322,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2377,(R (R (R Z6741 u4 4) u68 68) u108 108),Z2377,Z2377⟩,⟨(R u57 Z3112 57),Z7432,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z787,Z4452,Z787,Z787⟩,⟨Z1640,Z5608,Z1640,Z1640⟩,⟨Z2541,(R (R Z6851 u4 4) u68 68),Z2541,Z2541⟩,⟨(R u56 Z3278 56),(R Z7777 u108 108),(R u56 Z3278 56),(R u56 Z3278 56)⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3644,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z4724,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u37 Z1914 37),(R (R Z5994 u4 4) u68 68),(R u37 Z1914 37),(R u37 Z1914 37)⟩,⟨Z2784,(R Z7012 u104 104),Z2784,Z2784⟩⟩,⟨⟨(R u27 Z518 27),Z4060,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R (R Z1253 u72 72) u120 120),Z5131,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨Z2232,(R Z6570 u104 104),Z2232,Z2232⟩,⟨(R u121 Z2944 121),Z7196,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u30 Z690 30),Z4274,(R u30 Z690 30),(R u30 Z690 30)⟩,⟨(R u30 Z1502 30),Z5388,(R u30 Z1502 30),(R u30 Z1502 30)⟩,⟨Z2414,(R (R Z6761 u4 4) u68 68),Z2414,Z2414⟩,⟨(R u30 Z3174 30),Z7478,(R u30 Z3174 30),(R u30 Z3174 30)⟩⟩,⟨⟨Z819,Z4508,Z819,Z819⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5678,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2621,(R (R (R Z6867 u4 4) u68 68) u108 108),Z2621,Z2621⟩,⟨(R Z3311 u120 120),(R (R Z7802 u104 104) u108 108),(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩⟩,⟨⟨⟨(R Z347 u72 72),Z3746,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u82 Z1140 82),Z5022,(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨(R u56 Z2017 56),Z6032,(R u56 Z2017 56),(R u56 Z2017 56)⟩,⟨(R u56 Z2815 56),Z7038,(R u56 Z2815 56),(R u56 Z2815 56)⟩⟩,⟨⟨(R Z587 u4 4),Z4126,(R Z587 u4 4),(R Z587 u4 4)⟩,⟨(R u27 Z1372 27),Z5159,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u101 Z2304 101),(R Z6648 u108 108),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z2976 121),(R Z7272 u108 108),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z723 u94 94),Z4330,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u30 Z1518 30),Z5457,(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨Z2440,(R (R (R Z6783 u4 4) u68 68) u98 98),Z2440,Z2440⟩,⟨Z3211,(R Z7661 u104 104),Z3211,Z3211⟩⟩,⟨⟨(R u82 Z920 82),Z4556,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨Z1811,Z5750,Z1811,Z1811⟩,⟨Z2651,Z6884,Z2651,Z2651⟩,⟨Z3390,(R Z7826 u108 108),Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3517,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u91 Z964 91),Z4616,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R (R (R Z1869 u68 68) u104 104) u108 108),Z5788,(R (R (R Z1869 u68 68) u104 104) u108 108),(R (R (R Z1869 u68 68) u104 104) u108 108)⟩,⟨Z2681,(R Z6924 u104 104),Z2681,Z2681⟩⟩,⟨⟨(R u65 Z443 65),Z3814,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1199,Z5079,Z1199,Z1199⟩,⟨Z2162,(R Z6206 u108 108),Z2162,Z2162⟩,⟨(R u56 Z2872 56),Z7114,(R u56 Z2872 56),(R u56 Z2872 56)⟩⟩,⟨⟨Z647,Z4180,Z647,Z647⟩,⟨(R u27 Z1397 27),Z5191,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2353,(R (R Z6726 u4 4) u68 68),Z2353,Z2353⟩,⟨Z3076,(R Z7372 u104 104),Z3076,Z3076⟩⟩,⟨⟨Z771,Z4404,Z771,Z771⟩,⟨(R u91 Z1591 91),Z5507,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2465,(R (R (R Z6839 u4 4) u68 68) u98 98),Z2465,Z2465⟩,⟨(R u56 Z3266 56),(R (R Z7753 u98 98) u108 108),(R u56 Z3266 56),(R u56 Z3266 56)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3613,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u82 Z1016 82),Z4674,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨(R u101 Z1902 101),(R (R Z5956 u4 4) u68 68),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u101 Z2729 101),Z6977,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z497,Z3866,Z497,Z497⟩,⟨(R u8 Z1218 8),Z5108,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R Z2219 u108 108),(R Z6454 u98 98),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2930 121),(R Z7153 u108 108),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z678,Z4230,Z678,Z678⟩,⟨(R u91 Z1429 91),Z5354,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2381,(R (R Z6745 u4 4) u68 68),Z2381,Z2381⟩,⟨(R u121 Z3136 121),(R Z7453 u104 104),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u8 Z794 8),Z4472,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨Z1650,Z5636,Z1650,Z1650⟩,⟨Z2568,(R (R Z6855 u4 4) u68 68),Z2568,Z2568⟩,⟨Z3283,Z7788,Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u8 Z261 8),Z3663,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R u21 Z1098 21),Z4911,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u101 Z1941 101),(R (R (R Z5999 u4 4) u68 68) u104 104),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2798,(R Z7016 u108 108),Z2798,Z2798⟩⟩,⟨⟨(R u91 Z544 91),Z4080,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5136,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2236,(R Z6606 u104 104),Z2236,Z2236⟩,⟨(R u57 Z2948 57),(R Z7231 u108 108),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z701,Z4288,Z701,Z701⟩,⟨(R u30 Z1506 30),Z5409,(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨Z2421,(R (R Z6767 u4 4) u68 68),Z2421,Z2421⟩,⟨Z3187,(R (R Z7644 u98 98) u104 104),Z3187,Z3187⟩⟩,⟨⟨(R Z827 u72 72),Z4520,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1733,Z5699,Z1733,Z1733⟩,⟨Z2630,(R (R Z6872 u4 4) u68 68),Z2630,Z2630⟩,⟨(R Z3316 u120 120),(R Z7807 u104 104),(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩⟩,⟨⟨⟨(R Z352 u103 103),Z3752,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u21 Z1150 21),Z5033,(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R u56 (R u8 Z2030 8) 56),Z6054,(R u56 (R u8 Z2030 8) 56),(R u56 (R u8 Z2030 8) 56)⟩,⟨(R (R Z2853 u103 103) u120 120),Z7049,(R (R Z2853 u103 103) u120 120),(R (R Z2853 u103 103) u120 120)⟩⟩,⟨⟨(R Z591 u4 4),Z4136,(R Z591 u4 4),(R Z591 u4 4)⟩,⟨(R u91 Z1379 91),Z5165,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u101 Z2313 101),Z6676,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z2980 121),Z7289,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z733,Z4346,Z733,Z733⟩,⟨(R u30 Z1524 30),Z5464,(R u30 Z1524 30),(R u30 Z1524 30)⟩,⟨Z2444,(R (R Z6787 u4 4) u68 68),Z2444,Z2444⟩,⟨Z3236,(R Z7665 u104 104),Z3236,Z3236⟩⟩,⟨⟨(R u82 Z924 82),Z4566,(R u82 Z924 82),(R u82 Z924 82)⟩,⟨(R Z1817 u103 103),Z5758,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2655,(R Z6893 u104 104),Z2655,Z2655⟩,⟨Z3432,Z7849,Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3525,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u91 Z973 91),Z4640,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 Z1880 37),Z5799,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2688,Z6931,Z2688,Z2688⟩⟩,⟨⟨Z471,Z3828,Z471,Z471⟩,⟨Z1203,Z5085,Z1203,Z1203⟩,⟨(R (R Z2167 u98 98) u108 108),(R Z6264 u104 104),(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨(R u56 Z2876 56),(R Z7131 u98 98),(R u56 Z2876 56),(R u56 Z2876 56)⟩⟩,⟨⟨Z665,Z4188,Z665,Z665⟩,⟨(R u27 Z1401 27),Z5214,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2365,(R (R Z6730 u4 4) u68 68),Z2365,Z2365⟩,⟨Z3096,(R Z7378 u108 108),Z3096,Z3096⟩⟩,⟨⟨Z775,Z4424,Z775,Z775⟩,⟨(R u91 Z1598 91),Z5552,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R (R Z2483 u104 104) u108 108),(R (R (R Z6843 u4 4) u68 68) u98 98),(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,⟨Z3270,(R Z7764 u98 98),Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3620,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u82 Z1028 82),Z4686,(R u82 Z1028 82),(R u82 Z1028 82)⟩,⟨(R u37 Z1906 37),(R (R Z5966 u4 4) u68 68),(R u37 Z1906 37),(R u37 Z1906 37)⟩,⟨(R u101 Z2740 101),(R Z6995 u98 98),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z504,Z3880,Z504,Z504⟩,⟨Z1228,Z5114,Z1228,Z1228⟩,⟨Z2224,Z6480,Z2224,Z2224⟩,⟨(R u121 Z2934 121),Z7162,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z682,Z4248,Z682,Z682⟩,⟨(R u30 Z1450 30),Z5361,(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2392,(R (R Z6749 u4 4) u68 68),Z2392,Z2392⟩,⟨(R u121 Z3143 121),(R Z7463 u104 104),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z804,Z4484,Z804,Z804⟩,⟨(R Z1654 u94 94),Z5662,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u82 Z2580 82),(R (R (R Z6859 u4 4) u68 68) u104 104),(R u82 Z2580 82),(R u82 Z2580 82)⟩,⟨Z3294,Z7793,Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R Z296 u72 72),Z3708,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u21 Z1105 21),Z4988,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u37 Z1961 37),(R (R Z6014 u4 4) u68 68),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R Z2802 u120 120),Z7026,(R Z2802 u120 120),(R Z2802 u120 120)⟩⟩,⟨⟨(R u91 Z555 91),Z4092,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u30 Z1319 30),Z5148,(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨Z2242,(R Z6618 u104 104),Z2242,Z2242⟩,⟨(R u57 Z2952 57),(R Z7251 u98 98),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z708,Z4304,Z708,Z708⟩,⟨(R u30 Z1510 30),Z5433,(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨(R Z2432 u103 103),(R (R (R Z6772 u4 4) u68 68) u108 108),(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨Z3198,(R Z7648 u98 98),Z3198,Z3198⟩⟩,⟨⟨(R u82 (R u65 Z859 65) 82),Z4532,(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨Z1765,Z5710,Z1765,Z1765⟩,⟨Z2642,(R (R Z6876 u4 4) u68 68),Z2642,Z2642⟩,⟨Z3341,(R Z7812 u104 104),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u8 Z361 8),Z3763,(R u8 Z361 8),(R u8 Z361 8)⟩,⟨Z1173,Z5059,Z1173,Z1173⟩,⟨(R u121 Z2096 121),(R Z6076 u108 108),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R Z2858 u103 103),(R Z7061 u108 108),(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨(R (R Z613 u68 68) u108 108),Z4148,(R (R Z613 u68 68) u108 108),(R (R Z613 u68 68) u108 108)⟩,⟨(R u91 Z1383 91),Z5173,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u101 Z2322 101),Z6700,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7302,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z753,Z4362,Z753,Z753⟩,⟨(R u27 Z1559 27),Z5468,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2448,(R (R Z6791 u4 4) u68 68),Z2448,Z2448⟩,⟨Z3246,Z7685,Z3246,Z3246⟩⟩,⟨⟨(R u82 Z928 82),Z4578,(R u82 Z928 82),(R u82 Z928 82)⟩,⟨Z1821,Z5765,Z1821,Z1821⟩,⟨(R u56 Z2659 56),Z6901,(R u56 Z2659 56),(R u56 Z2659 56)⟩,Z3439⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32644 ok32644)
