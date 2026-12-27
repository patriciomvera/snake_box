import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1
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
private def s36765 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326241) (lf 57349) (lf 57349)) (node (lf 106113677893785) (lf 1144008873016803372) (lf 106113677893785) (lf 106113677893785)) (node (lf 33539064504349) (lf 846754799298174990) (lf 33539064504349) (lf 33539064504349)) (node (lf 1099005867797004452) (lf 7305649320498383061004) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 110512261177481) (lf 3457381) (lf 110512261177481) (lf 110512261177481)) (node (lf 26940786663433) (lf 900812294920142876) (lf 26940786663433) (lf 26940786663433)) (node (lf 96718788228421268288241712) (lf 891802890870874148) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 139654017630414) (lf 8781442890692871716878) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 14295474329) (lf 1144021517937393688) (lf 14295474329) (lf 14295474329)) (node (lf 12684992653) (lf 900825489865179176) (lf 12684992653) (lf 12684992653)) (node (lf 7449862223) (lf 1112519963132674118) (lf 7449862223) (lf 7449862223)) (node (lf 2023655) (lf 8781388857392947822624) (lf 2023655) (lf 2023655))) (node (node (lf 1286299) (lf 138551888470140) (lf 1286299) (lf 1286299)) (node (lf 12685058213) (lf 135805658841139) (lf 12685058213) (lf 12685058213)) (node (lf 16980385949) (lf 8781370829800298774536) (lf 16980385949) (lf 16980385949)) (node (lf 70927023841345) (lf 8560181059691454447664) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 873787397950718084) (lf 3391797) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 10699552943005363372067) (lf 1144019868133081152) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 95509714816837451367415836) (lf 720660606197432346) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 9076870068535266394278) (lf 8560136003903971360780) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 86321394720901) (lf 3449251) (lf 86321394720901) (lf 86321394720901)) (node (lf 128104447402121) (lf 9150368772665060474908) (lf 128104447402121) (lf 128104447402121)) (node (lf 9445602264933595480224) (lf 846773490995847216) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1657395038999347248) (lf 1152999578523009038) (lf 1657395038999347248) (lf 1657395038999347248))) (node (node (lf 10671546515) (lf 878296496611885096) (lf 10671546515) (lf 10671546515)) (node (lf 16040452263) (lf 9298023798844391161900) (lf 16040452263) (lf 16040452263)) (node (lf 1744981) (lf 1071978769118249054) (lf 1744981) (lf 1744981)) (node (lf 8523833403) (lf 8191246169420499304480) (lf 8523833403) (lf 8523833403))) (node (node (lf 18144022421519) (lf 1135032463510175844) (lf 18144022421519) (lf 18144022421519)) (node (lf 1564851) (lf 891787497708085256) (lf 1564851) (lf 1564851)) (node (lf 140202833862871) (lf 9445525674049088651272) (lf 140202833862871) (lf 140202833862871)) (node (lf 141304358969569) (lf 8781541995173441486908) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 2617319431) (lf 3440961) (lf 2617319431) (lf 2617319431)) (node (lf 88255274414891845003001860) (lf 1135043455203901560) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 7084401006900703232156) (lf 1112516661644951578) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 128108608659657) (lf 9445777877827245113356) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 927828394321764486) (lf 107212853870620) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 8560118009301034107016) (lf 1026930676673052700) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 118211393167559) (lf 1112519961656279088) (lf 118211393167559) (lf 118211393167559)) (node (lf 1859795) (lf 6493992588950267789338) (lf 1859795) (lf 1859795))) (node (node (lf 101715631349897) (lf 109964250431534) (lf 101715631349897) (lf 101715631349897)) (node (lf 11215908654132681343016) (lf 9298167918430513791028) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 9076798001593970114710) (lf 7305541231908302716936) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2072827) (lf 8191147092427720228900) (lf 2072827) (lf 2072827))) (node (node (lf 122606352326799) (lf 774704907478728732) (lf 122606352326799) (lf 122606352326799)) (node (lf 8120705081) (lf 806229005090111500) (lf 8120705081) (lf 8120705081)) (node (lf 6510338081) (lf 9445732839631948070920) (lf 6510338081) (lf 6510338081)) (node (lf 3252619) (lf 8560289158177139441734) (lf 3252619) (lf 3252619)))) (node (node (node (lf 9740061028098481635332) (lf 3342667) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 8412526037914533249156) (lf 1117002668952191000) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12953575599) (lf 98417028759584) (lf 12953575599) (lf 12953575599)) (node (lf 16980418733) (lf 8560009904213916385294) (lf 16980418733) (lf 16980418733))) (node (node (lf 792721505079378060) (lf 139651064135806) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 11879686285) (lf 9371972895929856196636) (lf 11879686285) (lf 11879686285)) (node (lf 745551) (lf 1071960072789655603) (lf 745551) (lf 745551)) (node (lf 16712114405) (lf 9445579727140221845530) (lf 16712114405) (lf 16712114405))) (node (node (lf 837756402579759250) (lf 1144021520219095098) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 864788446778294416) (lf 1117018065336205412) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 1794259) (lf 5903651732698609958920) (lf 1794259) (lf 1794259)) (node (lf 115457138711704186634616894) (lf 1071946878650286116) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 53328528793625) (lf 864777999537930270) (lf 53328528793625) (lf 53328528793625)) (node (lf 11585104751533025091634) (lf 1044933529236733964) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 7181459491) (lf 6493947545257412608012) (lf 7181459491) (lf 7181459491)) (lf 3162383)))) (node (node (node (node (lf 286739) (lf 3227941) (lf 286739) (lf 286739)) (node (lf 123705863905425) (lf 1035926880006225972) (lf 123705863905425) (lf 123705863905425)) (node (lf 35738221977629) (lf 78070694699022) (lf 35738221977629) (lf 35738221977629)) (node (lf 61029808136231) (lf 8781388846397831544844) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 7379454313395251101828) (lf 3539303) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 31339370061833) (lf 8486258964412544385052) (lf 31339370061833) (lf 31339370061833)) (node (lf 106115691323553) (lf 90167940087844) (lf 106115691323553) (lf 106115691323553)) (node (lf 1144045712428351662) (lf 8191201123528620867598) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 14295670941) (lf 954870333855924252) (lf 14295670941) (lf 14295670941)) (node (lf 11142328850567662002214) (lf 1117002670025932840) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 16040714439) (lf 122052099571763) (lf 16040714439) (lf 16040714439)) (node (lf 113643749955258445950943288) (lf 792721500716531744) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 12684894365) (lf 1117009268907638868) (lf 12684894365) (lf 12684894365)) (node (lf 516153) (lf 806222407751811080) (lf 516153) (lf 516153)) (node (lf 138553096568988) (lf 7305649318299359805448) (lf 138553096568988) (lf 138553096568988)) (node (lf 8658083937) (lf 1044931877553176624) (lf 8658083937) (lf 8658083937)))) (node (node (node (lf 73733) (lf 3359031) (lf 73733) (lf 73733)) (node (lf 1368227) (lf 126457260146790) (lf 1368227) (lf 1368227)) (node (lf 106115557187741) (lf 792718200235491354) (lf 106115557187741) (lf 106115557187741)) (node (lf 1908841) (lf 8191246158425383026700) (lf 1908841) (lf 1908841))) (node (node (lf 94568470151309) (lf 3219847) (lf 94568470151309) (lf 94568470151309)) (node (lf 101716168319113) (lf 8264952078723155656732) (lf 101716168319113) (lf 101716168319113)) (node (lf 1728707) (lf 891811144321777712) (lf 1728707) (lf 1728707)) (node (lf 1007715) (lf 8781695092272004923406) (lf 1007715) (lf 1007715))) (node (node (lf 14429642887) (lf 109964250382376) (lf 14429642887) (lf 14429642887)) (node (lf 131403384938639) (lf 1035937877001551916) (lf 131403384938639) (lf 131403384938639)) (node (lf 2007253) (lf 1071984266676387944) (lf 2007253) (lf 2007253)) (node (lf 17114816731) (lf 999887084515360800) (lf 17114816731) (lf 17114816731))) (node (node (lf 52231030448159) (lf 1144040762276560998) (lf 52231030448159) (lf 52231030448159)) (node (lf 1564823) (lf 98415418146824) (lf 1564823) (lf 1564823)) (node (lf 122610245099679) (lf 8781496930589865377800) (lf 122610245099679) (lf 122610245099679)) (node (lf 141304224751809) (lf 1071960072789819452) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 4765048839) (lf 3195205) (lf 4765048839) (lf 4765048839)) (node (lf 99517413499043) (lf 900805697581842456) (lf 99517413499043) (lf 99517413499043)) (node (lf 9298023808193998979228) (lf 806234503990509600) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 128108608430249) (lf 6493947546356924235790) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 79724190736521) (lf 107214061830190) (lf 79724190736521) (lf 79724190736521)) (node (lf 102266259734690) (lf 8265096193911231774748) (lf 102266259734690) (lf 102266259734690)) (node (lf 127008023044231) (lf 891816092325429308) (lf 127008023044231) (lf 127008023044231)) (node (lf 2007157) (lf 8560027925209495666714) (lf 2007157) (lf 2007157))) (node (node (lf 32437673631771) (lf 109964250480692) (lf 32437673631771) (lf 32437673631771)) (node (lf 106114751783081) (lf 9298167921729048674362) (lf 106114751783081) (lf 106114751783081)) (node (lf 8120967255) (lf 8781280757807751200776) (lf 8120967255) (lf 8120967255)) (node (lf 17249050869) (lf 7305757420083579682852) (lf 17249050869) (lf 17249050869))) (node (node (lf 122606218043535) (lf 864776900026302492) (lf 122606218043535) (lf 122606218043535)) (node (lf 94300641436780481642561560) (lf 806234502648332300) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 8657838161) (lf 5903597691702104670220) (lf 8657838161) (lf 8657838161)) (node (lf 3178761) (lf 9445777909713082318918) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1188972293469052934) (lf 3260753) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 6912548903) (lf 8265105198911463276568) (lf 6912548903) (lf 6912548903)) (node (lf 12819325087) (lf 1112516662047604768) (lf 12819325087) (lf 12819325087)) (node (lf 2064556) (lf 6936714440123032567822) (lf 2064556) (lf 2064556))) (node (node (lf 10109185075051814371347) (lf 878296495538143256) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 1417381) (lf 9372080982320913285148) (lf 1417381) (lf 1417381)) (node (lf 1695939) (lf 1153024870713393212) (lf 1695939) (lf 1695939)) (node (lf 16980549845) (lf 999883785980477466) (lf 16980549845) (lf 16980549845))) (node (node (lf 981886983952621714) (lf 1008913531800387648) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 417827) (lf 9150593983432754987092) (lf 417827) (lf 417827)) (node (lf 16846151899) (lf 7305604282303086018568) (lf 16846151899) (lf 16846151899)) (node (lf 141304358985919) (lf 9445732855025110859812) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 10625612834976808796184) (lf 1008893187614048286) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 12685107355) (lf 1112519959240359948) (lf 12685107355) (lf 12685107355)) (node (lf 1035953273856082082) (lf 8781343810401557757964) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3293455)))) (node (node (node (node (lf 1335429) (lf 3424553) (lf 1335429) (lf 1335429)) (node (lf 8264866511433774596240) (lf 1035930178541109306) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 33538661785629) (lf 999897533097164814) (lf 33538661785629) (lf 33538661785629)) (node (lf 131407277777123) (lf 792710505600253964) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 106507) (lf 3482023) (lf 106507) (lf 106507)) (node (lf 89464347826474012186542088) (lf 7084324429206577840156) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 141300197728417) (lf 1044933530847346724) (lf 141300197728417) (lf 141300197728417)) (node (lf 8657952849) (lf 891790796914212878) (lf 8657952849) (lf 8657952849))) (node (node (lf 954862087519273106) (lf 878300893987373086) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 11879702671) (lf 9150620980841263448104) (lf 11879702671) (lf 11879702671)) (node (lf 16040714383) (lf 127555362160720) (lf 16040714383) (lf 16040714383)) (node (lf 9445854497302812360888) (lf 9445525687243228184608) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12684894365) (lf 1117010368419266646) (lf 12684894365) (lf 12684894365)) (node (lf 417815) (lf 738665109102297096) (lf 417815) (lf 417815)) (node (lf 53332690001951) (lf 8781388844198808289288) (lf 53332690001951) (lf 53332690001951)) (node (lf 8658067553) (lf 8781650074967428808752) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 9463472261) (lf 3522871) (lf 9463472261) (lf 9463472261)) (node (lf 55528088969251) (lf 1144031962760986710) (lf 55528088969251) (lf 55528088969251)) (node (lf 139100906021021) (lf 1112492472388780058) (lf 139100906021021) (lf 139100906021021)) (node (lf 8121032807) (lf 999876089399083020) (lf 8121032807) (lf 8121032807))) (node (node (lf 9961593097067773902854) (lf 3441021) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 128105521225897) (lf 9150422815860589019164) (lf 128105521225897) (lf 128105521225897)) (node (lf 21744091140) (lf 135801497845808) (lf 21744091140) (lf 21744091140)) (node (lf 2056437) (lf 6493974574551758274586) (lf 2056437) (lf 2056437))) (node (node (lf 2214797321) (lf 1144021519011135528) (lf 2214797321) (lf 2214797321)) (node (lf 26941189365801) (lf 9150593961442522431532) (lf 26941189365801) (lf 26941189365801)) (node (lf 6376054807) (lf 1153057309863182440) (lf 6376054807) (lf 6376054807)) (node (lf 2072701) (lf 8560289137286418513952) (lf 2072701) (lf 2072701))) (node (node (lf 52228882882575) (lf 702645114417414168) (lf 52228882882575) (lf 52228882882575)) (node (lf 2023575) (lf 1044933528968298504) (lf 2023575) (lf 2023575)) (node (lf 9371954918371161194702) (lf 8781541966586139164680) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 1157564759124410560) (lf 9445732868219250393148) (lf 1157564759124410560) (lf 1157564759124410560)))) (node (node (node (lf 13355786375) (lf 3162439) (lf 13355786375) (lf 13355786375)) (node (lf 125905692598437) (lf 900818891721572376) (lf 125905692598437) (lf 125905692598437)) (node (lf 4362592287) (lf 792721503333777440) (lf 4362592287) (lf 4362592287)) (node (lf 136904835670185) (lf 8559982882616152113166) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 97316511015049) (lf 13423370384) (lf 97316511015049) (lf 97316511015049)) (node (lf 12483674274) (lf 8265105201110486532124) (lf 12483674274) (lf 12483674274)) (node (lf 8486466157489704943750) (lf 999902477677985843) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8121131061) (lf 792718202181648410) (lf 8121131061) (lf 8121131061))) (node (node (lf 85232590957989897477251082) (lf 1116999922052169780) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 97318390276241) (lf 8265105220901695832128) (lf 97318390276241) (lf 97318390276241)) (node (lf 6510256153) (lf 6051171642093026263048) (lf 6510256153) (lf 6510256153)) (node (lf 17249050813) (lf 8781496945983028166692) (lf 17249050813) (lf 17249050813))) (node (node (lf 8191210140627843104910) (lf 1008892088102420508) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 16711622837) (lf 846775145632071692) (lf 16711622837) (lf 16711622837)) (node (lf 17248821471) (lf 7305550241306580729868) (lf 17248821471) (lf 17248821471)) (node (lf 3293449) (lf 1153043558988234832) (lf 3293449) (lf 3293449)))) (node (node (node (lf 110510650499207) (lf 3277145) (lf 110510650499207) (lf 110510650499207)) (node (lf 11342766215) (lf 6420178592157042720796) (lf 11342766215) (lf 11342766215)) (node (lf 17114325151) (lf 1153009474127421472) (lf 17114325151) (lf 17114325151)) (node (lf 7449960551) (lf 8560027918612425900046) (lf 7449960551) (lf 7449960551))) (node (node (lf 10403111059) (lf 878307490654584856) (lf 10403111059) (lf 10403111059)) (node (lf 103915728511141) (lf 9371720695450234617886) (lf 103915728511141) (lf 103915728511141)) (node (lf 1695823) (lf 135802974240838) (lf 1695823) (lf 1695823)) (node (lf 16443416757) (lf 8560289133987883630618) (lf 16443416757) (lf 16443416757))) (node (node (lf 33537051025421) (lf 1135014321366990912) (lf 33537051025421) (lf 33537051025421)) (node (lf 1466531) (lf 9150621013826612281444) (lf 1466531) (lf 1466531)) (node (lf 15101288661) (lf 8781343808202534502408) (lf 15101288661) (lf 15101288661)) (node (lf 9445881521099734106334) (lf 7305757426680649449520) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 10625756967207516209176) (lf 109962438246440) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 16845856923) (lf 720654009127665678) (lf 16845856923) (lf 16845856923)) (node (lf 7852564517) (lf 7305631306099873546252) (lf 7852564517) (lf 7852564517)) (lf 3195163)))) (node (node (node (node (lf 1597575) (lf 3522863) (lf 1597575) (lf 1597575)) (node (lf 8265006124671490523280) (lf 1008911879311720512) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 95507501207548606221221916) (lf 1071934784022142990) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 128108608413863) (lf 9445525676248111906828) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1206980094170578948) (lf 3252619) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 92919941079177) (lf 7895990175650529263644) (lf 92919941079177) (lf 92919941079177)) (node (lf 141300197630113) (lf 1071955128611618852) (lf 141300197630113) (lf 141300197630113)) (node (lf 8657903665) (lf 9445624756539425865742) (lf 8657903665) (lf 8657903665))) (node (node (lf 2080579607) (lf 1008913529518686238) (lf 2080579607) (lf 2080579607)) (node (lf 105015240155279) (lf 8264979109117012951084) (lf 105015240155279) (lf 105015240155279)) (node (lf 14430150867) (lf 140746078945331) (lf 14430150867) (lf 14430150867)) (node (lf 2056315) (lf 8560136014899087638560) (lf 2056315) (lf 2056315))) (node (node (lf 12684861581) (lf 1135030264486920288) (lf 12684861581) (lf 12684861581)) (node (lf 1564857) (lf 806241099449761800) (lf 1564857) (lf 1564857)) (node (lf 105784551419033653416149022) (lf 792708306576998408) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 8657838145) (lf 9445804919216218685488) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 11074117765) (lf 3309885) (lf 11074117765) (lf 11074117765)) (node (lf 55528894308389) (lf 1035953268285292644) (lf 55528894308389) (lf 55528894308389)) (node (lf 106115557073053) (lf 84670381948954) (lf 106115557073053) (lf 106115557073053)) (node (lf 7047258153) (lf 8560289126291302236172) (lf 7047258153) (lf 7047258153))) (node (node (lf 96217938927759) (lf 3408255) (lf 96217938927759) (lf 96217938927759)) (node (lf 8560118009301034123428) (lf 9298023790048298139676) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1468220762757849094) (lf 1044933531652653104) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 2056439) (lf 8191075029336124031002) (lf 2056439) (lf 2056439))) (node (node (lf 88520954929289) (lf 1116999921515298860) (lf 88520954929289) (lf 88520954929289)) (node (lf 35737416605737) (lf 8264979113515059462196) (lf 35737416605737) (lf 35737416605737)) (node (lf 1108007568553951430) (lf 5239505895649074839560) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1711438235534524476) (lf 9445777888822361391136) (lf 1711438235534524476) (lf 1711438235534524476))) (node (node (lf 105014166282395) (lf 1116976280136253464) (lf 105014166282395) (lf 105014166282395)) (node (lf 3825639465) (lf 1153019920025387016) (lf 3825639465) (lf 3825639465)) (node (lf 9371954918370892693662) (lf 1071931485487497224) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 1157563659344150720) (lf 999907975236288582) (lf 1157563659344150720) (lf 1157563659344150720)))) (node (node (node (lf 13355901063) (lf 3342663) (lf 13355901063) (lf 13355901063)) (node (lf 125906229436549) (lf 7084387477402337886232) (lf 125906229436549) (lf 125906229436549)) (node (lf 4228243487) (lf 1112492472791433248) (lf 4228243487) (lf 4228243487)) (node (lf 1117020816129196200) (lf 6936696425724523053070) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 97317584773261) (lf 125357412974692) (lf 97317584773261) (lf 97317584773261)) (node (lf 33538393350157) (lf 9298167905236374257692) (lf 33538393350157) (lf 33538393350157)) (node (lf 127556839325832) (lf 1044938474622779443) (lf 127556839325832) (lf 127556839325832)) (node (lf 7852564565) (lf 9445525683944693301274) (lf 7852564565) (lf 7852564565))) (node (node (lf 102814874558611) (lf 109964250529850) (lf 102814874558611) (lf 102814874558611)) (node (lf 864788446912544936) (lf 1117010368754810966) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1794139) (lf 639585919246123016) (lf 1794139) (lf 1794139)) (node (lf 2072765) (lf 8781541981979301953572) (lf 2072765) (lf 2072765))) (node (node (lf 18144022470681) (lf 1144000076923781148) (lf 18144022470681) (lf 18144022470681)) (node (lf 12416524441) (lf 98415686582284) (lf 12416524441) (lf 12416524441)) (node (lf 140752589668512) (lf 8781289767206029213708) (lf 140752589668512) (lf 140752589668512)) (node (lf 3244301) (lf 8781695136252470034526) (lf 3244301) (lf 3244301)))) (node (node (node (lf 110510650499205) (lf 3277151) (lf 110510650499205) (lf 110510650499205)) (node (lf 11745419399) (lf 8412426952121298173980) (lf 11745419399) (lf 11745419399)) (node (lf 70922862567473) (lf 806241101328810020) (lf 70922862567473) (lf 70922862567473)) (node (lf 8523735087) (lf 7305703364793423233038) (lf 8523735087) (lf 8523735087))) (node (node (lf 14295441555) (lf 1008913529116033048) (lf 14295441555) (lf 14295441555)) (node (lf 11879686285) (lf 9371954882630858309662) (lf 11879686285) (lf 11879686285)) (node (lf 5436465167) (lf 1044943977214443590) (lf 5436465167) (lf 5436465167)) (node (lf 974951) (lf 7305649331493499338784) (lf 974951) (lf 974951))) (node (node (lf 103914654638235) (lf 123158725681248) (lf 103914654638235) (lf 103914654638235)) (node (lf 11363716799950966136882) (lf 98417297514532) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 14698586269) (lf 6936696422425988169736) (lf 14698586269) (lf 14698586269)) (node (lf 9408965512754617893054) (lf 8781496952580097933360) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 106113677910169) (lf 864785696119324716) (lf 106113677910169) (lf 106113677910169)) (node (lf 35738222026797) (lf 806234502782550030) (lf 35738222026797) (lf 35738222026797)) (node (lf 15369789605) (lf 8781370831999322030092) (lf 15369789605) (lf 15369789605)) (lf 3178785))))) (node (node (node (node (node (lf 90119) (lf 3391779) (lf 90119) (lf 90119)) (node (lf 106113677893777) (lf 109962840899630) (lf 106113677893777) (lf 106113677893777)) (node (lf 68723570860085) (lf 846775145766289422) (lf 68723570860085) (lf 68723570860085)) (node (lf 1892455) (lf 738667310071709708) (lf 1892455) (lf 1892455))) (node (node (lf 110512261243017) (lf 3359079) (lf 110512261243017) (lf 110512261243017)) (node (lf 26940786647049) (lf 7822176177757792567324) (lf 26940786647049) (lf 26940786647049)) (node (lf 96718788228421268288241696) (lf 891811143516471332) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 139654017630382) (lf 9445525677347623534606) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 12147957893) (lf 878304192388087836) (lf 12147957893) (lf 12147957893)) (node (lf 1433647) (lf 963880282695057448) (lf 1433647) (lf 1433647)) (node (lf 6375989263) (lf 1153030364848504883) (lf 6375989263) (lf 6375989263)) (node (lf 2023639) (lf 9445471644047699640352) (lf 2023639) (lf 2023639))) (node (node (lf 10537361549) (lf 139651400097918) (lf 10537361549) (lf 10537361549)) (node (lf 16443154597) (lf 806221308240166920) (lf 16443154597) (lf 16443154597)) (node (lf 138553499271380) (lf 9445453616455050592264) (lf 138553499271380) (lf 138553499271380)) (node (lf 8658083961) (lf 8781541988576371720240) (lf 8658083961) (lf 8658083961)))) (node (node (node (lf 1089541) (lf 3424565) (lf 1089541) (lf 1089541)) (node (lf 11208532131) (lf 116561655496788) (lf 11208532131) (lf 11208532131)) (node (lf 95509714830349899516968988) (lf 806232304564568090) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 9076843046387410583718) (lf 8781496932788888633356) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 95118293082253) (lf 3473785) (lf 95118293082253) (lf 95118293082253)) (node (lf 101716705222821) (lf 9297942725255005323292) (lf 101716705222821) (lf 101716705222821)) (node (lf 9445602264933327044768) (lf 846775148047990832) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1007733) (lf 8560289127390813863950) (lf 1007733) (lf 1007733))) (node (node (lf 14429642899) (lf 878300894658461736) (lf 14429642899) (lf 14429642899)) (node (lf 12819226767) (lf 9371810775139363586092) (lf 12819226767) (lf 12819226767)) (node (lf 696403) (lf 1112519964743286878) (lf 696403) (lf 696403)) (node (lf 17114833147) (lf 8560181050895361425440) (lf 17114833147) (lf 17114833147))) (node (node (lf 52229017165847) (lf 1144039662764933220) (lf 52229017165847) (lf 52229017165847)) (node (lf 1466535) (lf 891811141637423112) (lf 1466535) (lf 1466535)) (node (lf 123710025162911) (lf 846751502105542664) (lf 123710025162911) (lf 123710025162911)) (node (lf 141304358969537) (lf 9445624781828193304636) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 4764803079) (lf 3522881) (lf 4764803079) (lf 4764803079)) (node (lf 88255274414894044026257412) (lf 1144050654458658936) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 9298023808194401697948) (lf 1071941381091909658) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 128108608659625) (lf 9445804899425009385484) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 927837190414786694) (lf 107212988088350) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 11745468579) (lf 1117002669220626460) (lf 11745468579) (lf 11745468579)) (node (lf 127007486189767) (lf 1153019922709741616) (lf 127007486189767) (lf 127007486189767)) (node (lf 1859763) (lf 6936714446720102334490) (lf 1859763) (lf 1859763))) (node (node (lf 828750302635278472) (lf 1116999921649516590) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 97318524526761) (lf 9371954894725486215220) (lf 97318524526761) (lf 97318524526761)) (node (lf 6510272597) (lf 630578719991365640) (lf 6510272597) (lf 6510272597)) (node (lf 16980598973) (lf 8560081973902582349860) (lf 16980598973) (lf 16980598973))) (node (node (lf 87421577519247) (lf 783712106733486108) (lf 87421577519247) (lf 87421577519247)) (node (lf 3825541145) (lf 1112473779751305228) (lf 3825541145) (lf 3825541145)) (node (lf 70925010329681) (lf 9445777875628221857800) (lf 70925010329681) (lf 70925010329681)) (node (lf 3326211) (lf 8781650087062056714310) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1188963496369373188) (lf 3178833) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 8412526040113556504708) (lf 7896161310237346398232) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953575583) (lf 135800424103968) (lf 12953575583) (lf 12953575583)) (node (lf 2064612) (lf 8781370833098833657870) (lf 2064612) (lf 2064612))) (node (node (lf 792721505079378056) (lf 878287699444989976) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 1450157) (lf 9150620974244193681436) (lf 1450157) (lf 1450157)) (node (lf 876623) (lf 1071960077420576828) (lf 876623) (lf 876623)) (node (lf 16712114389) (lf 891797393983979546) (lf 16712114389) (lf 16712114389))) (node (node (lf 981871590655615122) (lf 109964250579008) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1466419) (lf 1117019164847833190) (lf 1466419) (lf 1466419)) (node (lf 2056411) (lf 6051225685288554807304) (lf 2056411) (lf 2056411)) (node (lf 115457138711701987074490430) (lf 1153011673150914596) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 53330676293663) (lf 109961767157790) (lf 53330676293663) (lf 53330676293663)) (node (lf 94905178124558541550665754) (lf 1112516660705427468) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15504023779) (lf 7305604284502109274124) (lf 15504023779) (lf 15504023779)) (lf 3211535)))) (node (node (node (node (lf 9518673074317735018500) (lf 3309861) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 123708011454617) (lf 1116991673299042356) (lf 123708011454617) (lf 123708011454617)) (node (lf 68723839311925) (lf 98415820800014) (lf 68723839311925) (lf 68723839311925)) (node (lf 108203214782563847118798918) (lf 9445471633052583362572) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 7379454317793297612932) (lf 3285391) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 57727649128457) (lf 9150341751067296202780) (lf 57727649128457) (lf 57727649128457)) (node (lf 141300197744817) (lf 135800692539428) (lf 141300197744817) (lf 141300197744817)) (node (lf 8657952873) (lf 8560136005003482988558) (lf 8657952873) (lf 8657952873))) (node (node (lf 14295670917) (lf 963877533110681628) (lf 14295670917) (lf 14295670917)) (node (lf 91277957943850287122137102) (lf 1135017068535447592) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 13893165199) (lf 122057803939920) (lf 13893165199) (lf 13893165199)) (node (lf 141303956283625) (lf 8191147090228696973344) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1319069) (lf 1135023667417153620) (lf 1319069) (lf 1319069)) (node (lf 466983) (lf 693629112828510216) (lf 466983) (lf 466983)) (node (lf 138553499222172) (lf 738665111048454152) (lf 138553499222172) (lf 138553499222172)) (node (lf 8658083905) (lf 1071953475720052784) (lf 8658083905) (lf 8658083905)))) (node (node (node (lf 2483134469) (lf 3408183) (lf 2483134469) (lf 2483134469)) (node (lf 1859747) (lf 136352864796792) (lf 1859747) (lf 1859747)) (node (lf 139101174472891) (lf 806241100657721370) (lf 139101174472891) (lf 139101174472891)) (node (lf 7047274597) (lf 8560181039900245147660) (lf 7047274597) (lf 7047274597))) (node (node (lf 94568470126724) (lf 3375485) (lf 94568470126724) (lf 94568470126724)) (node (lf 128105521160357) (lf 7084387479601361141788) (lf 128105521160357) (lf 128105521160357)) (node (lf 1859779) (lf 1112497971423395888) (lf 1859779) (lf 1859779)) (node (lf 1007667) (lf 9445777878926756741134) (lf 1007667) (lf 1007667))) (node (node (lf 7895918115861830975622) (lf 963877533915988008) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 131404458745999) (lf 1117002670294368300) (lf 131404458745999) (lf 131404458745999)) (node (lf 1761367) (lf 1112519965414375528) (lf 1761367) (lf 1761367)) (node (lf 17114816699) (lf 1044923081460154400) (lf 17114816699) (lf 17114816699))) (node (node (lf 17044242358287) (lf 1135043458626453624) (lf 17044242358287) (lf 17044242358287)) (node (lf 2023615) (lf 135798813491208) (lf 2023615) (lf 2023615)) (node (lf 140202699612319) (lf 9445579717244617195528) (lf 140202699612319) (lf 140202699612319)) (node (lf 141304224555201) (lf 1153024867290447932) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 9597689991) (lf 3227973) (lf 9597689991) (lf 9597689991)) (node (lf 125906229436579) (lf 8264843990133075312664) (lf 125906229436579) (lf 125906229436579)) (node (lf 1564735) (lf 1112479278651703328) (lf 1564735) (lf 1564735)) (node (lf 136904835899593) (lf 6936669404126758780942) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 88520417992845) (lf 107214464483380) (lf 88520417992845) (lf 88520417992845)) (node (lf 11678351522) (lf 8412670146501176623132) (lf 11678351522) (lf 11678351522)) (node (lf 8486466157489772093634) (lf 1112497972228702268) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 8389599349) (lf 8781388854094412939290) (lf 8389599349) (lf 8389599349))) (node (node (lf 50029859676187) (lf 963877534721294388) (lf 50029859676187) (lf 50029859676187)) (node (lf 97318524493969) (lf 9371954898024021098554) (lf 97318524493969) (lf 97318524493969)) (node (lf 6510272537) (lf 9445363544462503018504) (lf 6510272537) (lf 6510272537)) (node (lf 141304224719037) (lf 846766895268331556) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 7010483411371519295630) (lf 109961632940060) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 12953526453) (lf 1112479277309526028) (lf 12953526453) (lf 12953526453)) (node (lf 6510223393) (lf 6051171644292049518604) (lf 6510223393) (lf 6510223393)) (node (lf 3211529) (lf 9445804931310846591046) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1188972293469052932) (lf 3293521) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 6912598055) (lf 9150548914451132366872) (lf 6912598055) (lf 6912598055)) (node (lf 17114325179) (lf 1071944679626792992) (lf 17114325179) (lf 17114325179)) (node (lf 16913301676) (lf 7305649321597894688782) (lf 16913301676) (lf 16913301676))) (node (node (lf 1237139) (lf 878297595049787416) (lf 1237139) (lf 1237139)) (node (lf 12684992653) (lf 8264898036627138740254) (lf 12684992653) (lf 12684992653)) (node (lf 1794255) (lf 1153024867290767420) (lf 1794255) (lf 1794255)) (node (lf 16980549813) (lf 1044919782925271066) (lf 16980549813) (lf 16980549813))) (node (node (lf 1286173) (lf 1026927930309902400) (lf 1286173) (lf 1286173)) (node (lf 417811) (lf 9150593984532266614870) (lf 417811) (lf 417811)) (node (lf 14967070875) (lf 693629114774667272) (lf 14967070875) (lf 14967070875)) (node (lf 141304358887647) (lf 8781695104366632828964) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 10625756950164884652056) (lf 1026907586123563038) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 16845873339) (lf 1153019920293822476) (lf 16845873339) (lf 16845873339)) (node (lf 1876069) (lf 9445426597056309575692) (lf 1876069) (lf 1876069)) (lf 3326223)))) (node (node (node (node (lf 1597573) (lf 3457321) (lf 1597573) (lf 1597573)) (node (lf 8265006124671624773784) (lf 109964048859200) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 68723570810925) (lf 1044913185855266830) (lf 68723570810925) (lf 68723570810925)) (node (lf 128108608643271) (lf 8191147079233580695564) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 122891) (lf 3391859) (lf 122891) (lf 122891)) (node (lf 89464347826477860678582280) (lf 9150359765465805717532) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 106115288670369) (lf 1044925281490239524) (lf 106115288670369) (lf 106115288670369)) (node (lf 8657952817) (lf 8191246159524894654478) (lf 8657952817) (lf 8657952817))) (node (node (lf 954862087250788484) (lf 878307491057238046) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 16040468655) (lf 900815594528817196) (lf 16040468655) (lf 16040468655)) (node (lf 1071978770998018190) (lf 130849266335795) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1153058410315284664) (lf 7305757417884556427296) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 12684861581) (lf 1135024766928781398) (lf 12684861581) (lf 12684861581)) (node (lf 516135) (lf 806234502379896840) (lf 516135) (lf 516135)) (node (lf 69825498701855) (lf 9445471630853560107016) (lf 69825498701855) (lf 69825498701855)) (node (lf 8658067521) (lf 9445732861622180626480) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1122437) (lf 3309881) (lf 1122437) (lf 1122437)) (node (lf 55528894275619) (lf 1117015862554853472) (lf 55528894275619) (lf 55528894275619)) (node (lf 106115557138605) (lf 891797393312735258) (lf 106115557138605) (lf 106115557138605)) (node (lf 7047274537) (lf 1044912086343876620) (lf 7047274537) (lf 7047274537))) (node (node (lf 9961593105863866925062) (lf 3539325) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 128104984289417) (lf 9297996768450533867548) (lf 128104984289417) (lf 128104984289417)) (node (lf 178127595274244) (lf 999895880608145456) (lf 178127595274244) (lf 178127595274244)) (node (lf 2007267) (lf 6936696432321592819738) (lf 2007267) (lf 2007267))) (node (node (lf 3825475609) (lf 878297596391964716) (lf 3825475609) (lf 3825475609)) (node (lf 3288719405) (lf 9371954890327439704108) (lf 3288719405) (lf 3288719405)) (node (lf 122609976631495) (lf 1153052355081388083) (lf 122609976631495) (lf 122609976631495)) (node (lf 1711438235534573684) (lf 8781650066171335786528) (lf 1711438235534573684) (lf 1711438235534573684))) (node (node (lf 86441664369572614550765582) (lf 711652313672171544) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 9076653869361316282518) (lf 1112516660436992008) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 8265145767599913156766) (lf 9445624753240890982408) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 9482770506747171569856) (lf 8781695117560772362300) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 10134610055) (lf 3211591) (lf 10134610055) (lf 10134610055)) (node (lf 125906229469349) (lf 7822230218754297856024) (lf 125906229469349) (lf 125906229469349)) (node (lf 8523358271) (lf 1112485875721568288) (lf 8523358271) (lf 8523358271)) (node (lf 1117020816129425608) (lf 8781343811501069385742) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 97317584773263) (lf 116561319952468) (lf 97317584773263) (lf 97317584773263)) (node (lf 1417261) (lf 9371909845535072895004) (lf 1417261) (lf 1417261)) (node (lf 128106595147913) (lf 999902483382517820) (lf 128106595147913) (lf 128106595147913)) (node (lf 8389566565) (lf 8191147086930162090010) (lf 8389566565) (lf 8389566565))) (node (node (lf 85232590957988797898440714) (lf 1135014320561684532) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 106114751766673) (lf 9298167925027583557696) (lf 106114751766673) (lf 106114751766673)) (node (lf 8120868889) (lf 6493893499862860808200) (lf 8120868889) (lf 8120868889)) (node (lf 2072821) (lf 9445579732637779984420) (lf 2072821) (lf 2072821))) (node (node (lf 8191210140627843072142) (lf 1026906486611935260) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12953526441) (lf 1112492471449255948) (lf 12953526441) (lf 12953526441)) (node (lf 15101321377) (lf 639588118269378572) (lf 15101321377) (lf 15101321377)) (node (lf 3326217) (lf 1071984262045827152) (lf 3326217) (lf 3326217)))) (node (node (node (lf 92919001325703) (lf 3162463) (lf 92919001325703) (lf 92919001325703)) (node (lf 15503532199) (lf 900806797361922076) (lf 15503532199) (lf 15503532199)) (node (lf 1581121) (lf 1153019921635999776) (lf 1581121) (lf 1581121)) (node (lf 8523735147) (lf 8781388847497343172622) (lf 8523735147) (lf 8523735147))) (node (node (lf 14161207443) (lf 109964250251288) (lf 14161207443) (lf 14161207443)) (node (lf 97318390243469) (lf 900818892124225566) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436465223) (lf 999907975236206643) (lf 5436465223) (lf 5436465223)) (node (lf 2023543) (lf 8781650062872800903194) (lf 2023543) (lf 2023543))) (node (node (lf 33537319477261) (lf 1144021520621748288) (lf 33537319477261) (lf 33537319477261)) (node (lf 1466515) (lf 135799215906830) (lf 1466515) (lf 1466515)) (node (lf 16980386011) (lf 9445426594857286320136) (lf 16980386011) (lf 16980386011)) (node (lf 9445881521099734106302) (lf 846773492338098224) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 88521357631633) (lf 1026913083681701928) (lf 88521357631633) (lf 88521357631633)) (node (lf 9224227824150620029082) (lf 806232303759261710) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 13134604255219359170596) (lf 720652911562194956) (lf 13134604255219359170596) (lf 13134604255219359170596)) (lf 3244315)))) (node (node (node (node (lf 1335443) (lf 3178801) (lf 1335443) (lf 1335443)) (node (lf 1335331) (lf 1026926277821235264) (lf 1335331) (lf 1335331)) (node (lf 95509714830349899919687724) (lf 1112519959374577678) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 131407143526599) (lf 7305757406889440149516) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1206988890263601156) (lf 3375481) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 128104447402149) (lf 8264925057125391384604) (lf 128104447402149) (lf 128104447402149)) (node (lf 7121298999747529801888) (lf 1153011673150677028) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 7047094321) (lf 999877188910710798) (lf 7047094321) (lf 7047094321))) (node (node (lf 5838675991) (lf 1116999920575774750) (lf 5838675991) (lf 5838675991)) (node (lf 131404458762415) (lf 9371783753541599313964) (lf 131404458762415) (lf 131404458762415)) (node (lf 14698602707) (lf 140749501890640) (lf 14698602707) (lf 14698602707)) (node (lf 8523849851) (lf 8781496943784004911136) (lf 8523849851) (lf 8523849851))) (node (node (lf 1302559) (lf 1144037463741677664) (lf 1302559) (lf 1302559)) (node (lf 1515687) (lf 846751500763291656) (lf 1515687) (lf 1515687)) (node (lf 105785658228184424664121374) (lf 8191147077034557440008) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 141304359002361) (lf 891816085681651772) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 1351813) (lf 3350935) (lf 1351813) (lf 1351813)) (node (lf 55528894341157) (lf 1117018061578109028) (lf 55528894341157) (lf 55528894341157)) (node (lf 139101174472877) (lf 135800021450778) (lf 139101174472877) (lf 139101174472877)) (node (lf 66527500738601) (lf 8781650055176219508748) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 113810124972175) (lf 3441023) (lf 113810124972175) (lf 113810124972175)) (node (lf 8560081976655523119240) (lf 9371810766343270563868) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1468229558850871302) (lf 1112516663121346608) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 2023651) (lf 8560009910810986151962) (lf 2023651) (lf 2023651))) (node (node (lf 10805780617) (lf 1135014320024813612) (lf 10805780617) (lf 10805780617)) (node (lf 3288703017) (lf 900825490670485556) (lf 3288703017) (lf 3288703017)) (node (lf 1108007568553951382) (lf 5903588682303826657288) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 17249050875) (lf 9445804910420125663264) (lf 17249050875) (lf 17249050875))) (node (node (lf 122606352326811) (lf 1143997877900525592) (lf 122606352326811) (lf 122606352326811)) (node (lf 3825639449) (lf 1153057303420731400) (lf 3825639449) (lf 3825639449)) (node (lf 1843297) (lf 1152996279988125704) (lf 1843297) (lf 1843297)) (node (lf 3162371) (lf 1044943972181082182) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13356032135) (lf 3162443) (lf 13356032135) (lf 13356032135)) (node (lf 6641602578041397330052) (lf 9298023787849274884120) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8523341871) (lf 891800691847618592) (lf 8523341871) (lf 8523341871)) (node (lf 1117020815994978472) (lf 7305631307199385174030) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 97317584773257) (lf 126456924602470) (lf 97317584773257) (lf 97317584773257)) (node (lf 33538124849165) (lf 9371954881531346681884) (lf 33538124849165) (lf 33538124849165)) (node (lf 127556839325832) (lf 1044938479656304700) (lf 127556839325832) (lf 127556839325832)) (node (lf 7852564533) (lf 846761397710192666) (lf 7852564533) (lf 7852564533))) (node (node (lf 120409073885339) (lf 1008913531397734458) (lf 120409073885339) (lf 120409073885339)) (node (lf 797232803100295312) (lf 1117015866312949856) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 8255168603) (lf 8559928836122088685576) (lf 8255168603) (lf 8255168603)) (node (lf 2089087) (lf 9445624768634053771300) (lf 2089087) (lf 2089087))) (node (node (lf 35736342749213) (lf 756691608480841758) (lf 35736342749213) (lf 35736342749213)) (node (lf 16711622825) (lf 135799081926668) (lf 16711622825) (lf 16711622825)) (node (lf 6913040483) (lf 9445372553860781031436) (lf 6913040483) (lf 6913040483)) (node (lf 3260685) (lf 9445777922907221852254) (lf 3260685) (lf 3260685)))) (node (node (node (lf 92919001325701) (lf 3318163) (lf 92919001325701) (lf 92919001325701)) (node (lf 15503581351) (lf 9150296715071022415900) (lf 15503581351) (lf 15503581351)) (node (lf 70922862567457) (lf 1112485875990003748) (lf 70922862567457) (lf 70922862567457)) (node (lf 69826438324271) (lf 792711605111881742) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 12147990675) (lf 1035935126880305176) (lf 12147990675) (lf 12147990675)) (node (lf 103915460010125) (lf 900818892795314216) (lf 103915460010125) (lf 103915460010125)) (node (lf 6375989319) (lf 1112516664597741638) (lf 6375989319) (lf 6375989319)) (node (lf 974935) (lf 738678305187987488) (lf 974935) (lf 974935))) (node (node (lf 10805813403) (lf 125357748936804) (lf 10805813403) (lf 10805813403)) (node (lf 11363716797751741530148) (lf 135801497608240) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 16980336797) (lf 7305631303900850290696) (lf 16980336797) (lf 16980336797)) (node (lf 2105473) (lf 9445579739234849751088) (lf 2105473) (lf 2105473))) (node (node (lf 106113677910161) (lf 109962706681900) (lf 106113677910161) (lf 106113677910161)) (node (lf 35738222026781) (lf 1112479277443743758) (lf 35738222026781) (lf 35738222026781)) (node (lf 16443580645) (lf 9445453618654073847820) (lf 16443580645) (lf 16443580645)) (lf 3211553))))) (node (node (node (node (node (lf 155655) (lf 3457315) (lf 155655) (lf 155655)) (node (lf 123708011454621) (lf 864790094165835828) (lf 123708011454621) (lf 123708011454621)) (node (lf 68723570860061) (lf 1112492471583473678) (lf 68723570860061) (lf 68723570860061)) (node (lf 61029942616135) (lf 8191093036038052151308) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 6198790635083801870468) (lf 3408231) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 57727649128485) (lf 8264898035527627112476) (lf 57727649128485) (lf 57727649128485)) (node (lf 96718788228421268019740704) (lf 90165322604580) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 131407076245678) (lf 7305757407988951777294) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 14295441541) (lf 878307490923020316) (lf 14295441541) (lf 14295441541)) (node (lf 61026184060943) (lf 1026930677478359080) (lf 61026184060943) (lf 61026184060943)) (node (lf 7449731087) (lf 1153030368271532102) (lf 7449731087) (lf 7449731087)) (node (lf 2039929) (lf 6936768493214165762080) (lf 2039929) (lf 2039929))) (node (node (lf 12684861595) (lf 963886881576763476) (lf 12684861595) (lf 12684861595)) (node (lf 9002857885867424759972) (lf 1112466082901360648) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123159933780124) (lf 6493992579054663139336) (lf 123159933780124) (lf 123159933780124)) (node (lf 70927023808609) (lf 9445624775231123537968) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 872488965) (lf 3473717) (lf 872488965) (lf 872488965)) (node (lf 1351843) (lf 117661167124566) (lf 1351843) (lf 1351843)) (node (lf 106115557187765) (lf 1112477079225761818) (lf 106115557187765) (lf 106115557187765)) (node (lf 9076870068535266164902) (lf 9445579719443640451084) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 85771571798148) (lf 3539321) (lf 85771571798148) (lf 85771571798148)) (node (lf 97318121808009) (lf 9371729701549977747484) (lf 97318121808009) (lf 97318121808009)) (node (lf 9445602263833815416992) (lf 1112492473865175088) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 958563) (lf 8781650056275731136526) (lf 958563) (lf 958563))) (node (node (lf 10671546503) (lf 878304193193394216) (lf 10671546503) (lf 10671546503)) (node (lf 16040583343) (lf 1008916279237279788) (lf 16040583343) (lf 16040583343)) (node (lf 958549) (lf 1153043558988234803) (lf 958549) (lf 958549)) (node (lf 16980599003) (lf 8781541979780278698016) (lf 16980599003) (lf 16980599003))) (node (node (lf 34636831121423) (lf 1117019164512288870) (lf 34636831121423) (lf 34636831121423)) (node (lf 1466519) (lf 1112497968739041288) (lf 1466519) (lf 1466519)) (node (lf 123710025097375) (lf 8191201120230085984264) (lf 123710025097375) (lf 123710025097375)) (node (lf 141304358772929) (lf 999902477678149692) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 1543626759) (lf 3547567) (lf 1543626759) (lf 1543626759)) (node (lf 99517145063587) (lf 1144052853481914492) (lf 99517145063587) (lf 99517145063587)) (node (lf 9298023808194401632412) (lf 1153006175592538138) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 136904835915977) (lf 5903651735997144842254) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 927837191354318991) (lf 107213659177000) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 12550791341) (lf 1135017067730141212) (lf 12550791341) (lf 12550791341)) (node (lf 127008023060679) (lf 1153057306105086000) (lf 127008023060679) (lf 127008023060679)) (node (lf 1728691) (lf 738675006653104154) (lf 1728691) (lf 1728691))) (node (node (lf 1269787) (lf 1135014320159031342) (lf 1269787) (lf 1269787)) (node (lf 106114751783085) (lf 8265006138411358617658) (lf 106114751783085) (lf 106114751783085)) (node (lf 8120885333) (lf 8190984947447971807240) (lf 8120885333) (lf 8120885333)) (node (lf 16980598973) (lf 8781442902787499622436) (lf 16980598973) (lf 16980598973))) (node (node (lf 105014032031887) (lf 810733704497758236) (lf 105014032031887) (lf 105014032031887)) (node (lf 8120639529) (lf 806232303625043980) (lf 8120639529) (lf 8120639529)) (node (lf 53332689952801) (lf 9445804897225986129928) (lf 53332689952801) (lf 53332689952801)) (node (lf 3547567) (lf 9445732873716808532038) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1188972292462395396) (lf 3211601) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 8412526040113757855876) (lf 8265096191712208519192) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 17114341567) (lf 999887084515123232) (lf 17114341567) (lf 17114341567)) (node (lf 16913301676) (lf 9445453619753585475598) (lf 16913301676) (lf 16913301676))) (node (node (lf 792721505079361672) (lf 878288798956634136) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 12684992677) (lf 9298275991627431346204) (lf 12684992677) (lf 12684992677)) (node (lf 876635) (lf 1112519962461585468) (lf 876635) (lf 876635)) (node (lf 16712114357) (lf 8560181047596826542106) (lf 16712114357) (lf 16712114357))) (node (node (lf 981886983952629915) (lf 954870336271843392) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 434227) (lf 8265105231896812109908) (lf 434227) (lf 434227)) (node (lf 1794203) (lf 6493947543058389352456) (lf 1794203) (lf 1794203)) (node (lf 141304358985967) (lf 8560289139485441769508) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 35736342732825) (lf 954849992085504030) (lf 35736342732825) (lf 35736342732825)) (node (lf 11585104751532957909018) (lf 1071933684510515212) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15369789603) (lf 693631313797922828) (lf 15369789603) (lf 15369789603)) (lf 3244303)))) (node (node (node (node (lf 1106053) (lf 3375401) (lf 1106053) (lf 1106053)) (node (lf 123708011454609) (lf 864793392700719162) (lf 123708011454609) (lf 123708011454609)) (node (lf 35738221912093) (lf 135799216144398) (lf 35738221912093) (lf 35738221912093)) (node (lf 108203214782563847118798886) (lf 6936768482219049484300) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 7379454317793767399558) (lf 3441009) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 89464347826477860678582308) (lf 9297915703657241051164) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 141300197744801) (lf 999897534573559844) (lf 141300197744801) (lf 141300197744801)) (node (lf 7449944145) (lf 8781496933888400261134) (lf 7449944145) (lf 7449944145))) (node (node (lf 810733705035399300) (lf 1008913529384468508) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 11879702695) (lf 8486529186987256873000) (lf 11879702695) (lf 11879702695)) (node (lf 16040845519) (lf 135804584968272) (lf 16040845519) (lf 16040845519)) (node (lf 141303956185273) (lf 8560081971703559094304) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 103914654638221) (lf 1008923977362178134) (lf 103914654638221) (lf 103914654638221)) (node (lf 516147) (lf 806229004821676040) (lf 516147) (lf 516147)) (node (lf 1826911) (lf 8191093033839028895752) (lf 1826911) (lf 1826911)) (node (lf 8658067577) (lf 1153018270220681264) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 106501) (lf 3424567) (lf 106501) (lf 106501)) (node (lf 1351717) (lf 139651399680126) (lf 1351717) (lf 1351717)) (node (lf 103916399665325) (lf 846761396367941658) (lf 103916399665325) (lf 103916399665325)) (node (lf 66527500755045) (lf 8781541968785162420236) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1171471) (lf 3391869) (lf 1171471) (lf 1171471)) (node (lf 128104447385737) (lf 8264979100320919928860) (lf 128104447385737) (lf 128104447385737)) (node (lf 21744091220) (lf 96762392371248) (lf 21744091220) (lf 21744091220)) (node (lf 111830139851395718072385586) (lf 9445804900524521013262) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1253401) (lf 1116999921246863400) (lf 1253401) (lf 1253401)) (node (lf 8781505959783715618958) (lf 1144024268058640428) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 6376054867) (lf 1153049056546455603) (lf 6376054867) (lf 6376054867)) (node (lf 16846119099) (lf 1071944679627030560) (lf 16846119099) (lf 16846119099))) (node (node (lf 52228882915351) (lf 1144050657881211000) (lf 52228882915351) (lf 52228882915351)) (node (lf 1368215) (lf 999897532694511624) (lf 1368215) (lf 1368215)) (node (lf 140202699579599) (lf 891787498379329544) (lf 140202699579599) (lf 140202699579599)) (node (lf 141303956119745) (lf 8560289152679581302844) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 10134560903) (lf 3293509) (lf 10134560903) (lf 10134560903)) (node (lf 99517413531813) (lf 6641539518842936737816) (lf 99517413531813) (lf 99517413531813)) (node (lf 4362592315) (lf 792721498770374688) (lf 4362592315) (lf 4362592315)) (node (lf 136904835899561) (lf 7305604285601620901902) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 97316511015053) (lf 107214867136570) (lf 97316511015053) (lf 97316511015053)) (node (lf 12483674284) (lf 9150539909450900865052) (lf 12483674284) (lf 12483674284)) (node (lf 7896134315035445444742) (lf 103366106153020) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8121131109) (lf 6936768489915630878746) (lf 8121131109) (lf 8121131109))) (node (node (lf 85231410240267290920763402) (lf 1008913530995081268) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106114751783057) (lf 1008916280579457088) (lf 106114751783057) (lf 106114751783057)) (node (lf 8120885273) (lf 5682236760618164142088) (lf 8120885273) (lf 8120885273)) (node (lf 2105597) (lf 8191201135623248773156) (lf 2105597) (lf 2105597))) (node (node (lf 8191075032088930599054) (lf 954848892573876252) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12416622761) (lf 806241099718197260) (lf 12416622761) (lf 12416622761)) (node (lf 8657838113) (lf 6493893502061884063756) (lf 8657838113) (lf 8657838113)) (node (lf 3227913) (lf 1044957166320730192) (lf 3227913) (lf 3227913)))) (node (node (node (lf 84122371432583) (lf 3342673) (lf 84122371432583) (lf 84122371432583)) (node (lf 11342766243) (lf 9150593950447406153752) (lf 11342766243) (lf 11342766243)) (node (lf 12819226783) (lf 1071955128343183392) (lf 12819226783) (lf 12819226783)) (node (lf 16913301676) (lf 738668409583337486) (lf 16913301676) (lf 16913301676))) (node (node (lf 1269907) (lf 878300893584719896) (lf 1269907) (lf 1269907)) (node (lf 1548461) (lf 7084324430306089467934) (lf 1548461) (lf 1548461)) (node (lf 1794243) (lf 1153057306910392380) (lf 1794243) (lf 1794243)) (node (lf 16443547861) (lf 1071941381092147226) (lf 16443547861) (lf 16443547861))) (node (node (lf 18143888236557) (lf 1035935129564659776) (lf 18143888236557) (lf 18143888236557)) (node (lf 1482931) (lf 9150621006130030886998) (lf 1482931) (lf 1482931)) (node (lf 14698569883) (lf 8191047997842755108872) (lf 14698569883) (lf 14698569883)) (node (lf 141304358887615) (lf 9445777891021384646692) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 10625756967207516225564) (lf 1116979578671136798) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 138001394393243) (lf 1153057303689166860) (lf 138001394393243) (lf 138001394393243)) (node (lf 6778806309) (lf 6051252709085342334988) (lf 6778806309) (lf 6778806309)) (lf 3391763)))) (node (node (node (node (lf 1204359) (lf 3440943) (lf 1204359) (lf 1204359)) (node (lf 8265006124671624773776) (lf 954868683783176256) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 68723570810909) (lf 1044933529370951694) (lf 68723570810909) (lf 68723570810909)) (node (lf 131407277777095) (lf 8560081960708442816524) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 221195) (lf 3473779) (lf 221195) (lf 221195)) (node (lf 89464347826477860678565896) (lf 9371720694350722990108) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 141300197695665) (lf 1112516662316040228) (lf 141300197695665) (lf 141300197695665)) (node (lf 7449747505) (lf 8560181040999756775438) (lf 7449747505) (lf 7449747505))) (node (node (lf 954862087519223940) (lf 109964250300446) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 97318524477583) (lf 8264952087519248678956) (lf 97318524477583) (lf 97318524477583)) (node (lf 184724396580942) (lf 130853897093200) (lf 184724396580942) (lf 184724396580942)) (node (lf 1121531563521933496) (lf 846764696245076000) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1286285) (lf 1144031966183538774) (lf 1286285) (lf 1286285)) (node (lf 93696104730989123072213014) (lf 1112479277041090568) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 69825364418591) (lf 6936768480020026228744) (lf 69825364418591) (lf 69825364418591)) (node (lf 8658034785) (lf 8781695110963702595632) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 11074084997) (lf 3359035) (lf 11074084997) (lf 11074084997)) (node (lf 29140078370853) (lf 1135030261064368224) (lf 29140078370853) (lf 29140078370853)) (node (lf 106115557138589) (lf 84667764465690) (lf 106115557138589) (lf 106115557138589)) (node (lf 66527500754985) (lf 1071933684510752780) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 9961593105864873598986) (lf 3359103) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 128105521160329) (lf 9371783744745506291740) (lf 128105521160329) (lf 128105521160329)) (node (lf 1630279) (lf 999897535378866224) (lf 1630279) (lf 1630279)) (node (lf 2007251) (lf 7305631313796454940698) (lf 2007251) (lf 2007251))) (node (node (lf 10805780631) (lf 878307491996762156) (lf 10805780631) (lf 10805780631)) (node (lf 3288719401) (lf 9372062976718496792620) (lf 3288719401) (lf 3288719401)) (node (lf 118211661586583) (lf 1153052358504087662) (lf 118211661586583) (lf 118211661586583)) (node (lf 14020102025499227619388) (lf 9445732852826087604256) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 88521357615255) (lf 864774701003046936) (lf 88521357615255) (lf 88521357615255)) (node (lf 1515577) (lf 1071931485487259656) (lf 1515577) (lf 1515577)) (node (lf 9371954918371161194654) (lf 999873890375827464) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 1157564759124213952) (lf 9445777904215524180028) (lf 1157564759124213952) (lf 1157564759124213952)))) (node (node (node (lf 11208351879) (lf 3227975) (lf 11208351879) (lf 11208351879)) (node (lf 125905424130181) (lf 7896017195049270280216) (lf 125905424130181) (lf 125905424130181)) (node (lf 4228341791) (lf 846764694902824992) (lf 4228341791) (lf 4228341791)) (node (lf 1117020816129425576) (lf 6051252710184853962766) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 88520417976457) (lf 117660831580246) (lf 88520417976457) (lf 88520417976457)) (node (lf 33538393350181) (lf 8412724189696705167388) (lf 33538393350181) (lf 33538393350181)) (node (lf 15570903238) (lf 999902479355985980) (lf 15570903238) (lf 15570903238)) (node (lf 8389566549) (lf 8560081968405024210970) (lf 8389566549) (lf 8389566549))) (node (node (lf 85232590957989897410068490) (lf 1144021519816441908) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 106114751733905) (lf 9371954901322555981888) (lf 106114751733905) (lf 106114751733905)) (node (lf 8120967193) (lf 6936615357632695353352) (lf 8120967193) (lf 8120967193)) (node (lf 16980549821) (lf 891802891542118436) (lf 16980549821) (lf 16980549821))) (node (node (lf 8191210140077751713934) (lf 1116978479159509020) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953526425) (lf 891811141905858572) (lf 12953526425) (lf 12953526425)) (node (lf 141302345490593) (lf 8190993956846249820172) (lf 141302345490593) (lf 141302345490593)) (node (lf 3178765) (lf 1153049056546455632) (lf 3178765) (lf 3178765)))) (node (node (node (lf 110511187370119) (lf 3211615) (lf 110511187370119) (lf 110511187370119)) (node (lf 11745419427) (lf 7895918118056491204636) (lf 11745419427) (lf 11745419427)) (node (lf 35738356162593) (lf 1153057305031344160) (lf 35738356162593) (lf 35738356162593)) (node (lf 8523735143) (lf 9445471634152094990350) (lf 8523735143) (lf 8523735143))) (node (node (lf 14161240211) (lf 954870333587488792) (lf 14161240211) (lf 14161240211)) (node (lf 11879686309) (lf 8265006123018195828766) (lf 11879686309) (lf 11879686309)) (node (lf 6376005711) (lf 1112511167039520838) (lf 6376005711) (lf 6376005711)) (node (lf 991351) (lf 6493992592248802672672) (lf 991351) (lf 991351))) (node (node (lf 10805813403) (lf 116561655914580) (lf 10805813403) (lf 10805813403)) (node (lf 1482805) (lf 135800423866400) (lf 1482805) (lf 1482805)) (node (lf 15101288605) (lf 6051252706886319079432) (lf 15101288605) (lf 15101288605)) (node (lf 9445881521099733975230) (lf 8191201142220318539824) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 106113677910173) (lf 1035920282936459304) (lf 106113677910173) (lf 106113677910173)) (node (lf 1548349) (lf 1112477078420455438) (lf 1548349) (lf 1548349)) (node (lf 15638241507) (lf 8191075021639542636556) (lf 15638241507) (lf 15638241507)) (lf 3277083)))) (node (node (node (node (lf 1597587) (lf 3309873) (lf 1597587) (lf 1597587)) (node (lf 2617548835) (lf 1116998270368809024) (lf 2617548835) (lf 2617548835)) (node (lf 95509714830349899919687708) (lf 1153019920428040206) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 131407143297191) (lf 846753701128798220) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1206988891270258698) (lf 3408249) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 97318121824393) (lf 8412499009715336232988) (lf 97318121824393) (lf 97318121824393)) (node (lf 9445602264933595545776) (lf 1153019921904435236) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 8657707057) (lf 1044913185855504398) (lf 8657707057) (lf 8657707057))) (node (node (lf 10671562903) (lf 1135014319085289502) (lf 10671562903) (lf 10671562903)) (node (lf 131403519221903) (lf 7896071249239915102252) (lf 131403519221903) (lf 131403519221903)) (node (lf 14430134419) (lf 140754065293392) (lf 14430134419) (lf 14430134419)) (node (lf 8389615675) (lf 9445579730438756728864) (lf 8389615675) (lf 8389615675))) (node (node (lf 18144022454287) (lf 1035953271707844708) (lf 18144022454287) (lf 18144022454287)) (node (lf 1515671) (lf 846775145363636232) (lf 1515671) (lf 1515671)) (node (lf 105785658228184424395685918) (lf 8560081958509419560968) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 141304359002337) (lf 8191246184813662093372) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 1105927) (lf 3375425) (lf 1105927) (lf 1105927)) (node (lf 88253503491431971867082756) (lf 1144039659342381156) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 139101174472861) (lf 999883785980239898) (lf 139101174472861) (lf 139101174472861)) (node (lf 8121032745) (lf 9445732841830971326476) (lf 8121032745) (lf 8121032745))) (node (node (lf 113811198713999) (lf 3473791) (lf 113811198713999) (lf 113811198713999)) (node (lf 8560118005452542083208) (lf 963880281889751068) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1468229559387742214) (lf 1071953475719815216) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 2023603) (lf 8781370839695903424538) (lf 2023603) (lf 2023603))) (node (node (lf 12416458905) (lf 878300895061114926) (lf 12416458905) (lf 12416458905)) (node (lf 4362477613) (lf 8265006135112823734324) (lf 4362477613) (lf 4362477613)) (node (lf 1108003719927611542) (lf 6051162634893771505672) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 17249050875) (lf 7305703376888051138596) (lf 17249050875) (lf 17249050875))) (node (node (lf 88521357582479) (lf 711654512695427100) (lf 88521357582479) (lf 88521357582479)) (node (lf 8120639541) (lf 806222408020246540) (lf 8120639541) (lf 8120639541)) (node (lf 6510338129) (lf 8560289124092278980616) (lf 6510338129) (lf 6510338129)) (node (lf 3195139) (lf 1071965570347958342) (lf 3195139) (lf 3195139)))) (node (node (node (lf 7305658333200028598407) (lf 3195211) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8412526040113757855906) (lf 963880281621315608) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8523341855) (lf 1112497970349654048) (lf 8523341855) (lf 8523341855)) (node (lf 7449960547) (lf 720654011073822734) (lf 7449960547) (lf 7449960547))) (node (node (lf 720655664502898824) (lf 136352529252472) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 11879686309) (lf 9150611967044938924060) (lf 11879686309) (lf 11879686309)) (node (lf 127556839325832) (lf 1044938475629772860) (lf 127556839325832) (lf 127556839325832)) (node (lf 7852433461) (lf 8560136011600552755226) (lf 7852433461) (lf 7852433461))) (node (node (lf 102815008776339) (lf 1035935129162006586) (lf 102815008776339) (lf 102815008776339)) (node (lf 864788446912544912) (lf 1144037464077221984) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6376087579) (lf 8781289765007005958152) (lf 6376087579) (lf 6376087579)) (node (lf 70927023726687) (lf 999889283538616356) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 53328528793629) (lf 774706006990356510) (lf 53328528793629) (lf 53328528793629)) (node (lf 16711622809) (lf 999897532962947084) (lf 16711622809) (lf 16711622809)) (node (lf 7181475939) (lf 5903651734897633214476) (lf 7181475939) (lf 7181475939)) (node (lf 3293453) (lf 9445804944504986124382) (lf 3293453) (lf 3293453)))) (node (node (node (lf 92919001391241) (lf 3342687) (lf 92919001391241) (lf 92919001391241)) (node (lf 15503515783) (lf 9371657643955939688476) (lf 15503515783) (lf 15503515783)) (node (lf 35737953509409) (lf 846766893926080548) (lf 35737953509409) (lf 35737953509409)) (node (lf 69826438291503) (lf 8191147080333092323342) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 14295670931) (lf 1116999920173121560) (lf 14295670931) (lf 14295670931)) (node (lf 12684992677) (lf 9297969753449839362088) (lf 12684992677) (lf 12684992677)) (node (lf 7449731143) (lf 1071965570347876403) (lf 7449731143) (lf 7449731143)) (node (lf 2040055) (lf 8191093047033168429088) (lf 2040055) (lf 2040055))) (node (node (lf 10537361549) (lf 126457260564582) (lf 10537361549) (lf 10537361549)) (node (lf 12685090997) (lf 135802302988339) (lf 12685090997) (lf 12685090997)) (node (lf 16980386005) (lf 720650712538939400) (lf 16980386005) (lf 16980386005)) (node (lf 70927023841401) (lf 891809488611885104) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 123705863954577) (lf 963864887921655852) (lf 123705863954577) (lf 123705863954577)) (node (lf 68723839311931) (lf 792711603165724686) (lf 68723839311931) (lf 68723839311931)) (node (lf 15638241445) (lf 6493992581253686394892) (lf 15638241445) (lf 15638241445)) (lf 3244321))))) (node (node (node (node (node (lf 286727) (lf 3195173) (lf 286727) (lf 286727)) (node (lf 106113677861009) (lf 1008905282241953844) (lf 106113677861009) (lf 106113677861009)) (node (lf 35738221977645) (lf 891790796242968590) (lf 35738221977645) (lf 35738221977645)) (node (lf 61029808365639) (lf 8560027917512914272268) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 7379382255801213173892) (lf 3424615) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 57727112224777) (lf 8412471988117571960860) (lf 57727112224777) (lf 57727112224777)) (node (lf 106115691421857) (lf 98417297195044) (lf 106115691421857) (lf 106115691421857)) (node (lf 139654017433774) (lf 846754800640425998) (lf 139654017433774) (lf 139654017433774))) (node (node (lf 14295670937) (lf 109964250284060) (lf 14295670937) (lf 14295670937)) (node (lf 61026049777679) (lf 1035937876733116456) (lf 61026049777679) (lf 61026049777679)) (node (lf 14966972615) (lf 1153057307581481030) (lf 14966972615) (lf 14966972615)) (node (lf 8658034793) (lf 7305703374689027883040) (lf 8658034793) (lf 8658034793))) (node (node (lf 10805813389) (lf 1008922877850550356) (lf 10805813389) (lf 10805813389)) (node (lf 466995) (lf 639585917299965960) (lf 466995) (lf 466995)) (node (lf 138553499271324) (lf 6936714436824497684488) (lf 138553499271324) (lf 138553499271324)) (node (lf 70927023808577) (lf 999895880608383024) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 2483101701) (lf 3522869) (lf 2483101701) (lf 2483101701)) (node (lf 15235063971) (lf 123158725263456) (lf 15235063971) (lf 15235063971)) (node (lf 106115557187757) (lf 738675004706947098) (lf 106115557187757) (lf 106115557187757)) (node (lf 9076870067985174806694) (lf 891789697402585100) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 94567664820356) (lf 3187075) (lf 94567664820356) (lf 94567664820356)) (node (lf 128104984289445) (lf 900818891990007836) (lf 128104984289445) (lf 128104984289445)) (node (lf 1630403) (lf 891809487940640816) (lf 1630403) (lf 1630403)) (node (lf 958515) (lf 9445732842930482954254) (lf 958515) (lf 958515))) (node (node (lf 14429708439) (lf 878307491728326696) (lf 14429708439) (lf 14429708439)) (node (lf 16040452239) (lf 1026930677746794540) (lf 16040452239) (lf 16040452239)) (node (lf 1745107) (lf 1071984262045827123) (lf 1745107) (lf 1745107)) (node (lf 16980598971) (lf 9445624766435030515744) (lf 16980598971) (lf 16980598971))) (node (node (lf 52229017165839) (lf 1135033563021803622) (lf 52229017165839) (lf 52229017165839)) (node (lf 1564839) (lf 74772159815688) (lf 1564839) (lf 1564839)) (node (lf 140202833862815) (lf 8560136001704948105224) (lf 140202833862815) (lf 140202833862815)) (node (lf 141304224751841) (lf 1044938474622943292) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 4764852231) (lf 3178821) (lf 4764852231) (lf 4764852231)) (node (lf 125905424130211) (lf 7084252369413516525592) (lf 125905424130211) (lf 125905424130211)) (node (lf 9298010295745849426076) (lf 738678303241830432) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 136904835915945) (lf 6051225688587089690638) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 927837191354310790) (lf 107213927612460) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 12550774947) (lf 1144024266984898588) (lf 12550774947) (lf 12550774947)) (node (lf 127007083520135) (lf 891816085010481203) (lf 127007083520135) (lf 127007083520135)) (node (lf 9224480056518695862450) (lf 8191093043734633545754) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 17044376608787) (lf 878307492533633076) (lf 17044376608787) (lf 17044376608787)) (node (lf 97318524526737) (lf 9150593969139103825978) (lf 97318524526737) (lf 97318524526737)) (node (lf 5839167513) (lf 8559919828922833928200) (lf 5839167513) (lf 5839167513)) (node (lf 17249050869) (lf 9445525689442251440164) (lf 17249050869) (lf 17249050869))) (node (node (lf 122606218076303) (lf 837755302262030364) (lf 122606218076303) (lf 122606218076303)) (node (lf 8120639513) (lf 1112477078286237708) (lf 8120639513) (lf 8120639513)) (node (lf 70925010329633) (lf 5682236762817187397644) (lf 70925010329633) (lf 70925010329633)) (node (lf 3383707) (lf 8781695123058330501190) (lf 3383707) (lf 3383707)))) (node (node (node (lf 9740061028098481635332) (lf 3244369) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 3154452519) (lf 9150539907251877609496) (lf 3154452519) (lf 3154452519)) (node (lf 12819325103) (lf 999897534305124384) (lf 12819325103) (lf 12819325103)) (node (lf 1867948) (lf 6493992582353198022670) (lf 1867948) (lf 1867948))) (node (node (lf 1204243) (lf 878294296514854936) (lf 1204243) (lf 1204243)) (node (lf 11611185293) (lf 9372062967922403770396) (lf 11611185293) (lf 11611185293)) (node (lf 1486246157188972554) (lf 1153024867290284083) (lf 1486246157188972554) (lf 1486246157188972554)) (node (lf 16980549861) (lf 8781541976481743814682) (lf 16980549861) (lf 16980549861))) (node (node (lf 981886983818403986) (lf 963877535526600768) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 483379) (lf 9150548947436481200212) (lf 483379) (lf 483379)) (node (lf 14967070931) (lf 6936669400828223897608) (lf 14967070931) (lf 14967070931)) (node (lf 141304358985951) (lf 8781650068370359042084) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 53328528777241) (lf 963857191340261406) (lf 53328528777241) (lf 53328528777241)) (node (lf 12819341499) (lf 1071955127001006092) (lf 12819341499) (lf 12819341499)) (node (lf 15504007331) (lf 8559982881516640485388) (lf 15504007331) (lf 15504007331)) (lf 3260687)))) (node (node (node (node (lf 1204357) (lf 3408169) (lf 1204357) (lf 1204357)) (node (lf 7084274890716363292816) (lf 1008908580776837178) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 68723839311917) (lf 999877188910473230) (lf 68723839311917) (lf 68723839311917)) (node (lf 108203214782563847118569510) (lf 7305703363693911605260) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 7379454317793767399556) (lf 3457393) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 89464347790445215167578120) (lf 9371702679952213475356) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 106115557105825) (lf 1044925280483172388) (lf 106115557105825) (lf 106115557105825)) (node (lf 7449944113) (lf 9445579720543152078862) (lf 7449944113) (lf 7449944113))) (node (node (lf 954848893111255172) (lf 1116999920441557020) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 12819243183) (lf 9150611973642008690728) (lf 12819243183) (lf 12819243183)) (node (lf 14966972559) (lf 127550328799283) (lf 14966972559) (lf 14966972559)) (node (lf 1153058410315284712) (lf 8781442900588476366880) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10805813389) (lf 1035945575126450262) (lf 10805813389) (lf 10805813389)) (node (lf 417831) (lf 1112473779482869768) (lf 417831) (lf 417831)) (node (lf 69825498701911) (lf 8560027915313891016712) (lf 69825498701911) (lf 69825498701911)) (node (lf 70926889590849) (lf 8560289146082511536176) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 303109) (lf 3473719) (lf 303109) (lf 303109)) (node (lf 24741763391523) (lf 1144030863249358932) (lf 24741763391523) (lf 24741763391523)) (node (lf 139100906021045) (lf 846775146571595802) (lf 139100906021045) (lf 139100906021045)) (node (lf 57731273498665) (lf 9445624755439914237964) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 9961448981879698046982) (lf 3416479) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 101716705222793) (lf 8412553052910864777244) (lf 101716705222793) (lf 101716705222793)) (node (lf 21743960068) (lf 98418102501424) (lf 21743960068) (lf 21743960068)) (node (lf 2023669) (lf 6051252716781923729434) (lf 2023669) (lf 2023669))) (node (node (lf 31338296188937) (lf 1135014319756378152) (lf 31338296188937) (lf 31338296188937)) (node (lf 1450033) (lf 8265105209906579554348) (lf 1450033) (lf 1450033)) (node (lf 6376054855) (lf 1153049059969204328) (lf 6376054855) (lf 6376054855)) (node (lf 1144052860663316666) (lf 1153009474127659040) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 52228882915343) (lf 1144052856904466556) (lf 52228882915343) (lf 52228882915343)) (node (lf 2023591) (lf 1044909887320383496) (lf 2023591) (lf 2023591)) (node (lf 122609976598687) (lf 8560181037701221892104) (lf 122609976598687) (lf 122609976598687)) (node (lf 1157564759124410592) (lf 8781650081564498575420) (lf 1157564759124410592) (lf 1157564759124410592)))) (node (node (node (lf 11208302727) (lf 3342661) (lf 11208302727) (lf 11208302727)) (node (lf 95119098552453) (lf 7084360455804573614104) (lf 95119098552453) (lf 95119098552453)) (node (lf 4362592303) (lf 806241101060374560) (lf 4362592303) (lf 4362592303)) (node (lf 128108474212521) (lf 693632413309550606) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 88520417992841) (lf 107215269789760) (lf 88520417992841) (lf 88520417992841)) (node (lf 12483657890) (lf 9298113862040845713436) (lf 12483657890) (lf 12483657890)) (node (lf 8486430125394151096454) (lf 135802303152188) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8121131093) (lf 7305703371390492999706) (lf 8121131093) (lf 8121131093))) (node (node (lf 85232590831888008332066826) (lf 1035935128759353396) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106114751766697) (lf 1144024269400817728) (lf 106114751766697) (lf 106114751766697)) (node (lf 8120967253) (lf 5903597689503081414664) (lf 8120967253) (lf 8120967253)) (node (lf 17249050813) (lf 8560136017098110894116) (lf 17249050813) (lf 17249050813))) (node (node (lf 8191210140627843104918) (lf 963856091828633628) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12416622745) (lf 1112485874379390988) (lf 12416622745) (lf 12416622745)) (node (lf 70925010214945) (lf 6936615359831718608908) (lf 70925010214945) (lf 70925010214945)) (node (lf 3260681) (lf 1071978764487606352) (lf 3260681) (lf 3260681)))) (node (node (node (lf 92918464454791) (lf 3227993) (lf 92918464454791) (lf 92918464454791)) (node (lf 11745435815) (lf 6198817663272125448220) (lf 11745435815) (lf 11745435815)) (node (lf 17114325167) (lf 1112519960582537248) (lf 17114325167) (lf 17114325167)) (node (lf 1957999) (lf 8191093037137563779086) (lf 1957999) (lf 1957999))) (node (node (lf 1728659) (lf 878304192119652376) (lf 1728659) (lf 1728659)) (node (lf 1417357) (lf 8264916051025648255006) (lf 1417357) (lf 1417357)) (node (lf 14631420098) (lf 108863664291910) (lf 14631420098) (lf 14631420098)) (node (lf 16443547829) (lf 1153006175592775706) (lf 16443547829) (lf 16443547829))) (node (node (lf 33537319477275) (lf 1116999922857476160) (lf 33537319477275) (lf 33537319477275)) (node (lf 1532083) (lf 9372063005305799114848) (lf 1532083) (lf 1532083)) (node (lf 16846119067) (lf 8559982879317617229832) (lf 16846119067) (lf 16846119067)) (node (lf 141304358756543) (lf 9445804912619148918820) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 10625756967207516225560) (lf 864783497096069160) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 12819325083) (lf 693632411363393550) (lf 12819325083) (lf 12819325083)) (node (lf 7047258149) (lf 6493974566855176880140) (lf 7047258149) (lf 7047258149)) (lf 3162395)))) (node (node (node (node (lf 1335431) (lf 3457327) (lf 1335431) (lf 1335431)) (node (lf 8265006124671624741008) (lf 963875883037933632) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 68723570745373) (lf 1112516660839645198) (lf 68723570745373) (lf 68723570745373)) (node (lf 131407277777063) (lf 8781442889593360089100) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1155085) (lf 3539315) (lf 1155085) (lf 1155085)) (node (lf 97318121824421) (lf 7822203199355556839452) (lf 97318121824421) (lf 97318121824421)) (node (lf 141300197695649) (lf 1071946878650048548) (lf 141300197695649) (lf 141300197695649)) (node (lf 8657903697) (lf 8781541969884674048014) (lf 8657903697) (lf 8657903697))) (node (node (lf 954862087519273092) (lf 963877533244899358) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 131403519221927) (lf 9371756731943835041836) (lf 131403519221927) (lf 131403519221927)) (node (lf 5839167571) (lf 135805658841168) (lf 5839167571) (lf 5839167571)) (node (lf 1153058410315186360) (lf 8191201133424225517600) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1548445) (lf 1117015865977405536) (lf 1548445) (lf 1548445)) (node (lf 1515699) (lf 792708304630841352) (lf 1515699) (lf 1515699)) (node (lf 105785658228184424664186958) (lf 7305703361494888349704) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 8658034753) (lf 9445777897618454413360) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 1155205) (lf 3277117) (lf 1155205) (lf 1155205)) (node (lf 55528357437477) (lf 1144037460319125600) (lf 55528357437477) (lf 55528357437477)) (node (lf 139101174472885) (lf 98416626106394) (lf 139101174472885) (lf 139101174472885)) (node (lf 8121032805) (lf 1152998479011381260) (lf 8121032805) (lf 8121032805))) (node (node (lf 81605370723245044522893318) (lf 3383707) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 6789194545579406164104) (lf 8265006121918684200988) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1468229559387799623) (lf 1044931877552939056) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 2007219) (lf 720660608143589402) (lf 2007219) (lf 2007219))) (node (node (lf 10268893321) (lf 109964250415148) (lf 10268893321) (lf 10268893321)) (node (lf 4362477615) (lf 9372080991117006307372) (lf 4362477615) (lf 4362477615)) (node (lf 122609976533143) (lf 1153057310265835630) (lf 122609976533143) (lf 122609976533143)) (node (lf 1711438235534573628) (lf 8781695102167609573408) (lf 1711438235534573628) (lf 1711438235534573628))) (node (node (lf 88521357615247) (lf 109961364504600) (lf 88521357615247) (lf 88521357615247)) (node (lf 4362543157) (lf 1071955126732570632) (lf 4362543157) (lf 4362543157)) (node (lf 9371954918371161129118) (lf 1044909887320621064) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 1157564758855778496) (lf 9445804925813288452156) (lf 1157564758855778496) (lf 1157564758855778496)))) (node (node (node (lf 13355835527) (lf 3260743) (lf 13355835527) (lf 13355835527)) (node (lf 125906229502117) (lf 9150395792063801491480) (lf 125906229502117) (lf 125906229502117)) (node (lf 8523341883) (lf 846775146974248992) (lf 8523341883) (lf 8523341883)) (node (lf 1049465172316979368) (lf 6493974567954688507918) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 97316510998665) (lf 123158389719136) (lf 97316510998665) (lf 97316510998665)) (node (lf 26941055082509) (lf 9150593952646429409308) (lf 26941055082509) (lf 26941055082509)) (node (lf 13490503816) (lf 1112511166368432188) (lf 13490503816) (lf 13490503816)) (node (lf 8389566517) (lf 8781442897289941483546) (lf 8389566517) (lf 8389566517))) (node (node (lf 102815008792731) (lf 878307492936286266) (lf 102815008792731) (lf 102815008792731)) (node (lf 7084346957107568115856) (lf 1008923977697722454) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 1549304248956272664) (lf 7305550239107557474312) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 16980549821) (lf 8560181053094384680996) (lf 16980549821) (lf 16980549821))) (node (node (lf 1318945) (lf 1134992877669023772) (lf 1318945) (lf 1318945)) (node (lf 16711688377) (lf 1112497969007476748) (lf 16711688377) (lf 16711688377)) (node (lf 17248821409) (lf 8559928838321111941132) (lf 17248821409) (lf 17248821409)) (node (lf 3195149) (lf 1153052355081388112) (lf 3195149) (lf 3195149)))) (node (node (node (lf 92918464454789) (lf 3244383) (lf 92918464454789) (lf 92918464454789)) (node (lf 15503515811) (lf 8264852999531353325596) (lf 15503515811) (lf 15503515811)) (node (lf 35738221944865) (lf 792723697793630244) (lf 35738221944865) (lf 35738221944865)) (node (lf 7449927727) (lf 6936768483318561112078) (lf 7449927727) (lf 7449927727))) (node (node (lf 12147957907) (lf 963877532842246168) (lf 12147957907) (lf 12147957907)) (node (lf 12685025453) (lf 963880282023968798) (lf 12685025453) (lf 12685025453)) (node (lf 7449747535) (lf 1044943972181000243) (lf 7449747535) (lf 7449747535)) (node (lf 1040503) (lf 6936714450018637217824) (lf 1040503) (lf 1040503))) (node (node (lf 88521223397517) (lf 117661167542358) (lf 88521223397517) (lf 88521223397517)) (node (lf 93091568025198314593337380) (lf 135800692301860) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16980336853) (lf 6493974564656153624584) (lf 16980336853) (lf 16980336853)) (node (lf 9445881518900173848766) (lf 8560136023695180660784) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 88521357598865) (lf 1116985076229275688) (lf 88521357598865) (lf 88521357598865)) (node (lf 35738222026805) (lf 738668407637180430) (lf 35738222026805) (lf 35738222026805)) (node (lf 128108474425509) (lf 8560009903114404757516) (lf 128108474425509) (lf 128108474425509)) (lf 3359007)))) (node (node (node (node (lf 1597603) (lf 3375413) (lf 1597603) (lf 1597603)) (node (lf 6644080675) (lf 1135012668878323776) (lf 6644080675) (lf 6644080675)) (node (lf 95509714830349899919622172) (lf 1153057303823384590) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 9076870068535266394310) (lf 8191201122429109239820) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 9887652997285959254020) (lf 3424633) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 128104984289447) (lf 8486285986010308657180) (lf 128104984289447) (lf 128104984289447)) (node (lf 9445602264933595545760) (lf 1153057305299779620) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1657395038999347280) (lf 1071934784022380558) (lf 1657395038999347280) (lf 1657395038999347280))) (node (node (lf 14429659287) (lf 1144021518340046878) (lf 14429659287) (lf 14429659287)) (node (lf 11745419407) (lf 8265006130714777223212) (lf 11745419407) (lf 11745419407)) (node (lf 8043744303020015894674) (lf 1071978764487606323) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8523833451) (lf 891800692518862880) (lf 8523833451) (lf 8523833451))) (node (node (lf 52229017165851) (lf 1117018065000661092) (lf 52229017165851) (lf 52229017165851)) (node (lf 2023609) (lf 1112492471180820488) (lf 2023609) (lf 2023609)) (node (lf 123710025162959) (lf 8781442887394336833544) (lf 123710025162959) (lf 123710025162959)) (node (lf 141304359002305) (lf 8560181066288524214332) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 1006706695) (lf 3408193) (lf 1006706695) (lf 1006706695)) (node (lf 88255274378863047984037892) (lf 1117019161089736806) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 139100905971885) (lf 1044919782925033498) (lf 139100905971885) (lf 139100905971885)) (node (lf 136904835916005) (lf 8781695091172493295628) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 783713206245908614) (lf 107212585435160) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 8560118009301034123400) (lf 1008916278163537948) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 12027736550504854511622) (lf 1071955129416925232) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 2056371) (lf 9445453626350655242266) (lf 2056371) (lf 2056371))) (node (node (lf 12416393353) (lf 878307492130979886) (lf 12416393353) (lf 12416393353)) (node (lf 4362477609) (lf 1144024268595511348) (lf 4362477609) (lf 4362477609)) (node (lf 1108007568553853078) (lf 6493884492663606050824) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 141304224768189) (lf 792723699739787300) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 105014166282383) (lf 756690508969213980) (lf 105014166282383) (lf 105014166282383)) (node (lf 4362543145) (lf 1112467182681440268) (lf 4362543145) (lf 4362543145)) (node (lf 8657838175) (lf 8781650052977196253192) (lf 8657838175) (lf 8657838175)) (node (lf 3227907) (lf 1153030364848586822) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1122313) (lf 3244363) (lf 1122313) (lf 1122313)) (node (lf 8412490009117514285188) (lf 1008916277895102488) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12953575611) (lf 87966299349024) (lf 12953575611) (lf 12953575611)) (node (lf 8255299691) (lf 8191075022739054264334) (lf 8255299691) (lf 8255299691))) (node (node (lf 792713258540826760) (lf 138551552508028) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 12685025453) (lf 9298185919634883772444) (lf 12685025453) (lf 12685025453)) (node (lf 15570903176) (lf 1112516663926652988) (lf 15570903176) (lf 15570903176)) (node (lf 16980582645) (lf 8781496940485470027802) (lf 16980582645) (lf 16980582645))) (node (node (lf 120409073901723) (lf 1116999922454822970) (lf 120409073901723) (lf 120409073901723)) (node (lf 864788446912512144) (lf 1035953272043389028) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 1827035) (lf 9445372551661757775880) (lf 1827035) (lf 1827035)) (node (lf 115457138711704186634747966) (lf 1044925280483409956) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 35736342749209) (lf 810734804009386014) (lf 35736342749209) (lf 35736342749209)) (node (lf 1531963) (lf 1112511163147206668) (lf 1531963) (lf 1531963)) (node (lf 6778806307) (lf 6051225687487578062860) (lf 6778806307) (lf 6778806307)) (node (lf 3326221) (lf 9445804950002544263272) (lf 3326221) (lf 3326221)))) (node (node (node (lf 110511187435657) (lf 3391845) (lf 110511187435657) (lf 110511187435657)) (node (lf 1384489) (lf 6420223628153316507676) (lf 1384489) (lf 1384489)) (node (lf 70922862469153) (lf 846775147242684452) (lf 70922862469153) (lf 70922862469153)) (node (lf 140203773452463) (lf 8560081961807954444302) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 12147990681) (lf 1135014318682636312) (lf 12147990681) (lf 12147990681)) (node (lf 11611185293) (lf 900822191330246696) (lf 11611185293) (lf 11611185293)) (node (lf 5302181903) (lf 1071965574978715718) (lf 5302181903) (lf 5302181903)) (node (lf 2089207) (lf 8560027928508030550048) (lf 2089207) (lf 2089207))) (node (node (lf 12684861595) (lf 136352865214584) (lf 12684861595) (lf 12684861595)) (node (lf 12416622757) (lf 135802974158899) (lf 12416622757) (lf 12416622757)) (node (lf 15101239453) (lf 8560009900915381501960) (lf 15101239453) (lf 15101239453)) (node (lf 8658083965) (lf 8191246178216592326704) (lf 8658083965) (lf 8658083965))) (node (node (lf 123708011454623) (lf 1035922481959714860) (lf 123708011454623) (lf 123708011454623)) (node (lf 33539064504365) (lf 806241099852414990) (lf 33539064504365) (lf 33539064504365)) (node (lf 16443547813) (lf 6936714439023520940044) (lf 16443547813) (lf 16443547813)) (lf 3277089))))))
set_option maxRecDepth 524288 in
private def p36765 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xeca12ec26500220972194c0550652030a8b9c1c3076545c62b086c6a2df00b4817516d8fae22a43fd916b8b824432884d10909f613f47e75169856a0eca895d16902e644aa8b4cdf302e23ada418c395108a20c23f8c8a90fe1459e00d8112a2cb196c32c85e30c4d1c2e38587b8a2c7149c36351598ad6071c8ac51618f96457e45487d6a2bb12a4277515b804a44c27fac36f1fe945660b180150181455e0db90e0a2ab1ca43ba515386460eca8a8c04b229f00cc042514d8eda0cac343514b8f96018a894c5870b0a1c9c3749128a287118c8a181d287e70dbc23483f2a293010c012913ea28f0c9c7f9514586de0fca8a1c39d093514f6381853ca2830dd4089513f8fae22a489ec7cb227704c40315139844a0b3a443c8a1110d44de10a821107aa127289ac37f04b544ce0bd90e0a2630a2c80a512f806e05f40768114a25b005c12f510b864e442a895c16f1bc944a6293911b0d8d439e19390e6a24f17340f65125826201a2891c19f0b8204c40f550dd838e43723e6c5210b1101ae44c87cd00d301ac0008068a1eb1f5c23b817321e944861d4849aa23f170458f5043823a410a87ac8a90ff643d288eca4f0806296288dc4ab09dd44661158020a21f157c8875117809603240615115864e1a1a852c55f2149444e064903ea22321b4400c83b100142163819084a21f06542c3510d88ee07b2885c2d1002e031a884d1071f7a14047dc510789ee13d47e15105832a43aa2b4c56909dd440e0c58584a20308ac16850ff8ed61a1a875c03921d543f625586c6a1f7157c27750f985ce415a87bc225059143d62e0813103e143ce112825aa1e30f5424d50ef8276021a41bc88b106d1f7e41d87dea1db1484087812d00c543ae17380aaa1d31d9434347ff91161ffa873c2d1003e13ba86dc0cb21b6003406050e58abe1dac2e885b6a1c70c9c82b50e181da415286fc04b019e030286ec0ed0ad6058a86dc0cb031e029286cc0250135435e38186ff0b61435607390d3844a0082868c6150d09433e154808aa19b064410c50cb81a6432618e80c2a18f0094032416587d205923fac88b0fe91d2e11282d08e7f1cfc3a586c6a18b089412f50c3891a125c1d950c186e60dc401050bf850608f285ec327018d42ee19380c2903b21ec40e50b9838216ca85bc00f015542d685982a1076542ce15a813f011542c60de81bf076542be1348fe08b730f640a145b58b7213ac2da50ad824614ea414c6ff08d620a23bac6ff0ee942ae38d86f70efe19e43af50a980c61f863f088a70f91429e1ce839903a942962e9858690c3218427350a3805a145425790a19092219284fc02d213b026c84dc51521331f7c41d886ca12f0f440864a6d8dfa29b283ac8990f9922d683a88b4a0271bf48095063a0c60de284ac3dd20250f8e1b3814907c5424e41e9091916e22d2847c55d035e053a846c3a90945422e10184a0a103420404d484991522122844c7ef0fa9421e0169083013129b63288a6ca10b146429e5083895e42063ef883b109d41fe42a88990fc941f643988a710c5210e42188451165208e4508822906b22dc41a507b84e6188a83cc5f50d8d41860e88378a00f1bf41ed9060904f11bc342480d851a0e54803880c8f8b1f14413437986ca0de283bc6ff0e461dc283ac8b71135204e4488812a0e7210444fc8a1113d41c67a18f4f05b2381a837c8131122228a0e8c821113907360e683a903a141b63eb88a90ff541ae3e28842a0d3119425150678dfa1b941e88710a0cb178c3115063907e2086457882090531cac3ba47c78f8e20a41ca481191422042441c8b71105418636f8710911f2244447505f8d7e0eca82ec36f0dfe1cac363438586da0e1282dc71d07c30d9c1f050598e461dca82bc225059541562b28162a0a71bf43708a66a0a30e54803883c94d31bf453444a58e0209dc2f38620894312941cc84a0a09f06ec826c0ed02c5412e3d284650ee941261ec82bea08f061c822c0370149410e1ea81f90285125624a848b0765410617f8039014d212e44c884aa07f00dc81ec19501491c5e1eb8716899f129c267503b8dfa29b61ed871694d70bcc053430b8dee116c3b1830b117a205e4488816858309cc31242bb85760e6c1604a6787b61c52532ca6514ce29ac2a18a6ca0730f7438b4a6987ba1c52532ca6314d215145324a638a92153c531503784f6178c31050358dc21c3a819c0c101860224043812708da0f647fb503186261a12817c09b0f831f643e0884b096140b61e5849ea057009c1438064a05308ac363502785de199a812c13b0219408e01784b104864086426880b90f6202a80fc5670d8d4076023901b860a404280cc56b09dd3fe60158ff90137024404d5017805e0a0c80ac04300c9404e36f8712a023024c059500f805e0a142f7823ea01b0c44061500b85660222804c3d50945224e457889290a3229c4285007916e20a2802c2a50111400e02380b2a0030ab40444fff8faa3ff645387e09ff704e41d947ef914e1fba7fcc23f0fb2202644c88089fef1c0413983b29feb11ac39583f29fe714440634255848e09540104ff187aa081c0a14fef8dfe19fc7f6c27b0c4d2c46315863916213fae13986209fd318ac2ed85f29fcf047c29d429f85620a7c1d94b6d8df21bec5b64fe580b213427f1c3b707ee12027f0c5db0c19) (ReplayFast.packedGroup 6 0x421c82a8edaa4b31f8c3f2915f109241d4911d22321b1495e0d780b0a4ab0b4c333525385d2199a928c0d52079493e17182b306b5493625d84b90c06492e2978fa50a1a1a12924c29d0109491e3a386c6a48b1d34331524384fe0acc11f85ef1f4d490617a918ea47f00fc03248618ab2157c43085011f4948f6398866283e7030c0f980c6a47711ac3958778a0f317ec83c5239a45e12c291bc5e30c4120b62f9886f105948d68b884eea467030402983b2901320243ec809ea463146429d501b8a0a406a917c5eb0ccd48b61458065237b452c257518f806a036c152835b231e0d8418b91bd1ff705047fd522b909e1f7c04c52298972489c257521d8bde4872913c851108d48962f784b0a44700b48bb9221846e12c290fc5eb096148762588605108e214425d521b8bfa199a90cc5050c0a484290bc303237548562339144a427166443c885682b7056c2b6856f20520b3a908c0471b460a1c86384bb241f21443e4520d855a0212905c76b0b61482639683f2a40f0ecc902c121024a0082901cffd0161480600a8086a3ff185426550198a1a40628fec7bb0f9201928fdc051004147e6013828300c947de8a584b0a3eb14bc3e48851097147ce8c38084a03700fc80d51f1855245422fbc2270bed47be24c80db042d47b631c8064a3d705d482651e9861e0eca8f3c0db05660d7a25fc6030a5612fa8f2c2230041478e18191b0a3c312641af51df8a42043a8eec17521c9476e00882caa3b304e414e51af807646ba8ebc6050975474e01a91d2a3ab09fc03251d3854a02128e8d04d1db546662449198a39f009404c51cd89e213fc2818f9b1f4a18548e5c76b0d01453e09d914ea393015c85e51c7805a12ba8e2d1c305660d7c046830309a602dc0238f9aa1a3142486851c39b46470601f80b0a37f036c10791bda33202128d5c135027a0eca8acc6170ca917de2fb86110bd1455e069831d0a2203128a6c03f00c544a601f9010a22b142c02b90baa21314ac25c51078a16015c06350e581da043a85ac047216714bc25c4895835e2254857c0050161423e8708edaa10f066c0a281af1fea3e942e9855f0a1a16da819c615099d0a7614e82af07653f8e02384b89fc3142c02b80c094c700fc3ea88b79ffa4042457c051094e46aa406c025101922b61b79128915300cc85a48a7809640ca450c091210d2266288914c912f00cc8594895812a423a448c6f9215d222e2aa8a628e131be47f0460f8df2183a305c6f90c15183637c860c87cb0d9c1f246f58dea1c223b0c6f70ec11d8e37b87628ebf1bdc3af4155812a05520a6c0950299054e04a815282a302540a8414f812a053a05ac09301690dde1b2837686f70d941bd40af812602ba05bc093016d02c604980b0910311347f140998122026204ec0910139027e048809e90ff05d48ab487b908a4422439c511222921c62879158908b13cc883483b8a1a439240cc8451031200e45088028f8720ec3e147eb90761faa415c8a91055002e454800a900f22a4403422191220882437c89111011ef645787bc81d322bc074485f915e22b242ec8af10fd1fde45b87f6879321ec1e4483990f620e242dc88b10e11efe44c87be90ab2264437483391322152402c8a710091eee45387ba905f229c43946ad912e1ab2416c8950d59139e42f84e690572174273480590b6139a1e4c83307910e564178394900720b41ca47ed90560e52110c80504411ef6401822081d31fb4074400b8f7a002a3e1c7c300151efe3df800a8f771eec005500389fe024c80150958dfa4252855c45b215541ee380907aa15b147485650598dfe4162832c70120c9412e37f904aa0731bf481c50358dfa40d238bc6fd0e2d299e37e8a66a06f1c0481b42c18e020b02268c4a709a1132e25384ca9fcb129c7f247718dfe1dc23bcc6ff0ef11dce37f87728a3f12a428f47158dfa1c52388c6fd0e211c3e37e870e8eef1bfc3bb47138dfa1c4a311c7010c453fb63808fec8c4f1c04313461f8e02187a7f5c7011fd5188638086208c4b1c0431244cd894e13322f4c4ab0bd13f9e3818fe68a731c0c29c45418e06150229dc7030a7514fe381853e8653144419451bb85d2415a829c64d20a52db637a8b6ca37314842c251b781a646d602b850b201921e64458878a367006c1638166a3630b7482b51af876604f41bf810ca29721243e547d781361f5c454914aa35b142427751718ac645c28d5c03521a546a62f28020a33f034c09d9151055e0a74858919f041d469e2758584a34b0c541d951a385ba0c4482b50b98a5614bc7d2850f0abe174c85c51a18a220c7434250c98a2243228cfd0b101a612241a483b300a602fa8cec5d70932036c8cdc18b027608628c1c13b230546662499186a32f08948cac03b04bd02ce02380930f961f8c429806300ca02c405984b902361164133880ca3271c9c167519181261f2c3f18063016204b40cd8210a30f01348c3518f89120c6c1af518d8c06195a8c5c0d9031e0b840545189806a0a94862518181aa46028c3c04f0765292e0c5813b1495460e8c1810e901b431c03183c310194616286855f0ba616ca8c1c015010946060c7917f806202928bec54700c51f4e41d87d2a2f705ec82a408f85660236046800d011d45e618982caa2ef010c8635175808644ea449c3950d5a224c41542658556)) (q (ReplayFast.packedGroup 6 0x400c1818305249a3ea28e2c02d09a63e6c01a85fd242e0ab480187e322be026c16990c4a37f42e405784d31f3613fc70e802d0316333466780db05664b740198085002a043408785210de212bc1c288470732124c7fe91bf0336471296ec2b3006a17f48e982f5225942e6057813b2171490e29792bea17302bc85c80cf0096490c96dc033010d42e6057813b21714b3618682caa17338747d392cd1ee649dc85c8f4aa5b3140c0d780b4a5af03b40868245004142e67438e1d259a42e490b802d20061f8c96ad15f10924b4e04d92d189624b3e169922ea17342e47cd52cda48602bc0c580db011a0a9401992cd010e005408686f1021d0fce39383f2a59b036c0468087055e00541c2810ca597070428790dea593033c28883292162437a963c0cf00964b1628890baa587118424e87ab0cc54b062eb8586a33f062c6668ccf233d432e28890caa57f13f430284b6a57b03b445752439c3a3e9c9218f7324ee3d2c85c84d4a4ef00b416b92b6a173129c70e802d015e062c6668ccf006a04ec85c8509257a14842949277095d4af628484a7021e044400d838309de45c430d85f90bd149de42787df013649dc2fc9234a5771f8c95cd15f013542e67d390b91ee54ade8409224a56b043408786f107094ace09d91d2a55b212490f5243815e036c70e802d1f4e135402880330276474c0428f4b0bde12c4426880b24863ea417192aca4873d2c01692b32486086c1719178a5670b4c92a86690dce45e4958c22b0c014abe3a68668a55b19a43a6868b1f554aae25d8303254f180c34252938276021289bc56509dd42e63478fa8815f38746d180af217244da948d2931db542e69538f7321724a447a5818b022d4a46253850b252142e69538f73004a33346678f9b24ba3d2c2fe92a91f5242e4948929d895649aa85cc4fd008642e425c885310ae21fc42488791db612bc290929ca5531444947c5fd251d4a9e8db8ccf199a49c47d480251f36010c27e90b90972214c952c849254712c4950c5eb23854a760c584eb0a1e16147d285bb0bae15742cb875d1f5549f619382d0a26f3e9c05791371b4638740c5929d1ee6045c93e8f4aa53f13bc2b28edaa53b034c94e850b00ae3f8406184cf099a432c0e081bd062a1884360853aa53b368c7d380251f36010c8d18f4b244a211c428921d1f5214448ab831d03821a147d2860309f612ea90ec4fd2439492e8328684a45b15bc1f88166a3870b8c33350878fa609fc8bb40af9c3a3a1c6d19087245a02bc8e1924a80c31f84030524b9e963dcc1418e1d094e00fc86387c91ffa406c92592578abe15947d28edb0cdb140c92b40afa45a421c74391371c3a19b406f866d015e368a336c5fd05ea0a9c336865b04ba1d4c3a6929b87a21c4a94cc0ef0a3d48b670e8e871f4e48b494c8f4aa4b3037c15d89f0a45b368c89b8fa7210e3a1c01f8e1d004a062c92c8f7301be48b41459217140627c4290826f20920afc1e68110a533368c944c03f250149666d1802524b2497a92dc01b04bd4966253803f199a333c2f585ff0bf212c48b888471ffa465e8cb924ba35a3ea28cbc5052213485c80850879c3a3a1c6d18f9b2212421c7b9919724ba3d2a90cd25b22ed465e7cd8da3007e17f490b91972005421e7cd92851e9613fc6d1803f031633346679259210e400c0588fa90606066c94482e3059a006c008822b0cce19a439390550bf61b1c8a2852707320e1408a51099f36387474391371b463e9c8848f7301be456c14589f10f920aec7fe9211a42e400a884cda31f3613fc01f91091e960a1c90c921122ee3ea430187c91ffa214480184b90606492a884cda31f3613fc01f8025199a333c17a925f0cd217ac2ff85f90e8212c48b886c7108e149c077851f10a2442294bc4bb252b41fc80151bda37a018a89bce1d1b46062c26b84a7226e142c8db8f73022e4a447a5529381da434a08bc02505ae0a0c86c87dd0fb2202c83a884b218e01a42578007025a148411e83750223045c0078110a52321fc946528f8bee49aa946c2e92376089427782cf0646158c8a2528b85d2097a8e6c5630aca451289bcda31d0e00fc70e84d709be470c7b980df015e3d2c16b828308df43648b090c6815f3dcc01f818b0bfa485c8cb901b015e40447d4819b09e2140c30a86810d0a3e948e6846f0ba644da8cbc0250fc61f948af907501360194169827f232d470e6d1803f004a02440c58ccd199e4a147a591c324aa43643ea87d91ffa41d4425806500c612c4257812d046214843dd80e7021e00449448fa90a1218542f4926aa51314148949287860649e617182caa387368c01f84a7004a02440c58ccd199e17ac2fd85f5096245c4423884f1ffa1f4c3ef8065013608bc3dd80e709de49e427891c2a50b17f492f528385a6026a940c025050e48948a590c6a4ff1d04363527d8d1e49bc7d4527b836e031a93cc19b094e3334667905522e23b6c27781af0a0e3e9293bc2d30cd615dc277527585ea4312939d161013549c60699157063a0ca40df81bd21620a7c249835ea4df0c9c8dd526d910a21742f9526b8cc649a63a9915d8e8245c48ae86c6a4cf06dc8f552658076097c00d810ea4c7496c8ad5261a4aa436292fc2f50ccd497616b901724b7458486c508789fe368c02192590162066c801830303160b8c8bc82cd0036) (q (ReplayFast.packedGroup 6 0x5ac0b68edb0aca413407681c7038607140b391f1115a13542ec93118bfa49128f8c035009613a405d802104460ecc09f91f0a61f3d2c70e802d01321f6442584b10bd6292401a84d5055a4a2e112928aa61b13849468e86a1ab292401a84e11d0e012c0578f1509d2143c7d290d525f9454e18f9152a617151c0f551a588da4692802c03500960344802500d81a240326d1c18101da059a524ce1d1b4600940578f1509c23a1c524816b02da3b6c2b2904d038e3e9498092ed1f354a4628584ee949338745248f4b015e3c546d19291004a13847438ccd199e02643ec9075109645d489d84b1244a3e6c01e85eb1f4e142c26793098c2649aa983c0af1e2a066c0e381eb0b823e92982d2ff22e9292670e8da3004a02bc78a84e11d0e29240b5816d1db61594076904d0076071c7d293011f36129c02b90d2a60345d402191f589f647d2524d291015e3c546d181311c3a00942708e871142026429087d9007641d48ba8f9b26023b6c2b2818101da4134524811503864bd2948c0af1e2a38742708e8709ae129c285929102da4a7a948ce1d252202bc78a8da309c23a1c26b80570a1604c401288a1013214843ec87db20ea1ffc03482831ee60c44063819b03d616ec2e685c11f563e943a6855f0b054bfe3e5915f239d4a462708e871e964bfc7cd84a700ae00ec9489301815e3c5470e8da3007613847438057094e04c4012816d01321f6483a884b00d212c486985eb04fe38746d180af1e2a05b401d81310036097c13080f701f626c416e80e4a5ff12d426b424b8496008297ec19f0aba053a97cc47306b1475e27e91d6a2e707148b952ed8a16495e25384eea27f00fc89f51d1802e09828cbc5211141205e40b830889c302bc78a8e1d015a333466791d11f36129c270816b02da3b6c0769197007a00fc6d18033245b0084847c56501da059c82a84692606129c8475197815e13840b58e1d1e2a05b476d8565005a47447cd84a725fe4bb489d8da300a238740578f1509c200b4056816b02da3b6c2b280ed20aa4c0c0b3846923a23e6c25392ff25da44ec6d18033199a333c010908f89de48b411585070d8e074c29385350a3d13868e88f9b094e465c70e802d01321f543ec8ffd0fde212c8479257007a001425892f909c1495e253925725fe02c28d6c4a723594be62f593011f4e40cc97c52e58f923ff4973508f815e3c540ce92e5211d43960c090e4a5d7016c1d952e78a06069c05851d19c3a4b9c27f804725d602bc78a802d25e63b6c2b28ccd199e12c425785eb0a4216243a9874123a21f9441984b9097614ac30180ed25f94bae9758846a5f33ea418291c31ee54a76286929d20314bce02384ff033a05b4974c0b11ffe0262973c0af1e2a13fc02392e6a32f02bc78a8e1d199a333c97c84a725e6465c01e8005007e368c2698fa725d205b476d80ed006600842b2930301da129c277922d0456130436385270a3d4c0e3a985290b114c062f792171e954ba601680990faa1f647fe87ef109612c42f78f4b242e423c270c0b509c21414281814f25d1423e0578f15033606748475197805a4bcc25380af1e2a33346679197013205b476d856501da41340cd92ff01621f8c42484af096214842f585890ea61d0427784c109864bf628f92fca5ff13c42775197815e3c543ea87d91ffa41d442584b1232e3d2c2f78fa709a644ec6d152f3815e3c540b5802d01321f543ec8ffd0fde41d442584b125fe3d2c2f78fa709a64bca97fc16b015e3c548cb800503023b6c0ce814f09c2485c05a5197894e495c8cb52f99c3a02bc78a8ccd199e3e6c27f804725f200b48e887e30fca457c4248833013212bc25884b9097605b429085eb0a56180c76d856501da162428f87530e824bf696186c6a5f74a6436352f99f36011c27f8e1d015e3c54973c16b005a4b9a97bc28720294bd61e78142a5e7368c978c13122994bbe3e08098a5db1f24975cffd23a302bc78a92570162066c0ce91d0a5cf02643ea8ffd25ce02c2974cedb1f4a40647d452e7833a4b960c08edaa5c70b2c167826f25c3119c19650338a1240ca926c0cb208d02be0c580af249a4b7e01b80aaa5bb0b2c00880aa814b00c406a80a4a49b0bbc057520d85de02aa85cc7e100c902be057813b2171467e16b809aa17302bc8cf90b91d0e012c06792daa17342e4057818b241a0ad4156924d002a003495a524d815e00cc70e90b9233e023c7b9802d241a0ab47a582d701361f547fe87dd10160ad413f818b249a3e6c25392dd0a52149c1c2810d01da03ac76d92df099a13bc2af853aa5bf14242838fa91f4a0c1496c52dd9e96062c0888375070a08f43a9800724ae1622926ce1d015e42e48cf808f1ee600b490682ad1e960b5c04d87d510a23ff427f804724994b0e11585e8a41b02bc85c919f011e3dcc70e802d031648347a582d701361f64425803301160054087810d0a421bc425983850bd60f4432d529b8dca4a6a906c0350bfa485c045801700a200b412f8f9b05a646fe95d9002811f036c047519f815e04ec05791bf1d0e033c02590b903163334667919f241a0ad4150864f216202fc10792c30421483605791bf1d0e033c8a851c5806a48328cfc0af237e467c74351bf9c3a02bc85c91c51ee604ec8df51c589a63e6c02384ff005a47147a582d701361f547fe8851249b) (ReplayFast.packedGroup 6 0xecc26784d100f2048c08653ab805a420425753a98c02135401986c327394e9e27593a58e021bfc34053a3804e48fa9d0c03b02194e7e00a92b4a72f13b41d2805d2181440627587a30d012dae29785bd16ad2da6322871496cf3ff48014b6585a244041b8917094cb19fc3d7488b842613ac2bb87490f521e7c340939714ca222c5b2854b0a8e2da25b2cb670aa22daa445c553111615345b2530780760444087836d260d4e768c3808aa7374e6c31c863d16c14e6e584863716094e662978e12a72f1c042b0855f0a760e948b8861b0a71442e109935f22154e5601f9203a4061f529c9c19b0b6542be857814ea39307048e453918d3a3d0a84cd09926e54e3e3ec915f1096219425785150a4216ec2c5538d808e12ea9c5c5bd0a294dde8af8ffd26ee02629c4c125023a021a430c03110c14e1e3ae859aa70b0bbc16753838a22437a9c0c4fb0a5e4c329bfc13b006612242478493256a461c0759248a6fb009401f91290162431c031845902320cc4133880ca6f704fc1be810ca6f316f4851524981b649223f4c7dd0fd2026c9bbc00101614dd602184b8a6e700b404c5371810e022408e829ca6df03b49b6c3e902cd445e2889116a6d71ac43894a678ca2299a825c7230b42412a9b4c021218209d41d947258e4a13ba9b3c45b0ebd0cae19581bf01894d96269805120654d8e0c78584a6c31edc3da86df14cd4d7e22f9144a6bb081421a849ea6b7015c28580c2a6b31c6c3af44838dd61c9c8a2839908ce46ec1c2445188a2120a9abc7230ee94d5606c80a8a6a7157c28684eea6a30b7411285650ac6415c167830f22893c5678a88b08ef311c43bc4a6b807229aa9a7c8131049387670e904c90bb0a3442e85f2842f034c0e08216a69b3fa442ec85d101d4d2e37a907309014d2601b819501554d1e99c8514a6674ccc28a520b8a1a482a9a2d2030f91413e0ba904ea6871bf432a53418f7e1f6299fc50f0382030299ed15f267a219428a533d80861f543ec885120ea12e42a58062a67712641b0533789f24cdc28a53398fd621b299bc8631ffa470299ac19d01614cce3e9886ca6631d342c1532f89f24cba95cc4f3004a4ae4998524b9066219a194c31d0a220ca49258666a663010c3e58853097618cc8bb532f89e613d427b8f131f423dc47428f9d22af07048ab481b9ffa206a867c13f219d4cb62e88586a0434084258532b9ffa43b2994c56b03a54c9e42484aea27b00a489e532389d602ec8264fa58dde3e92983c0eb076502be98380af263f00dc906484d850608fe258884d109e202c3e9823f000e019298dc5eb0e6219aa98bc72722893b6e0178edaa60f0654057529fa04208fa8d2c27f06b507260e480c0a1db011c27f80b0a01b00a487684ae9f53129c28384ee9f4f1fac9734fa584ae0e127cdc30501693dce1568260914f142c02884cf114e13327a5c3bd0de93c5640882929db74894810900e9d0f1f0c42784b088d71cac23587729c3b11a40b34ccf90be1cd2666c543097129260ce91c093fb0b84055486181ae138617080a6815f02bc78a8ccd199e38742708e871492012c4fe84a70a1600cc430816b02da3b6c076802120aa071c0e181c51f363dcc8d284cd099e14ec13b8527076604fc087486189c23a1c4fe850b094e4a7c2708e871492012c4fe850b1c3a40347b991a5099a14ac7a5802b015e3c5404c87d5105e1f7c2538091260e3e9c8198fa909de15642af88611f4a138c2e0819f0b314c1e2708e8713fa142c70e900d1ee649dc7a551a59c3a27f47a58a4909a649dc7d349fd9c3a3d2c0158a4909c23a1c0578f15199a333c983816b02da3b6c076856520aa059c0e381c3038a27f47cd8f7305ae22b42ec874d013616243ec8521109612ba7cdc04b01a2469414e931693fb3e6c5248e1d015e3c54983816b02da3b6c076803309c23a1c82a81c71f4a14bc0e1853f0aca3d2c0258ccd199e13a405d8021045246cc98d8f7305ae27f2983d31f1f364c8c0768e1d1e9600ac04c87db0ffe292401984e11d0e15940c08163260e04b48ef88a0a6473b6c7a58e1d005602643ec884b244a3e9c3ea882f09c23a1c6668ccf096217ac9918fa909fa4c940578f150ab2157c7d2819f0b8214bc2cc5325a23649aa991c3270d0a4c86308926aa63f1384743850f1f4a13ac7cd931f1db6060482681c3017614fc29789cea63f1384743850f1f4a13c470e8f4b005602bc78a80990faa1fbc42892fd000a42ca98ec7ef25f94c6e02580d1062202fc0e181c5053a4c661d99317827e4542946c1270a7d40362708e871492012c8065169854245a2869c0d10622493a7a5ca491e96434c95e928ca62b142c989c4a721f54a3686984e11d0e142c7a584a725194c3e18c80bea61b05b42ae819f0b3221d443b87f11066053c00284b8a34b03048d280c2a3e3147c36350d58f82027a869cf4b23e243540768f9b149200d42708e8700964c340b59055038e070c7d2853f0a5e25dc869530d81da138474385650302415448389cb017613ba86acf4b23e2387401680af1e2a3b6c0b680990fb2212c25885eb114214843ea87ef21aa292401a9255261e4c3400f890701fe234403e8260a61f13847438a49006a012c045930f02260934122893700414c3e2708e87003a4a328f8cf4b149213847438e1d015e3c546668ccf261e)))) (q (q (ReplayFast.packedGroup 6 0x15c01054318b0e161427787570e8a149c87e542f82fa411287cc30321f14ece28193b285f700e417d80aaa85b173c55b50db8a1e070486d542b8066022a867c035219d50a60288088a3b7011c8eb435781b600cc09d8085007a40440588303033646641ab820f05a605ac04e41a185c2476a022c045034202c29a2d34500c5509e81c8a2aa25b00348965425802e129426752f7804e4bdaa11c4fd27cd508601a9274a83f0144267541d8bc6187aa0dc7071455019e9078066a02b010c80a920f23ad433624790cca83306e41075417830645faa0ac0f1036a058aa09c38104b550460c484910891503e14c822304b5503607581370225502e15280db06c14fa617e93e8a81317fc2fc86c6a80f031c0fe80c2a80b069c44c540387d20b329c9c4ff27254f0e2e58131278550062ff85f922e14ffe1749138a7fb4ff41cc830f08ce0ae417482cea7fb0a7419653fb8cbe20b29fcd35327ef455427753f58bfa4fce17f8666a557011c7fe8851255640428edc0cd0622476c05353f1860202a27d3d0b5008e3e9c42c5213808614bc90984b8a7df05cc04f53ed805212ba9f5c5c90a294e4e4288ffd008e3f8c058852b27254fa611283e9059d4f9e02184baa7a711fc9e951b982d646e29f2c1270a754f8e2fe8664a7c3032c9efc1c11fc14cc68448098a5d7157c2e8933080b3016497553dd912a1f529edc17111294f660b88ab6a7af006c0088112a2cf00ec8b38262a7ab089413152f180524bc29e9c5cd03e121a63ff88690a294f4623181cf073a127a9e7c4f50a29446601f84f9223247029e6c16d26e54f2e02b850b099947fe28491fea7930f5424f53c7823e14f29e2c3a90732050a888d11103dd108e11b82390845273e4ea89cd0a8a273a9e1c03f09f24ccc03153c1801a4742082c03f02094efe4ea854f13a14ef62e590a2a77713cc9dcc5cb0a294ede27f8fe2a76b13e428a406b80d61f629d9c1af23814ec617380a6a75b0b6c04f5399831e02a29cbc19702214bbe2d3877788e21dda853c19901553b969d68b090c622c1a5b2c2f50cd1226601f934500c91f5e593863716551ece27a938a858f0b1c0a9474986de0db4853470ba732383a085c7490e15041601287d680ef1d3403b40f9805247dc7a5407781f201dc24887b880ef042c07c810500ee158c2b287b30f72123492293a70dda22645b24c119d2a06bc7724899864246aa085c0f900ee162c10087b8820b1adc1b792450bd6042c193830300ee04b42b2855f113230446058d0b186e00a401f81049823304427c803f202244663f290751e953046608802909ea16f4854c4b1214214527a5c02900c5226635b836f02160c9c18180770aca157c44c49f3805a026a44cc13b175a2e245d48b8d09ea06bc2de93470169185e27c9010864b13e410ac03f2152404209ac63d13e5041603187e125b103e603b85610aca157c27684eb0dfa0f747a5824f031604ec09a87151fce08542c5810501f20084192861700ba47fc32586628c2f0c9c44c8b6506de0eca192c4eb0c2e0c8434242158dfa13ac3d4879b10e61a1c340832106260c94885861503aa4e5c9d88214a2170c8419283b2a20306443a8858aa14f0644248875108853fce17486009e971d243718b5b8316162a03bc18b00ed22563f78ffd0a0622525abc4f927151ece7fa935f0f6529962f58576911717d48b84577805a4bba091c1230041093e1b8822b22e1042e1278b6480ef158c2b284eb00ee0c9c127810b22161d34331920914c22d92085c07705da042a222c61b09a10b1e3fa87db013d093e27587010dfe1a22085c3270ac2159427582cb059a005c1b8822b01863fcc0fd92090ea211242c586f122e2417437e87b280ef15944458077049e482424887510892042c222424f80ee157c2b2888b214e0b3c00d8011044a111495a40778aee157c2b2888b00ee093c7a5874916b6162a127c55f0aca222c2bb8077214e00441278a5f05a207541908313074a0ec415c874d0cc617d4530917080ef429c276920908d2109c16382e505be075410c83ad024a048415b8077004115de44585650abe13b45ab8a650aee11a4163920503a915de5328b5711163d2c3a485770b153d2e2b2855f09da4ecc0ea83b1024a04845b282c3004115de4458b5714ca15dc5adcb5b0dc61ee25adc5650abe13b424681d507620494090802105862d94530866294cb2d5c44585650abe13ac2229209059e0b3400b837104560c940ea83b1024e45c43a4858b0dc629947f287b903f6021426b8a5c888b15942af84ed09221d4422484450b160db4378846903aa0ec40928121223245c25abd2451116157c2b2801114be07541d883a514c245c42fa8b568217042c2c54b578abe222c2b2801114be07541d883a514c245c42f184eb024e3d2c3428313276208648808a5d00661362530c7490dda162a52fc46d08d20b4252eca5d16ae297c2a48a6096af15342a58b5a94bb2d5c52e855516b14ece1d5846d16c94ec6019803701bd4ea693b8e48816f011c27f80b69e97186c7f2488b9116162c294888b042615942b1849126be12642468497042219a417782e9274e2d9419093a891671b447a547c58f8a22ca9d7c89f11194eb631e863316c54ea606f93a70cc64ea42fa917106e600cc95a53a981be0e1427582b92752014430086c30bc6) (ReplayFast.packedGroup 6 0x1ef62f580411b5617bc8c48f528bc33e8c9b29480828f01046d5803301ae38940eb8ced19d2051c432915f109200b404c91c702d605b42908ee10aca03b48268589260616143a085d90b4a168c88d91f0828f051c7bd85e11f6e13dc9dc45e1808236aca3c8e8f09f24ee406b8e2510ca15ce424915f005a4b4a0a3c14710ca172c110c6951f6e01046d5869b0a2a3ed427993651f45051e06b8e25005a01046d58ced19d2457c42480992876026c8e384b102d605b47a982d30a4217ac77091bb044a1594076825f209a043c039808300fa4e2206bd03f008236ac0648e8f015e13e406a8f1d0b9614540a38ee1008236ac06a8f1d01923a3c0ce80af09f2035c7bd803110c63ff405880b5008e0c147d18fb7094e48349a9816b112a3ec20a3c17d008236ac018920c8083051c712804104423c72273d17d0971051e0a38faa836300fc8c84147828e219442493ed0a4200a48af809902d615cc2c285651dc2051c432884927da00a48af809902d614842b9858b09ce3e8c25384b10bd6026c169886720ea218c4178ffd008233b467485590abe3ec427a81b10b7a3a3c02b875322e21784034827f046e3d4c12e92650076089c356c0f7004117860a2852102d604b42a385530222166494d848302922d1a2b9c14710ca21242738fa3094e00a425885eb22be026c16988631ffa010478e85d31f6206c4747850b0cd6155e2b984ee89cf00a40a38865109212c42f593ed0a42457c04d82d3013205ac43390750086488c8bb8f4b1ea609fc0969264828f052c0a3803f1d1e010c7d1850b007a010478e81c1267e031c0698f7b0d2a0c9c7db41478052051c2738e8f09f214542ab87d920ea212c7a5855127d9155e2f592550135139e0208f1d09ce13c427a84f309ee3ec47d191c91f6d139e0a385eb09ce148492a93aa89cf010478e822f831614542dd85850abe16f47d841ab8a424eaa0a3c14702971ecc7d8414781f200a4258884f0fa601941e187df013604b42bb816b1096211c0208f1d19da33a46738ceb0ba6157c8278ee1028e3a3c28781c10422034c7bd869505160b5c7db8fb5251e3d4a0a3c7df01363ff404884f9225202c422c82670356052c0a387ed09ce1f0c11785e10f7914c627a9482808302bc01493c302623a3c02085571e9645d4298850b1f45155e02080af0b961f3a020c0411c4a02bc01493c31d1e172c2588577109605ac0b688671dc2145486e84f51f6114c609880af0b96017c2ab84df0f9e01a413f85eb00863e8c01e8ced19d21ab442a93090caa134438285308d5b17ac05780411c4a00a46768ce90fb21ab23e7c5eb015e0104712802919da33a43e5907522be1ab643380990a2a05b427a84f71dc23ec494e8fb68aaf17ac0218fa3007a02bc2e58131099a14ac3568fb50c7201a43e7885b0c6e155a356c0431f4600f405785cb026240cc7db84f70a2a219c83a885500d2155c13f87050cb514c629585568a2f13bc23ac4a921f901060208faa851300fc972913a8083172c014948f0a2a2194431886710923ff483a93ed0a420a247708a4900823a3c7d8850f0abe45d492b8fa285134d240ca803701da1594897810f0b121bac1e782e707090106a478515291640fc432884927da00a425886d910da2004433907510c620bc7fe8ce719d629242ae819f1d1e20ac2cc859b019a177428b871f1ef61ab4098913b0a6201a40f78041051211d4418548f89e213d42798fb126263e8aa46c03d2019522e433907510ca212401b809500063b840be80ed20191c3e371870ea1f343e48015489a5561f22a43c4f3004a4cf404d51a586064692a42c56b209d4e562af85d30a1a4e4a9aac04321654a7e42890b28443411c065818704423a3a904c847109e3ff43e99011066a01922efc2cd018e057e0af9208872b4a7c2584221814a36ac17793548363140c01f80b10362404422c858d272a3b8478e802919ce33ac4328867109241d4258806500c60f0c133839504ce066c0498ce722f6039c00585df04620882a41c5c50a294e560568fb1272a51fe28180b0a6ab43ac7a9935528fe3deaa40c69b1f6951fe1418029007e01943e5884925a200a4141803f00ca1f2c424915f21b23894a3ec2ef247151ee28c8538a8f3012c06890c8a8ef07e49e441d1a8c20744459547581da05828f2c4a700b64792859c4fb216551ce18991b0a8e31b4ca37c71d0e691b6e36d8378a8db09ac33b8708a8d71b3431d9451878a1bd222bc45728a151a609381d4a0b720d482d534b877e18f436887972695299e3718a66a8cf1b2c31e86f4a8cb099c14654638dae0de2a30c6d106ed517e1e5945d8dd60e12a2dc7a907ae404aa2cc71b0ec14e5674781af1f61424e27c9395239d11468498450a8af4d0404d54558bd6148425954538ea2161a97fc025007e4bfc03254518e42164c3b043d18dca0f42a27c463093d0f461e88714a89b0f443728384a55713fc9554837906e1f6aa25c74f0cd151263ac8668a88f129c25493c691af235c01054458f36404a9c4c46d010e02249c4813f04de0ecaa21c6e314d1510683f91d690fb1fac43e543f8872128288bc327222d429e17590a685f7066417d543d830602aaa1dc02b233d4db62b2936c8eaf1d5c36350b9a172406aa1cc56502cb06140b2543787020972a1ac3e902c14dbe0bf936ea867)) (q (ReplayFast.packedGroup 6 0x326c20e802d18862ddc152803523760894a39830304be1f3428287bf007a2df495e8c350d1a30fa78ed0a109612df69ff822506c630cc5bf83f1281212a407a80208f7f024c1b583690f7e1f948084b779886107405683631b5632046138b7701da2df26d5c1b519e748bc4544c43836a1074016809306d60da402384ff0f761efc62187d50fca05ac04d900301620b6c181819b21c246ec6134ce7806a22bc11293ff01ea097c1f89408998f17bc4544c9b85c61fca632c02d01260dac1b48ba1190200fc16d94568fe706d43f9921b0cd2199c3a685eb18ca22a46424c65836a10744548c271902326c2b291ad1e392e6e2698627253619525bec051006606042538565004236ac84748a9805a0b6c454809a8fe700b4049836b06d2011c3dd87d5250600b4049836b06d2011c3dd8847005a48e20dac41d185a15940da8cd90fe632845be8cc7235a1a3c3e64b7d8fe632840da8cd9005a024c1b58369008e1efc93b87e5242231f20dac7f319422df401f81b517352df6016809306d60da43dd8c650faa4a0a0dac41d185a15945be80ad06c600f40238cc7094e134c2778507030203b40198897209a22bc0b381b5256a11a465ec11d03a53196016809306d60da43dd87d5233e199c2fe8c7c8fe70b8c33386690bd61d34673841d185a159401687f3198e46b43e68691015d1fce049836b06d232f220ec02d01260dac1b3836918ca10740b5817119e6334428181af0aba05543f987f50f7e1f6c3f3803f173600cc09d80af01364b6416983030596006c0878d258a424de2679c41d02e205ac632855f0ba642942c2874d0a42339c0578ce989f21724851441d98ca0dac1b393730faa1fbc44a81530ab210747a58d09235a1f348cb8ce90bae1a446924ce9a6e61f541b583670fde054c2ac9102883b0dac1b393730faa1fbc0a98559029a066c44a87dd1072024c621803f008e31941b28cc7174233cc2e9813b0316084c2c384730e621072481c5d306ce43ec2db8ff50316240a632c36b06ce3154632819d26e642240a64c6598ca317a62ac16d02e23152632cce906d60d9c9b987d50fde22540a6819d18ca316c7a5c50726253c7634887cc9dc315940bd85869d1f2194743c5cb276938963ac87c29a3f1d643354ce986d200b4049836b008e002c42987bb10c6211c27f84af199a4ed265ec0471d0d325e8cf82d711531f744058cec836b00cca4281750276438404581b9036a00cc076802104da22a464b81d290ab0b6442a4243805a0da41b285ef05b6090a64bc03301da08bc09d817501b6022c08683cd25ae0ae23dec033045e04ec0ba87bd23325062635c03302764772621c36b06d200b49a09372904f209c34047cd8f9a344a5f2c5e30c863faa5dac0ed28691f366748be509f21f343ea884710c62ed46218c97279a31aa64bcbb51886062c5c0937302e233848e385210eb2162a5dac565277231ac827938b1a3d2e062dd85148fd3174c2c247cd8fde1fa465e84f919d22f94049836b06ce0da401687bb007a00fc5da8c9702d61f34621816d02e231ac67080db0276123c866820f0ba6066c68f855d02a91f360b58b8106c615946d58c6b02e6172c67090a30eb21f326d5c0ed02ce41342348033027650549244c9799d22f94016809306d60da43dd803f176a13e404c915f10ca36ac62181810a2a325c9c74dab8fde1fa465e836b06ce22540a68d1f0336067463580db031604ec2e982109a6700eca094cfd8d2e34ca676c36906ca00ac1214c978b921d3469947e999d22f943f4836906ca33b464b802b05ae467c3ee880b245e090a676cced0d36349a676c7e9243533ae8e391b926e533a63f49348968f060487047e98fd20b8c65e47e985de0b4c5f287e9176a2d1c3ee90d8968f0094169880b19d2216e1b48365217d1fa65f287e905da33823f4cd1309f20b4c42d87dd0fd202740cd817302e231ac8998c4290b70b4c42d8cfd168e00ac674c2e9192d2d1e023809306d60da4a2b4a4986d20d94015823c90b70144169883910aa31ac405836906ca00b41748c97047a403c13f8d2709a604eca15485586ce0d940b9847708311fb60218f4a8f9f13cc9f347c38aca06142c447bd8f7a021c8ec80888f7b013c0268ffb053a02322f0c3e705990d5e2f78576845f00cc8774221808e13fca20901c829700d415682250bfa097a020c0411f55051e1ee871281af06fc8b440418f7a1f8c0a38f1d01ae38940208dab19da33a4016822101b6052c747822f26e6026c0b582d306ae3ed43468fb7231e0c4c9bf835c86af13e40208dab01ae38946768ce905660d5a0a5c1471e3a01046d580db0f7a2194025933f029508be06b8e250fb2212c8e38521028e3c743de886509f208ba110cf7b0bc21f547bd86951f6e051c78e80411b5608849638e8e84431ef443286951f6e088442987e3028e3c740208dab09f21a6c7da93651f46011c9ca8fe3016216447d845e18f7a035c71286951f6e1f8c0208dab28763d4c93791bb1d1e0c0c80185e08f7b035c71281471e3a457c42487bd1ef650ec7a980411b5600d406b8e2519da33a401693730962026c0b585eb05a646ec11282cf04be098c335848308ce0aa414c8565282a0eca3dec84922be051c78e80d71c4a01046d580db005a4dcc8e384b1013605ac29082d30f7a3ed415980332305) (q (ReplayFast.packedGroup 6 0x4e3a1c7c24105a600b404d87dd10720ba46238c5f071d0d8e1208ba706c60b8c454436384820b4c016809b0fba20e45d3836706ca2dfc65083630aca31dc398842118aa05cc610436384820b4c016809b0fba0d949d5852122be219441c836718ee1cc43a0875308420d8c0b585150b761612650c2e3195931de12082d3005a026c3ee880b05d231dc62f8cec96ff0b8c650436386c613c427984ef094e2dfc23a4c7785c631da62fc5eb0cc5303e19f8a489813317c41b80ae980f0cfc20c4ba785da090612081b5180e2ff4a248c0105b22e9c016809b0fba20e46048c290cd130265fe82d9005a302404d915f10ca1f64425809702f61594a428c35181e037c5c384f5118e4fb428a84ef0a4216ec8d34c35835631aa5d3c241036a301c5fe8bf1106e51246004837805a20da163c36b06ce00b40578ba705b24b2c684887f186a05c42ae82c69ea708944814d0385520212670c82f0b2d31f63029422901300b416b8809201d311e63e8855188d32ce2b2936e980f090401686670bd651246038cad015e0b648174c07a892301c33385eb048232cc4544c458096033c1174c078cce09040169449180e17ac1208c4519670e3c01684b1109e1f7c04d869505b233848718c7c988b17ac6508d03189930a616c836706ca1cc43a68421083605c423c8c4492070b3c90a82ca91530dac1b3802d194222a4614817101321f543f7814d02a6066c2ac855d1966143c48148a9828a15944544c07995a02bc41b8c5e96e7071c5a348a9a4ce30a241bc2d910aa20dc04d478f80760e049ea4241836a0904a248c010f1e2e1c5b9836b06c60da401680910cce17ac25885771152211c0b5817302e22fdc3dd8bf117de00ec021856501da2d1ca0a8c07037306e48f291ae9e2b143c0e080c49b57004c00f825a9a5b1bbc1c24d27a16248ca092c31d0a224684864868706b60d74062812508e20f4c7fb4d198bb2161a689c7012685343e1e5944e99ef18548d0424184820c44165822b2346177e33386010dce19a2120c3110596005c1668241017e0d6c1ae8463056233dc334872726be06dc3a6849e8483468c18880d30482177c6238c7d02e630b691785768bbf0c4416580172346034c12085df003e199c2f588a90aee05ac62a84ef264630b2120c2cd2806199c2f58d1306b209fc1208d0e9a2710ac3344d0f988e309c0b68576848300b41b48365048133f616793ff256133ce3ac8191214909068108240982704dc8a8478f836a33f46048cfd036a33cc5fb9285182651246008d0f0d1a1e3a687c1b516e60d8c92f92410bd62fc4681c1730aed33ce0da8cfd289233cc6004cfda8f2434c334874d19fa340c68c868b1a1d33f66898cfd1a4d340e34686911a5933de1888669059a10ac1ae47bd81b61ef22efc4eb0bbd0e56017839499cf13ec9864cc7867e4d2a65bc4fb2425329e27f8fa69937140ca024c97805e4872640c0292275216e013885a83a30ef40e84c658f1a519a62dc4ff2169310e01293ee987f00cc9bd40778bae01da619c3cb26b930660179224975f009c91240e986d603a25d0c51121cd052e174814a8bc30bb42f04b9788c651da5c8c62b28d92e2e019940c96fb0ef4a304b7b806a503a5bbc4ff27191116284844496d31b8c5b44b758bae4402522c0c922fd120e21784828657144419548918c5e22423f9c43728bd1f3608f90848f7f1c0c856478f8f9a30620dac1b5083b0bb4a24438f805a325a1c3ca4314421e3c522424381b6123c1b041b584860e1c6218b77036a1074016809306d60da41c791bb06061fcc25387bf05b2026c3ea87bb007e2ebc5c58565235a3d4c3e647bf98522e5c2b2803f09de13c43df47f381260dac1b48ba1194e33dc01f828b23f90e3e016809306d60da46d5809b0faa1eec01f8baf198e2e42121c387188606d420e802d071e0b4c1748242871f0e1c5bb841d015a0e3c3f98b75257a30d434d8c3e96eb22bc11291bb06c630a45bd856519ce03c48d6829927f91fce1c78225237600d41c38c4316ee06d420e802d012602b41b5836306d230cc5bf8ca70aca0b6404d87dd0faa20e43dd8855007a316c5be817b04c6097ca0a83cd0532442c9fe438f870e310c5bb81b5083a00b46d5824381361f7440582430f9a0e3c6638fa2871f2ddc65b86951a1d0e1e5bb81b5083a00b4049836b06d2310c1c387f305a60ba404d8c650faa1eec01f8b97171615948d687cd0d2a2e9a1c3c05f188618a45bb81b5083a00b404980ad06d60da41b28c9b05a60ba404d87dd0faa202c41c87bb007a0e1c5ba82d3194e320467685eb06ce0d9433192451a050e1e1c386ab071e1a9c1b3836906ca05cc42a8421083231dc23d823d1e2a1cca64dc14b18862ddc0da841d005a024c056836b06d20d9464d8dab01361f743ea880b0f7600f47d58b7589a600cc44b8b75031604ec04592b504fe03b411e8c2696eb129c1b18b7518420604076922c9f5736ac640922f19d9340e3988d0308f2106a6d5c2d905b631da64dc36706ca05cc9b987dd101620e442a8c7705b633b498d842096ef0b8c6d591bb28e60c0c3e68c9b16ee141401687bf007e2ebc7a9c68d174d36ae64d8f530f9a36ac6478fa38d1a32125bbc2e316ed090e7d18243184e3dec6404fa3987e33dc7bdc56523593d4e8bc86670cd208ac3a9860096ef) (ReplayFast.packedGroup 6 0x3d72a48c23725fd523e43393eaa91b17ac68f548b8222120c167801b29154e1e282855d035e4e1aa45c011021d520ea2f835b06c2118424a93c8a903150c9db547787660c5c1af946d88ca1a1aa33c73d0f6949962f5852124c951065fc900319050c5e18b94408cb31c0437e8658a8c3172c84f545f86da0dc412d544186360eca9b6c4b1095e17ac2909440830b06149b65457a00619dc5bb544180760bc41c08197204150d60b68cb31add50ae14f835aa3730db48dc54298fb2508e83a8c80a84300b498d83811a6617ac00d84b12742213c09694198fa64532a09ce8b19663942956d2ad0fc5499e0b69266a81f0c4c343540d90a21f52a02c311220d4ff69d591cf8aa2427a0ecc4f910ca218c433915f1ffa41d48e791c103b245329fdc2a5006a10829f7c4d50119479e24c91e6a7ab0a9c1b053b18fee0d729cbc61b25854e5616f9178a71b184c961538b854a50825d8cbb317620eca9c4c0590a6e1342959c0db2565474e8cc91d2a68b00fc9a2537d8022005c00d813b010a0abc95a537b8036004408a53798f961f8c9be536f968e3bb2220c36d06de11029aec18b23054d2e04d84f9008e1f5484f93ab10a233329a1c5eb24e94d069138b76a2c343648b0914c83731594a0a818b007615948f580ed037140be2f5902ea6631bf437f87b6a65b014426a531b85e250da183c505007e1f543ec8ffd20ea02c4808830700c54c36986858aa62744a42828fd2a61b510c3dc444985e21122985c7e5261320cc62d530789a650a28f9cffb23e51de63bc8212a5cb21942909326a3c730f4746480da3c644a2183c11908b20c1c40652dda3564c1a96bc5090c2a40c2675d15f109233aa969c27926d14b2602b84cca57b05b40cf829aa54f0c9c953529d805a160c2c3852102d620da858c565030a161a5f7c38117dd139e02184e69f5706045fb4d039f56427a28cc57d0885005600a948c85430ad415090b1017e454c62385390d6a146409b8b8b03120e120a0c0cf0096050401a92cb094e21545248d02a4db0a0c035943aa4cf32cc775525b8a022fc263bc5c118ed48ce2a1930aa45b012c06781412591487627a85bd213d48561459014a42705b499891fca42312ac11380208cbf171c23f81ee8ab7197c2ad8804a3fb05b497e51f18ce6165a8ecc8b50ebd472642887ce8cbb19749fd51b987960eca8cfcfb10a6146462f5916ea31f0dbc1b882d0a00300d4800437d86fa04428c4c187021919fe33f8654a2fb14849f651758182005408683cb041d45ce92590b2a26b14842c5511b8a16133c7f08619037e06f48b48ffb011944360e0883aa2030c9c88350598f3e4162681c4a70a164d6c7f081bf21624da413d87bf09a1050601a81411a0543f613782b8a1df118424e50e7800a44ea871c4791e5d43860cd8b46a1bb14bc29c8976a19b0c9c34250bb8a2200f485d50c5833e15742cd50bf8b9600a427990b5a66645d2805c4f310ca218c433884910a241d480593eca15b137c267508fa2a60b2a844c2812039420e2af932ca09f00e417390c4a06717ac2565021822a006c131501d8bb649b4306500ba6ea151c3f64fe384fe097a7dbc8650a423ed642493ec98e304fc6384fb190c620bc5f84fab89e613d47bf4fa786e60db40894fa3806203249d84137806604dc075810e9b47012c8a34d838a5e12da684c13f06fa4e5a676d0a118310a661548299076532b62988e12994305fc0b34c778a5e2fc2638c37f274130f61128c3c98ab00840759152988f04dc075812a82bb04840ae4c3d85ca34ca614c19f180d309e8b98b46984314842564c0f806a0aa489a4c098036096a3c7c2e50f1d301e0b7910c90ab142c42a4c018f7e00825fec19905d64b72078c11d01e2415214dc47f0b8e07b2132c29b04c92fde2b2858897e3067c2ae859897df03b40bf93a094bf297c0e7415d88d205740e74ba782e607b25c3c5651b452dfe23d81ec9493012c01a90c084b30c64062846306b9092e12c824a9477003c92d4a3985460dfc12e48a9947218c451d41c980a60722224c3810312112242dc4a709b22342224c48f08912156380870300ae134241bd083013d1fde247849900810ac624982b106c10cae09d9150824b034c18e8f1506561444343812506ba1afc24c87748d570bdc68f46a79b021a446c1462f8e021342210c4d50111106e17b9448883313f49ba43919e3a14c21c7c4f50aba20121c6c7d920ea1f5442884fb22ee18bc9f3436586220b321b1c04b01a200cc80542c78622500a0dac37306de059a0d9c121023a4e820a6c24105a600b40d9809b0fba20e440581b5029a0b1c5f8836706ca0ba41768bf71802216c5248b87180e05c461a8bee858f06cc0a68241036a20dc1768c008367053412081b505c62ff20a9c5eb24d505365d3824105a600b404d87dd10160d8c0a68c09058e216c1748c84829b0904169802d01361f7441c814d02a61d34398836706ca2154614841b08f221fc6384153829a1d3434e8040829b0904169802d01360dac3ea87ef0fba20e440581b507221aac1c686a706ce0d941c781d711522dfc210841908f21ccc45587f710fe05341748c0f184d05360a9814d0aba06ca5bfc38f03162dfa454c38f005a0904169809b02d642945bf817110fe22a461e4b7f871e429412082d3005a026c66888a989ea))))) (q (q (q (ReplayFast.packedGroup 6 0x17049c050058afe044a28bc7410ea6145a0a0c1bd0281316624c85d70431304e6099318965700b442491989653157c2e892dc9127049c26845ed8bda224a1b1c72706c52c4e30086ef0dda4f5a1b1c483228a10c408640d181a246d41b190d309a91d5e34686bb8d2e3dba1b1c31106c62c4c1699005231e1d5c35786bb0c02199a589c0d126b60d8ca3c92fb05822c4a593cc4b05b63162589c0d10096030c287900528f20b8c1b2918f0eae2c4c594923b0d5e1aec37e8b2d0c022cac33e8b270c5a34aa97dc04b01a202240089278a1631d6485852dd8e9a4a7293ac5a30a751d5e02580d1017e0b8c1b282cb08d200449b847458e8a1d5a82fc6b920bd499e29380ef021d40861c09020a3db35e416d8d74a3a71f8c3f2884920ea47b4258502180764082893c47b224d473e29087e88373062c0dc51afa652059a151c69700810a5e15182970765408625884af0bd614848104a3b947640328ccc4b10bd619928c6c41b015d460e27c93eaa2cf13cc28a4005800a42ca8b0d36904f20eca850d40d18b5425643193ea9f3f464c4814cfb89fe139a66ed3030b121d0497d4c3185c619a2616c033026e04541b983b284870acc17b824297f313dca3047e98abe062c3f441dd805a07745fc4c1789e64cf260ad0950cc52fee171836097f3026c3ec884b25452ece27b8ea4970304ec8e9937e96f317ac8c646f3805a4d2a2dcc03301b64d7220bd3ab005a458427c91ce848308a416841dd83ba1bcc1208b79082e0abc169802d02d605cc01d82a528be46ec9c583030bd617fc2fc84b1108e212c7fe8867200616e46348b811e5516e601d82a528be4acc2dc805119f52e7e2f5925e96f35234379841704820b4c01693ff237651cc1b78303238617ac2ff85f90962211c4258ffd10ce2de49898db696f305ac27c912917662e0220bc6f303ba105c3fb8e60882f0774379824123760c3c18693ff182e305401d82d32356105c45085770a4217ac8b391dd0906199220bcc17182a05ac0b88e5101da1594a0a91ae84831bcc0ee82db1ce209046c7948d05b605cc77f80db05b6324464a816b082e10340b8937f1d92466c50f857d18d5090616d8f5f05b6324c1698241005a13e49bc8a65909248e2379c1dd0de6052c15982db05a629943fb948d05b60fd4169802d02d605c45bc8efb1892312c7578c31214252825bcc2b30066036c5cf930709fe13e47aa4a6597f22fec2dc87f71ca916e601985b88de74a140ee86f30fef05cca4646f383ba0b4c16d87f7291a0b6c0b5817105a6090401691c30bd617d42fd84b11096212443386f329263bea379c2d309f21bcc9bc8b9517262e02379c6f316f22e023fbd2851cda52345fd8bf925b90abe532938a853b05d408641dd85a600b40ee87f7053a0abc20d80af185a05ac0c080991dba1f5497988951f3e3d2c7d64c2d99ba30b476e4e8fa5a23eca66ec4f9006603b45a3819b0b96428c28a852110c643947d581151ffa04fc876945d115e3e7a617c5eb07210abe016841b015e0abc6174c3181da00cc25884af0bd614843328115021e0f3c0a5945c985f0b4c0168c31185e30b60b68c2c986315948e185eb0962212c43393b50b76173ca518586985f0b4c0168c31185e5262157c16b055d336626984cc97df457c43293b8855f02648af8e8e853b1fdc0ee8bef08363c640c5813b01b6336c66f803305a6336415282af26fa4ad4075829d061e0b2a66cc0db011b04ec019808d265a0212602c30f0bc12fbe20d80af291a0b4c15984f9173e05ac62b8c5905a6526a5cfc033005a036c09d835b010a0c0c01e90110fc6457c4248099095e05ac29091828fef0b4c3fb8b9f24ea3a2a5cfc41b268a02ba3fbc1dd0fee106c74547f780660b4c159841b1cb2301460185b981b604ec042919906c1077601687f7173e16e40578da71d16336466e84f903ba15dc04c92ff22be08dc9bc45b9973e1fdc1699413286a36dc93385b90aee4bfc2f5827f263516e66db81d702d605b4a108eeb17de03c42dc52679ebe499ca485435a86a15dc2f586aaa86b0774a1a5413973e1fdc1699275a4ea05b4a094b9f8fee106c05782d3005a4d145cf8577013217ac8af866510ca4ed42e794a38e9a01025cfc2d3005a05ac0ee8b9d173e52620eec4f9005a07640ee8514a68b0b4c9a2948da54215da9a2cc03180a4b76016816b293149d6a4685769473523425841dd83ba079e0f393448fef0b4c016841b015e1fdc6d38f1919be336c7458cd919ba13e4a51822d26f2457c4248099096212bc0b585eb0a4228e401d927523620a5c18792dca9473d3ca51816b292352442bb54a389f200fc169802d259e12c407c8847109e04b47fe87d3225248fc181827f05960d6400d801109264ad2a4ec73b0d8d4b4634880408fef106c05782d3005a025c3fb8e5901ba35e427c92d1108e213c7fe87d323491fde20d80af05a600b4a4e87f7173a2e7c95084b10aee212c0b588672943470c2fa85fb17011fde16984f9005a4a842588847109e212c7fe87d310ce44a491f830304fe0d649f587f6a93f1a44184549d85a6062c6018c05293700b4a4cd1c30bd617d42fd84b11096219c5c0d1710cd21d0436384750a4e13bc2c284f11701525e13f923ea34b48fc8d29128a92b00fc91f84f9234a4042a49cd8b19123b149bc94850a06) (ReplayFast.packedGroup 6 0x8c01b803b179a31e484f823b07211466627838903be32d417585bb007a015c5ff92e71ffa0fee43193b4871332a40ef838917321b141d28541195232d462783a106de2e1c61581cf033e14bc57b89e7122e01c21c4c1df196a0bac2dd8c4f06de2e1c615819f0aba32da0f2c4a700a247b20efc2eb07420e5c1b683730ba2128c66181df03ca04b401990050219079603c82eb0b76313c1b78b8718560e24651847b02de07941fd8195179a07c4221c7fb22be4dca1fdcab908062aaa1c4c3a307420e5c35e836f06da065c28c8c2c83cb0e8c1d083970d7a0db42c0857d1859077e1cb82eb0ba21adc3898cc30742128c03c8c4f074a2e640a1813103ca328c0ef89b50f2e26e20f2c36f06da11ec88e8a5914b610042c08a4683bf0fec0724079989e1adc1d08397074a0db403c84a31986077c5cc8713028604c452b8797149d077e03c8cc307420e5c251836d0712077c03c83a1072e128c627836d0886079459d444383be256c96480e083cb256c661837106da0dcc018802100da294423d8ca303ca0db40cc8aa683bf0e841cb807909460bac2dd8c4f06da110c038807f094e251c4768ca903ca077c279851510ca218c8af8ffd26e643b45e680c917fd110e03c8cc307420e5c251836d071328141b686b7072e1c4c3cb8a0a80f30bac221807907122e6465a8c4f07420e941b688b1026222ac61581cf033e29321c4c07917320e2407280e30886313c3a888b1196a1adc1cb86c5074a0db429d813114aa294c29785451952295c02b850b0e2a191426848b1872e0e940a1475186da44bc3a8407988860e24458807912b647b465a8c4f07420e941b6804b17fe074c0d38af292b70db44a4407980fe01e47d348b1888632d41c482eb189e0e841d2836d115630ac0e7819f122201c457948ab8afe10223a8ccb5189e0e841d2836d1856073c0cf8af288871744175407180e201e4860438985d60dbc2e88b87196a313c1d083a506da30ac0e7819f13bd0bae62782eb0886172c1d0839709461dec24d83f506de0db45078a070ea228d438e86d70e6a22c44558823106a0de41c483e092330dc41b782ce8887313c175891919460dbc1b685cb12b61cc40cb844292b71d6451a4919989e0bac1b7836d123228345028a190806173c50f874d1985246662782eb0b960dbc1b68a0f07ee281a220c36f06da271c4e283f713910fee1cb83a506da0dcc0c9803702860432175c3fb189e0e8c1d083970d7a0db41758bcd01ca42c4615816d114214840cb8c2c85d7313c2e583fb07420e5c0cc84091232157c2c3875109460bac22049199856313c1d0839706e20e941b68373196a073c0cf8919006e0434010894d80da050a204c56503690fee62785cb19460e841cb849b06de0db41fd8b3d168a25a420083ff156e4dfc58f43fb86e20dbc1b6837307f62ce44ad8409080e2ab458c80a301c20394019804b00410fee1b683f707f60fe458a8aa9129a4dfe05180e101ca4b2602591ed80664302650cb990d2a2eda64bc10f079e0452610c5fb2469300602b850b094e4b24a128c0097df14dc29986130c32042a1f6c0ed07da32823fbc7b90f6a1c343b783b2821712542e8810b0d8e1d9ca3346078dde1b1a16fc2df280510660d0841b00ce034420c8d3b1afa468c8f6802d01a219bc9bf441980ce181c20c87f70d1a521c8d18eff05b62c9e20d8f188fef1a346fb44198836181c03387f7290e468c593802517de0b6c62b841897df312420c47f7978a2f1c01484188c0f468c0338c63192e3bea033c1a100cd13f62f58c2080cf019c068860709fa2fbc346841b0fee369a5f7c68d1a8d13f60338607250a13f45f787f708364eb616986690e9a4b425f7c0d1170a2e0c69e802f25fe470c00f822b0bd617ec8b8839109de143c6a244fd81a2019c30384fd275a2fbc84f85cf0b8a106c0208b291b492fbe27e817317de02729d6c06701a2181c9428d3d005e13f42e59305a386222e2f590a88c1317ec445460780ce468c9d642c185825074252825e825f13ac2c440678342106c85f8029008613f419780af2346019c0b988a126e615dc3ea87d90db2214483a8c7d27ce431c03186090c0e04bc982885c80cf2f6c0338e02a60b325c9828bdaa75b03446c58bab192d4e063ac8b2aa6ff026c3ec86a710964df63a68c5f09614de63488dfaa6e3305c04d535d8e9a19929a5c50f21f542d62e590b4a31b13f429793550eba215c43c8596992f0684033d18d0836010c017806718c2325c20c8f2a80cf02bc0179305269638cc0988066a69702bc9828bd9005e106697f82e32386006c11586690bd617ec3a084b1049e1b1c42385270a3e21442958418a60b00bc0b99304a31b03446be8d43231a05cc16d93190fba20e4068836505c60f7c33487310e9a107c23d8dbaa68b09fc2398360a67b009c99e42c785ee0b1a99ec2872029475e9138c7c80cf010c143806723ad0a361e2828ca65b457c43293ba8b3b13f43ae85bf0a5e16721b2c2e306c94c6e3468f228ce705c498c438f8aba067c0b680910a0202643ea882f071e19cc2cd531980564eb2989c671096d21d608f853e800b14bc0cf8bf10aba05bc43a88770fe220cc002814e8393143c0e44bc197862f041d952ff862249e22efc4ab0bbd4bee27b84f51c754b7634b8e42a33338840b78df6a1a7)) (q (ReplayFast.packedGroup 6 0x2aa43ac8f4e955305c45544aab806e1382554d4851d912a9e05380111205296e2538a5989aa234252bc3012895295652a8e7109f23d7a52aca5714aa3d5a52bca5914ae3d9252ccf5f09e213dc7b591ad222a440405c85ab8b561a1a52bc4f51ebd29562798f5e94a717046144a518a2e161a527c025013d179e13b85e70c4529360ce90ec948f089462a4a1f81a2077250dc3d70dc228363d68712940f0ddc9a78290940b00ec1c082628efb1df450f49e7864e43424e3c0410d2e3a3a45bc0c308da0302426c03523a2022a1f0c72107c1206e017884c8e93061c07141e782e20b6404f41d9804a13e484981d903ce4ed236dc03f28fd1b1637187128d87119422f872e853b015c28584ce814300cc1b6837302760a7201cc3a3072e00e405085fd057d1afe27c91288caf00cc81244018ea210021b8c50d21fd02861b8836d014114ee9d5802d21b21f6442584b10db241d43ea8851149a45da200c36f13ce4ffc20040a1a0820bfc87580a104c5100650284010a76271c48c8a0d179a0b4c20b453b804613dc3488cc30e9a175c29d8cb50be3062c841453b8052008c2de851525ca2d6a200ca05103600a41cb83a3056e1a7434a840109be17c4141853b1a6a195c69084f50b7a145435bc86510924df232bc9c717ce291c594453b8052008c35f86b707420e5c28490d10c2a1a0429d87130eea19fc2f584b1109e1f7c3e98a07247e2fac9f08c1c8a77142430a868121a20c0c36283a50ed6271c48c84230a760b4c268803d08de01945ee8bbd0f9213d445b45f1993a326428486150d02271c48c876b17920b4c90e8c8c88031a6c34a869d00461b141d284010be2327464c91ff0a1218548e5853a8be31a5401482830be217ac258884f0fa601940038a47072917c61b78aff06da2bec01186b7072e196c32b87130c2a17c43a48ce28be30fdc2018b010f522c2a200c6c30d6e0e5c1b7836d0c021c54648828315f62bfc4f88b05161217c41de86f5113a208436d83f708022c041018a8090370e5c1d182b70d861adc36283a509ae14f440d86010e2a4e6c65c8c9119f20a0c279900b16062c242a4851490370e5c1d182b70046206c5278bcd1952294450d87ec949f206c1cb83a3056e008c5278a51202e1fb45e48a1b825a286a528c0290f961f24424885109622de43e74a4f938e2f5240dc6c5074a14f4014839707460adc5238a0727561f543ec8851109612c42f586570c061f3c641881b195249b42a38b02940b2e64650869d0d362ee45028ba300461b141d284d70a7a062c3a685d7214a2dac5d64a1b86da0dcc01b9188940b0e5c1d283a107462ec45c9802f140a142430a8a070d02457c211876b10ca2e245ab8bac941b32fc2118bfe940f291c04d403986e20db401c82ff04b5110617e8440940b271c5c149f986e20dcc253943293cf00cc4f3440982f610224f3c02306da0dcc09d818b0219277e1b8836d0bfa3dca0bcc36f06e605e24e2c6310c7a27d240dc9df1951111e181918e82f305e40b0444186de0db43ac8191088d108e1b8836f24f9008e507802280e300b42bb809b02d64e3a011c9c700460dc41b793ff05a20c0c0388bd118fe50ec3ea8ffd0d36336c211869519c60c9c6019003225233249b28b9c884713e427b8c03064e338a038c9f9138e0e8c1d08397074a0dbc038817302de2e1c5e04071804627e423b837106de0b4419783a1072e126c4e38071140e03841938a05148e27e4011809d22be219434e86951a6a14c45948d2080e32714220802313f211dc1b8836f05a20c0c48c93ff065e0e841cb849b148e1b0c1d187310cc2206c1938627141a02743ee881d10720d0434a869b04fe279c64c8d290846195c4b58071143528364e38023140b1a545f3481b938e008c197836d01c2281450d8a0d013a2f245de82392006206c1a04a0d8fba1f5440e88391ffa0d042119440938b110401189f908ee0dc41b782d1060624649ff832f07420e5c24d8a47138e0db45ea8c8302e602743ee881d06821a5413f8cff064e038450389c50cc2286a220c02313f211dc19783a1072e126c4e38a4f0882079407244418a16129c1b7836d140e28142208a0c949f129c1b8836f05a20e841cb849b07460db4070832d140e2814506850908831004277857b0881293684487ce948f0b4c48c49f9941e27e251ac55f0b11283e176891893f3271c5e2802318ae0b644fc847918e648745948c6693f3271c011832f141e27e401980e493f3283c4e38bc518ae008c16c832f07420e5c24d83a306da281c4fc8661143600cc01d82b7138a3122507c37106e6283c01089c7178a008c62b8a47146a1a546364a4786de05c45c38c22946b00f44e38bc50046315c16c837106de02743ea8ffd05a20c0c193861717e5283e4e38023065e0e841cb849b06de13b446780e10d2a2e846364a0b88ee24d2503c36f06da28145068403143d279e5db82831931277e5d182831905271e1b8836f270927164f78239140926e6432937710c506d61d083a506de0dcc0b093290369256e99587d49163152c28a48ab85c24d22011c0230ea30dc41b782e3059d1af601284f90faa1f647fe90752349146694481dc87130dbc9ff42eba2be21243e9922283bf1454925935480f30dc41b984a723f5008e0ef8cb509ea01e417585bb189e0e2425385192182) (q (ReplayFast.packedGroup 6 0x1dac28686870d020c0c3019296974313e458a4b0989f6010c40ac5bd1611056e801830323cd0466057881502b6387c08c869b0d2e3dd402080d11d1213e45cec74d248a4abc2f58b9985a601c2581c7d50fb221444258b770c5612c240ac15b1c3e04640578fad143e3dd4581916f0d3a17ac40a4b8981a22ca25abc2e3255d2ca634681dc9607056c70f811905ae052c7a6415b82b604644308f750d2a02ba22cc0512001056e05784591eea056c9fa8b2888b3056ca398fae82b73d347d781190062056c05784591d1200bc7438865109251f222cd1170231056e9288f16823336945c48f9d02b6046474484591c3e03347ba8b5716052e260ad81191d12116470f80cd1eea02bc59484a702323a2428584591c3e056c0668f75015e335c669869d008249145c1c5f518412cee177866a96074d2417f8f4c9007009490f44599b4a1164012809b05a6200c59d8faf0cd2046474485111b4a009404d82d319ae334c373874108ea13bc2b28b0322e12cee0578da5004a11649d6809a900711649308da488b302bc6d2802502323a2466b8cd30fb2212c22c8f4d100612c42f58aa91f5e497c9548f7505163eb2554c691102b49140204803815e11647a6811910063a22113c2270c3617a2401c8031eea1a549378fae90071f646d2907502323a240ad80d3155111663ec884b20ea0464744815b08b20b5c7ba80d31e2e200c6d280252441200e8928da488b3369422c80431f3a1f6442580af02323a240ad8baf1f5a200c0698f750d2a279c7d74803815e025c08c8e8902b63c5c0728cf717f23eba22cc7d920ea369401281191d12056c86382831eea034c89d8f1682332cec1718b83015e387c6d28b3b065e334466a8b8910c6219c7fe9075255e010401f90c709f244a4133802500c60f0c058811908b2200c40a949e97132e245c9d2af00812e268c180ae970722ac59dc0ad02b6038c7ba80df1b4a00fc01482ef15563d34141806514ca1f2a555c18f21d529ae14193a28a774324029831d04b250aa0adc53b1f5a36940ad8f75015e00a45358e1f15563a2427c803f2512474c8848f4c95573eb45358e1f1556468c7a64329a192015c1944aab815e1a3494090bb1f5d29ae01480af14d613847a6800d050e2ebc42787d3247e3a24864868d1f5d14ee6d2815b1eea14ec16980af0c5200a45558faf0cce2cec74481dd2786387c9cc8f169677468418e864306b52aae05784f705a62aac59d8f170832172c0988f9d0a2a3f84433886d033641d440081ef268a01a259dc0af05a60c4434893b0955702bc27b86291d12077401f8e1f14d613847a680110d7a1f9494390108d7b00a483a884b244248fa29dc15b1b4a14ec70f80af004a026c7ba8aab1d120b8c35e4aab804a026c55591b51f392aae0578025182d14ee0ad8aab1ee9031628880c482b72cec6d280af02b63e745ab8f4d2082387c34a8fad16ae3d342fe80af24aa14ea5abc0af09e600a440dd0170f961f2483a884910a2219c25793750a8614520adcb3b1f5a369405786950d3a3ebc02086150a121a043b28b571c3e41048d68f4d02b6206c5b5c5eb204d056e66b8cd305a602a433385fb02b62a9a5abd2450bd617f48b782d71e992cee34d80ae96531a6c7d64b198d02209c8aa4aa9a24a3c5a52ac47f008120b61ef93fe818b4b141938017003213bc062815f05a120ae1128f9e8eef14147cd45a38b4648c238fc00f24010b9617291388cf7066c8f5465d88520b3a2eec46d0659166e016922b09651666a1187e48a5b171c3ae89e90eee28da04ac0951ebd0fb62b281810b09077e2b783ec812b2aa47b285bd14aa323c64981df1d9202542ae851510ca218c8af884910562144417867b1ce219748598f5700ae142c58c859b0b321c7c295852d2796137c2ee802d2226381a2eec4af096214942ee882c96332aa47b2819b033e030477f80d30196437c7038d8f21b200b41698a3920e1197633d8e7115523d940ef8ec90aba025452a85bd0a2a21944158849191e324c01e8001095e12c429285230cba3dac2888b19033642f258ccc8f15523d942de8a550a2a21944248001095e148c25881df1d92157404a882b192614942ee8863105e166c38f882c8cf72aa47b281df1d92157404a8a550b7a1454432882b10c620bc7fe81af162a4b642cd8f57060619ec3ad8f6b0a121a1a584d1730a29077e2b28aa91eca16f452a8b091b1e077c8d68f6b0d2a3d0c014930483bf363c5548f650b7a29540ef8f56961315945548f650b7a29545848e0716323db495782d3213d2c562de8b1496332aa47b285bd14aa1a4434e8f6b1e8646b40688f571ce22c5628a924b18b52c2e3a692c0961315945548f65282e029458480c91dfe3dac73891ad194e3d5a052c17701492c2634a88611e852c06069831d23c12aa67af8aa922be219452a85151552457c4328a5527d6172c7b68eff0be31d342f8456b8ad63ea2554caa9160200b41778e0696032aa401693491c0d2aa65548e07032a2c02581c5e512052c06581874d16012c0e8418b01a6923db47af82f927212aa62af8c95192202640b58aa91dfe05cc0b68f4f1d924c0c0b283ed216211d42d284ee95ff0c0496f4afb806e061e0c3920c95ef003c9064a51832a2942579c7e310a6515a183c7d51ffa406c1834ab9837645ea554c16b214a) (ReplayFast.packedGroup 6 0x33b43d94ca183b2460478241d995520764438d03f1c19076601681d91cee075c55480af1942172c84e851505a62194595915f196e1d349e685810bb221c476641d983ae2aa405680af1942172c743886510c6457c7fe903f1c1a076485193cd26e636542908ecd02d615945a38bdd026e066c0e990ed1e963dc2664c02b213933160008bfe872b17bc143839495532aa46398e0c962b06bc58a4aa9955236540128097015e039406f80631942330c7b84aa9815e32845544cc3a62a046465c80410b86427c532c51505a629944324cb98bae1d346928b5a994b2c2c9688f78994313dc27984f51ef23dc408c84a726a52aa604b8aa91ee232947828ca101c132960c580cf1cee328c08c855f0fd22c2c2908ce90081328e09d818b0b7a487428a90a305a621942908b2b18d6522a554caa9019e39dc6328ba102313196a4285d318c92aa678284f3194a328c65c8ecd02da2aa42bb84e90956054a65cc09701c22dcc2b2809701c23c1465281190b8a14c484f886505a606045c38bdd264632e44564cbf8e9a176265cc5d90e9a2caa65bd15f19d64f342b28ecc9953060c9064c65896a075c057932f005a319429084af2756212c1698867255e4fac0204c65827612d40eb932f03162d6c3f4874d023201042e1909f05a6522a43bc02d25764b9a0eccc651ee202bc6508e7703b2066c0ce8876994302bc253850b155205b46504aa9a6e615dc8af85eb10ca2aa4298811926a63de2632c05f00c50e361c6857690ef2d1c766459d8b3a4c2443b4063995202bc2798d9500c638340c78c650a2a4fac2de80410232157c5854c659b2a402c0574063815e402c014806325aa1f2a031c0af09e61454014804300c6152c2a88c6526e932d62e180409953365478290bf015d15b617493ff044a199c33485ff0bf23e7c39384750d8e15b42774ca1a26e3b3264cc0290f82436264ac4f9108e212c7fe885110ce43b49db85910a29324e414868299230c4c16648b5849a1ce23b1c26d0041116e33c878308b61bd445a87629473157c3a692eb0b0e148451c4c8f82d64832646c26f0659320e28884ee98f3175c3a6858a98cf1b444598b53999e2272481c6670cd217ec2fa949c8e5b1cb4481400589f6001226dc4a709b52d065a083f716a50d7e9b0835e961f18cc5874b0d834e067477847bf8c7a18c431b8b0c8c8f191c83d44c98f7e008426481290a7d2ef644788bc95ff08e404a419383262bfa592c3a707320ada55fd3f51e0500567c68b251d062afc9268f11002a3e4c287903f0abe03246d08029177a495c7c24b25957e31e48c08f111d0e218c7fe8c6721da2c92633c19b033a319a63ccabf207e00547c9855f032a02b46618cc51b42038c01487e9214a14849f68847109e212c42887d310ce45349da854b276e3e14283851698af22848af8c6118ad2afe55f8b25964a3e1255fcf8d1c3200547c98abf0fd23c440168c791d064bcc76c8b4707da066c2dd8c7fa1da4ce48b34c799f1a386400a8f9316e63b6499693cc98af21948b34b25894e00547c9850721f52afe70c802d0a4212bc42480151f26157c55f84ef26a6141c2878f991f0a2bcc7414abf8a52331466180151f26157c7c68e19094e11d47c2874109e619a41699461253a174c7884a3982d62282217c42f0cd500567c685bd1472368400a8f11027600cc27a8b251c321ecc90e90a310ca0b4c2908b2b21ca1d6462b4a39964a386400a8f11004a2afc741887f1db21ecc432915f1092026404d817105a628e40204c55904e4fe2592c0151e2246046d0924d1d063e3455fcabf162b16f499b4abf833606bc6334015802a3e32150c16d1629005627a85c5164a3b642988863105e2fc4295886720ea2194424915f05423e1455f8f990a124f3470c8037032a31547cb93650c2a368400a84d098ab14c4432915f279a38644248c1918a92c961508f85157e3dec7cc4abf85423e147c685c518f23b6455f8c831b412afe63f8c791db20a847c281d701da16347c685c5094e00cc02880210bb2060455f8565196646cc02084a1164a10345a64c7f98f23b647c685c505423e146418da109a631fa641cb47033615947c684a7266e4a447414c7f8d1a3e5a1c7c5c5071d31e67c685c518e638641c7c02d071d31ce01b8c6d832a483258ac8950faa4f32150cf8d162a0a8481f8e18962b0a8470c8b150b7a3a0c8b380c920163682633cb471db12c5627d8b151f19319691391c685433e341508ba11d050a8625a858d198633146328b091b42012c963813b0656033c7cc868d1f2e47141504c658b7a14bc27d8f1119ce145476c886510c6457c42884b9000202640b98b8707d20102630cbb10fa9315e02082d305b620ac7a34c55a1d63d1a627d23f0f9621245d748438f260ff4240884328e11ce61e6945c8e6f1cdc351873898930db41e683b2988f190491b4c2d841a126a615c6d120c222ca610c48120e622ca60bc04717fd300e431853097ff14c499c92e697f30a0c91f4be785060a2c04a406783ae019a453c9f9114d2ede2e98bb6844f17e41134bdd81da38724efc03513bd2f560268c468657033c1954bd185ea4f8a5e6c3c518c9168e09385a29793008c63040b389fe02ca5e2c197286122b68e688ac97831f549b94bbd89e642d25dbc55f26c52ec64289480975b164408c4ba3808e)))) (q (q (ReplayFast.packedGroup 6 0x189656b8ad50c762a122dac1f9057a118ca3a449596222d7a18ac3cf026a0c5410584a10f56125226dcfa50cc5125692283839f4a19a2164c38301ee040c1b686ad242213b4a2382c8862b07e4138816b020e0f3c2c5874b28b90af613881f9079e46e4357874b070909c60fc83cf08c246e435793ff070909b623181ce8483118413c91b8826b0f3c31283850d5e07e41b68135092a0c341204135972e0f3c31283850d6a041c3f9944d020603fc26d826d15a604d45878739057a02b4454831504e212249e280830bba4c1c9e385b5146a17622eeca1f1c8109c613680ff0c4a51343f9873915a622a418a82bd015a2e5c1e783850d6a1abc69680f70206136c09a93c92372082c09d85b5288e09c426f85dd0ca916d653a85b503ba38f2454c3cf0c4a0e1435886af1a5a5134569836d08ca072c3b993c90fae0a7c8ac43158f1a271215ec73915a62c3c1e78625070a1acc3578d2d0fe6513407f84db04da04d41b682bd039646e424493c501a2020c18b8909173622a42ec850d28ed0af65cb83a7062a4f2410589090f1a0af2484c1dd1bb51ce65698b0f0c4a513407f826d13a9189613680ff121a4a6c48486250e7124265698b0f01fe09b408389cc8c4b09b407f862515a6153c484862504da03fc7f889d0921301fc4e84625921a4a6c1e7810704da03fc1c1890915a6082c31284c700fe020c3568103020e092411189cf290524361e7810704da03fc1c1890915a612640a1807515b124264849447121615142a1890f141a243256cc2250d591ce6569873914fb081c4ea4739879e050c03f89d489b741141a9810301550c5e0688a1f1bad09b613681f9170d09b656c831714fa2b4c09a8a3f0912081c08180f70276136c1368cdf188205c45f1426d879e46e413692d306b50c5e39c83cf062e17f4696458589da161239cc16b020e0f3c1538739056618942c5431794fa0db468983170caa51348ca929b0446125218bca7d15a60c5c587835a94fb05ac5698107079e0d3c53e820b09123e942c587d70276516c68991b90caa186426b4a7d82d6041c5b8858909da0d4c5b88bf7069e05ac5698135020e0f3c1b6858b0abe1894263917f0d5a03dc51f82490496344ca2685d914fa19525fbc16b020e2fda5b8c3cf05ea517253eca7d09292d8e20c8d7a96c337e420c8df095a704d40fc8107079e2b4c37586e50dde03fc5c38ad916c219941a989ca96c3162c1058a3f0cb60acc0a14ae3a25602ba56cd03f06a64d22569c3cf070a07e49ff4a89a8b61eb42c54a3f947e46646f34a3f947e3b740b98eba947f05c40b68f1893ef1bf437f87ae938b2b943c18ae891530af43c8877f15b50af6572879515b104d631483d103f20af409a834d06a643da30ec61d0a12072c343451f8a3e18f43188a888a3f2a2c3198ae282c3118c0b044c780ea1892164c51f0e5e1b1a0e5c6ff08ca46e209ac4c7057a22a41ad82c904ae04d40e547bf81ee484435684a70c45131e0e588a9062e27120e5c8a9098e0c5c0e587be862f1184380827b2371072e26388a90c520f3c1b681cb13ee18cc51f41cb8e020c5c81b416182c2072a263c1f9057a131c87b46258416050a263c8a905920af431483cf06da092412b899f27361efc3808a7d0d5a01d4263862500ba1444a3b48a9857a0a9497a82bd04a60d5416483cf06da12247fb88a885930af40fc8ad306920d3c12282c8962318ac31b8b62961f01fc7f84ad3857a00ec9a182bc8faf04ec26f42bd879e0e1435986af289a34b431481f915a646e423287d705a60af43df8c910c410af61e783850d665134696862906aa0af4587808316222d7e5b0863116bd2c463158a288faf0f3ca268d2d0c522c441a782bd01061f5a587cfeb161e188a588c465079e0e14359944d1a5a18a43df86230c422c3e284940e95a70f3c07b8103289a34b40fc8ad30bba29f43df4161a35e058253ec27714f92b4e00f8ad306920b42569c7bf04f62b4600f82d08f7f1efc5888b0f16e107e60fc83cf0fe634b43314a7d84fa1ab2438c3c508b507e61e7845f03f2126c11282dd10e24b3482f4871879e117c0fc849b10e229f422f81f927922b4c2e88ad0939f1c0c4e74ad3879e117c112838310e20db423a86ad230e410a568c10708be07e41e7849b01fe21c40af91a721ae29f68d8831103a521c643883cf08be07e424d822505ba4b32438c3cf08be417c5a3935e83f3041c10581f910e129d653a8a7d15a2165456d4a7d8b2616445694a7594ee29d42c78a7c9553095c32a431580aa0c5405f4871968e2d6c3b1c72726bd09c6262853c8497092c696426d879e0db41d9827104da1ab608186ac8bbb09c43b141d984de02e42ee4063955221c46328d950052328c08c81d91e0a02bc03184f51ee232946618e76994b31940318f71015e07647828cb51d9a15940bd91ad194932d66328d95015e328c08c84f503b23c140d79337197232d2651c0af155207647828c6500c63dc49ef8e7709f2365401485d30abe40fc0c58e0d194333ac0d84c65815e31947bb81d91e0a328c65085d5054532860ec8f0519464b2c73b84f9194238342af8a39008233ac43293ea98cb07647828ca31942383466784d318ca3dc2667c0af03b23c146518ca11c1a2aa42e98a39144e17240204ca3815e04646508e0d09ea07646518f04996f) (q (ReplayFast.packedGroup 6 0x1d8638889e71d791af61ca8eb1005e1af472291131ac2405c3e5869d10924df475f47398bd6491235ec02f0e223af435e947c8e233adc1ca86951d611bde01f90b8872b1ce437b8eaf1d6e0e546b080d11c8a13e460c884b10ce1ecc9f593b51d723afc2dd88611472377237bc8ab1bba3adc1ca8d610e22287a29dc5110a750e5637b8ddd072a1efc75746bd908e32543b092aa872b1bdc6ee8eb70342391401f86bd0c2e0c0c1ca46bd80524a943f143958d7a1bdc6ee82f90596086c1ca87388d7b1bdc6ee82f91d6e00a40d08e45007e1efc75786bd0fca185c18182cb059a470c33480110bd627f42588431109e117c3e9949706b11efe17c90eb27fe46ec18784310cd11bde39c80250dee026c3ec884b0f7d1bde75b86f7104a51cc757482585b6106c7594817805649cc97b47d78086522403247bf983212c45cf8eae8e731ce44558ddc8ec3143475c47398e723584012841b1d66309461181dd23464bfc1b28eaf04563fd416d887301363af43ec841910963ad4258850b02a51ce64308a1f1bb91c46a3986f78d1a3af2360c4df27951ad601d8a468caf117c3d5842b093d18ee3cd93568c4b0f5c388462187ae1eb4362461d88da481a0a3c6e3028d10d621a8d0e82530db40368433075a0ec48d590f0824704a4091451f90de2092218c431262d138e83b8668833306649f844c78a5e139427185bd098e21e48f844c78a5e138c42b9312898b16fc8c644c38c520772259d30b25cd12567ff86da88ab1d4418a444b8802342a185c03f0615101602b850b21590f962008cee87c7298c86c43d186da0dcc32b43cf877a30aa18ac401195d0c2e7fe8616859300fc27c87cb10a621948a688b109710af60169081096509c63978474849b10941674249874e0ae2122c461069a128a036c06d08665122111c4650ee907e623287a3094501562878054835b118c23085b4826b06744dc41038cb63fdc32940f7806202aa03dcd3f1c2a0a1c6fe405580aa0302036c3cf026a01b40fc810700f6517408180f7074e126c111849d0f52081c10581ad05a1072e4648335118906b61d383af04f2235c9b488d301ff153c46e407b879e04d403683a70936080410581070b1501d622a83e280e71014a37406d80da18a41e8806d01fe03dc18a813500ea18a41e782b9209201ec0398083048a050e483802080eb01b407f831504e20f3c03a81431a5901d618a80ff00da147c3148271079e01d41c286b30c4218743114075862a03fc036939b0a3e01d40368629057a0eac13881cb026a07e408383cf035a131c16485e7094a130c34341ad8f5e1f5c250407580da03fc18a8271026a0f3ca2e824d028606b43128271062a03fc03683cf28ba04d40a18075035b040c3148245209201cc04187bf092901d613882bd062a03fc03683cf28ba04d41268143273601d423181cb161e18ec4ea41438c52094c28f90650bc618743104075879e517403680ff062a0af4231844b04e2072c08382490d4601d43678acb0c7a094c541407594f62b9c5508add0b263e9412987890cf21d845498a8b117a0ccc133881680db0f3c03a86eb00da1ea4389406d826a01d412683e501fe0c5415e8463075609c41b681ad098a430c18583cf0286041c03680e1234e031a185c107061516d602580be8b0b19e49b344c5826a01d412681ad01fe0c5408384a1040e0c2e4e8854f1399093610587ab094106b618a80ff026a2b5c0d6877b14fa12820d6c315057a118c07f81cb03f209c403a813515620f3ca2e90f714f62b9c2c983cf28ba08b408388b5035a081c18542498d9a1b6456641ad8d6a273203ac075039606b409a824902761ebc250424981fe041c18a82bd079e050c7f8848d0ded01d61e785b501fe0c5415e83ab039607e4083836d0dca513412487132186050c164806d00ea272a0d6c3cf0b6a3e9407f8315057a118c2258271039604d40fc8107041612843bd87ad0e7206b454b8a71154a2a8454e86d9049a29fca28889b212251649ac858d0b2a19bc33a8a99153e3f9c43a86c1098a196c310424d849a2c9403e89c2835b0f3c083844b1f4a1ce44388aaf14f22b845658add0b0a06b4543824d164a020c56041ad8e3a0d9c0d64871879e041c2258fa50e7222a455a871b10e122a636983cf0e3a21c457388a9151e099c1e29451066a228c409829300be050a454c24d164a01f44ec48718da642ac3e3c8b90e97217c399473995662ba45518acf15be2b9439086d90cf21d7c45d889f28a22a340a1808315891b565de86a08b6b07e413882cc8b0b1b3c36a8ae487cb03fc1f28207207d0f9609a810709422a241e78271062a16d409a84a10ef64d247d2903f0b0a041c15e84630896072c0fc87390ba21eac0a18b0f025e162403e806d2736196c3438561148a13b4356874b1fce50941f28c110a5e2af23a5c3e51e622c3475147398b162ab456d88b50e421ce22c2c107079e16ec2c58585207e4d24a2e820704922534356473995b62a6c5648ad7150a1b3c33c91d908af18f4a28430b94f62b9c5508a8b08ae19e4133833511760c2c40880ad051e017c071463b9386276431d89bf13a618dc43846f7939a4a6c9df46b58a9e27521f2ca7300fe26f20d6c2670dee0f14a28889b106a42443e383e5035a5162357c01b05a116d607f85b48c7727444de859313b1) (ReplayFast.packedGroup 6 0x2b3e2fc85ff0bfa3fcc3344acd86e603d4a044acb8d2e0052564c27b20ca1a02562c7010dfa3b92560d1d7096118963d4862495672acc4f84ab5923245c2556caad16661e0c5984ab38c7a28aa558c04105b20052557c1dd1cfd2ab63c4879516692a9625591a882cf1abc0b34aa3a6aa506442c4aa188c20d3454fc20721e12a76607801b18e10dde1e283bd15f90cc636b823506ee4d3c19848bd869222f228fc3770a3e3fa21bdc82106f52a6e3c9833f090128b6093927483fb07f451648b5a0b6226a21fc43f11692a661e9834f093508ee31b823b03a12a5e2278480922f0f2c219849a89a309a414943318662519202cc05909a10eee1dd946291cb245c48d854d11c92a4e1039008951f0f2c219849c84f71a0413d8686951700ac16d809a950b179c31184ab00411f863f0923e8ef314449d2847522e2320a3aaca791905086610c8d6a868f1d3c1c082fd282108660b58219072a05cc6b383471a9a13e404b80dd072a1d643aa87790a424ef23bccd4d072a16242af81cd1ada069c4f147558eb2353427c802d09be4e3c3148755013607746b182d71ac91d5617e921a868f0d1c6b7841b0d3635921a3c759005a0d1c6b484f3271e1d521a3cb8f171a2a1210cc16b151635bc34d8d65171e2e345478d730bae126458592af248a29843a684eb0abe158c8b885e3261a1de4342834704312a3e34b8d6e951b0b94a044a8b971e2e340b58a871ae62a2c34e8d64951705ac5c68b8f150e35cc31481dd24e21a446b84a898bae514a543c1bd16151de62eb87b5261a1de2542c4a70a162a0a0dec6092489035e0de80d689971c0c38084ca95070bb42778a791a3d29fe1698b2a94fb0e741cc81d294f73e9c8b8926724fe162253cc4eb1705240e3a782e785da19a212bc9030bd60b9c6e4825717ea2fcc3338663087629cc25081dd05ea17bc72a49039cba240c1738dc904ae2fd45f9874314e6399425089d98d2e0772481c2e71b9200b4258884f0fbe1d56941866885cf0bbc0c98013014e095c25584a909d22fd45f982e714e63994250834d1cba199c37386c70d221c8c3438e6285cf29e43aa42579cba007c12b8e5705ce0b8c8bc8e6309522fd45f986910bbe240c732425784ae1a6c730425784ae27641738e55005e12c442787df287637245fa8bf314f6396423c8e6509520bbc4814a7b93b20b9c72a802f0962213c3ef943b1b922fd45f98a638e860c0433449d985ce39542f785eb04ae2fd45f986670cc61d0c5398e591cca11e472b81dd05f23722173ca6314f60b9c6e4802d13b129ee53185fd1cc229e473286971cb929e65fa8bf314e619a2531c25717e62fd453a8e590cce0bd472b8a6308f2399253ac74305fa19aa531cbf517e629cc502c2e90cd5145e17e8a0484af13a45fa8bf304ae24d428b8e5714c6396416a856d1ca9298e12b89350a2e395c43881931b91255e3a186688a2f095c33482570956007c2548bf517e6145c73086670bf6464c363451784ae007c8bc8629094e396c25589571cc5095e12b82e31cad095e28b825714c6398a4abc61f12ad298e34a8e5c8a2f13b42748bf517e6145a12bc2ed17ea2fcc3aa8a631b92095c72a8a7524ee398253ac66309da12ac25484e90bf61b1c8748765058a1cba539c73b0e8e11d212bce5912e2198c2f58257128e10542bb4a6385de19a24abc60512d91d563aa8c3114c639942508e591cae11e42018957082a24140c08ff50efe25ca531ca631cb239946188e5708f212843aa894705d25134538c78d12dd298e72c8e651862395c23c84a1126a21c49a48dc88eab39943aa82e3003e45e472e86911cc51d567328e591cae128423c89708e871d0c3aa8474847f00a411f431f84520c7c1654a47929a48e2522c2ef0a220c9c16582cd002e007c063815f09dd05f6177866b21d646ec9ff832302fa10c251cc283004e1bda4fec03702fa50bc4fe80e2946b0e9c1cc82be941b00b43ac94490cc62766169902e8b5316a49f2428d84ce0cd4146467d84d619f438449d5909e1f4c4238ffd2929274e014804300ca18cc3e749d18a1a4aac42349cf85ae427a4e6c1810aca2d1c5ee81d2938b0c3c93c49c380a2134c04549bf84fe49924a6c03f09f200a4904490d9f3e19a2483c17d263d1dce3d18772917b0f4c13782b6916f211c425939310ce16ec8b343eb82462f52172c3eb05c921c616c82d705a6495443894491ded21c69ff85fd123222dc63488711e3122de34d93ff1232318c057887187d650240778870915314cc268487997ea215462e48718076065c1c085270229215e81b82ca8d7b174451c439590f21af41ca8eb110e2215c757487190f221c49fa8eba90f321c475d86bd05a60e547588ddd05ae0b647578eb3044a17f45024871872a3ac434d8eb690af0b5442b427584ea0cb242bc1931d65209645b81ce8f7f00a48fb923e8d7b1af475b476185de0b2a35ec6bd1d760e5434d8eb08e231a5480e87ce8d7b1c4435e814b1d5d1c466b086bd1d5e0e547588c2518463adc3888ddd0d2a105c75e92a91c891c4635e93f51d5d1af675b83951d621af46ee943b0fb241d43888ebd0f7e3ad49b28d6114d61d8472247bf872a3ac435e8ddd2876457c43284f327d63afc39c916e8d7b1c4475e83951d621af475a90d126ca0c0c6b087611c8a00fc53587e10c2d))) (q (ReplayFast.packedGroup 6 0x13cc00a84e91c16405c3e488510d2a4f9c9538e4282ef036400a8139094e097c314863501aa13640bb82bb031a0a14494418d8d363d8a0bbc13905fe43ac49b8177031a080c020896307f2103c20389591302120c4a4463584be036400a823d085f1a6c71b425f847a13b4274842f0c6a2fac5f68b3104be382c01787d7896217ac992425f847a18d412f8e431c822fb45f584e9251d18d6217825f01b2005409c801309d2007406a86350fae011c4068029129a12c42f589091ede199c95580a30f924032484c02905fe291a406cd9327ea370a3ebc635094e3f249fa8f5a8c6b10bc06c8015047a00bc31a87d715d118d631a802f02720354217825f01b200546e287d785de291a31ac02f09d24aac423947c885f097c06c8015047a04e427484a71f7e38dc7eb80d51b7600a42178f6305061f5a217c139047a38dc06a8dbb0052129c7df90f90fc61f944249075096248fc2f5827f047a413c71b425f815a036400a813904be017c51c80df0d2a2aac7b1425f81b2005411e81390d2a36ec06a8e3681b308f409c80d901b6034c71b8d4b1bb62cc401492a2847b04e4253802d047a02b421780db03ba18d427c825f1b6600fc94491d3101a3d6a12fc635094e04e421780db047a02b40ee862909b200b4274868d1212097c6e292ab108e18e4258425f8c524ae4169825f0bbd24262538139085e036c11e80ad03ba18a426c84ab09d224a483d834b12fa1a1431587bf1b8918d62538139085e036c11e80ad03ba18a426c802d09d23efc6dd92891ec60bd412f923f202a1f249558fd684bf18a4016801f002609fc6d5825f20ce17ac4bf84b10c6a4d02217c42f047a0054484802d095e4eac423833316cd242611e842f14b62b940b58909002600748ef4ae598ae4dca52dc18b12120054009801d021e043429093ab15620b5c1c08f629213025c11e80ad027204ec06f442f885e129c7df8d071a0a0054274869b1f921a549478fca885f129c00a8f5b05ae341c68284ab09d2054a11ec02d0272004c00e84a7085e242400a8a5b1eb63a64a1d82d7019e1f743ec8db3101641d49d5828324da47e4290812d000e450411e4a5b92120054217813915ca033c5818f63193e32746c98a5b05a6255c5584b0382722b940678909002a12ac274925d05ae2eec5dc815295cb242400a842f095613a460e8c1f1cea0b5c0a9c15322dd242621780970272129c06d80d31abe242474c8e7500864a0252dc69b13e645bc9d592190faa1c4636c828110a21c42217c139003e004c253842f1f7e346c75080cf01a649bc6dd8015130e0ba454685fd1fc64862217c097027210bc069947316be2422217c42f05d21776917916e885f00541698ab1003e0b3c21785fd08020b9425494090d3634c2217c01f002610bc13141398272005400984e1164a216c25385dd164a390409c80150026006421082a51c162cd460c45dd964a296c09c801500260064253802d1622216c21080d10bba0a945af868d15ca3f2c7b7804116062a2a5afc68d1d592c46592813908aa005442d84e9274a12ac0098019094e1084920907b16212cd62538e2f164a390409c80150032211c4288b351bb603448648d4b18fa390a59acb3114b50bde17b8956964b04e400a801300322c942f94b31894e38bc27684e9192a22dc71e4b2585664a4a588c6850686177a52dc4a714b629663148a5894b7129c7df8a5b1c6e04e400a84a90032287c0ee84d7267e43747e84b0f8082347427482db15fb15b47b14a5b8272005400984e08273411c09c833914b612ac009801909d22fb45f58d4b027608bc042864f24d52ba62538e2f230236ca19cc4a700be0ce2366d3a51a6d04e609c85f3894e0ce626b88d0827304e452d813b11a2004c00c8085117e471432883391ec504e652d80130032129c46881390276021445f91c50ca23d6c19cc8dd05ae154c9d5413994b6234427985f3027223743258c148273234452d84f30be6020c46284a9094e4f1c46a81390c522ba436682d906720744467806d11952ba616b86cd8a8a4eaa2f9c8d10c52004c00c8085117e193c328864911b2237446d85db0d9a0f1c37a88a310de17cc16b8555213d2b9e25384d4951b347419784a915622a3453a49898d361a547ef49879faa1a3c7eb4985930e262447ac4a9094e15542a488f5278e2612572c2a505ee177a07fc0ff11ad2b8601682d92406026a56fc287189d2b761ce908c95b3014466c4ad78ba6466a53dc84b10ce459a002c5c1000904962fe85f90bfe17ac71981251bae00ec5f18be122e22b5c6fb818b1616390453d884b10ce460a53dc18b17c612c425680290a42351c09d8a7a95af13e4743886510c621247fe84b100024cd405890e11bcd04962fe8e3317c62f842fc85ff0bd645c456b8d47005212c4425886715ba385417a8adf024a37dc85f85151c5613dc56c4125831604945858e3f0d22390256fc5c9255e390256ecadd0d2a17242de85cb1c7e390471c910d1bed2b5e2fe8be30bf217fc5f09171015a38cc18b8e1515be2b5c6fb85cb15b92b7e2fe80ad062e2f8c2fc85ff17c217ac8b8886510c6212442884b1095a000456f85fd1c2a2b547194adf809638cc8d68c831c56135427990cf09721c542a2897e95bb459c34a8e2b15b346b471f4ad797c62f849168ad58d2a38fa569c69d1c81) (q (ReplayFast.packedGroup 6 0x177e2ef878d01391c5e13588c88bbf02740bb896f1582177a1bdc09d06f61c5a560c20d11b9286e2a988fe84e313b41d5845f04e11e4e10684a28e2f1e0c3bf89aa86f702743c98ac1028e2c0c94d8b0f12a61b7438b8a1b06f62602587c77f01390dee536864506f52c0e3bf898a86f702743bf89a112a624bc4d383b9047219d4448837b11092b063bf878913311e4e0bb809d0efe25c20bbc473013a05dc56087931302192c5734793958202744d08793028e262c36c898115ce29b43148645125e4a6c4d383bf067e09a44a985db047221720a3c013003a051c362857f212d2ba657e8ae88f271e4c3cc8998841308244674afd8f321e2c4cd4ae98f1225ca3e0c4a9094e1f02560c79301392afe04e8013003a043408a820b028e177a215c01f085510de21b902c951b13a453ac46128d929c600f9178927724ec3c689389417004c00c84a70842216a1c5c2ed059d0a560bb809c851f0a541c5828e933b004c00e811292af19343314905893a10ae215843b059d239e2a688e6901b203449748e9803e43bc474849c818f030c0fd80c691d3117c168480d8f1a24b23e0c5a10a7118de4d2863713391d1637f872308e91d0e37086008d87250c3c6894485ef0cbc22a82f68c6b009486c915f016518b627683d70d86127a2efc5df132e1e344cc45df8f221e544d5442f92f21e444c0418da0f2470a0bbc17714e225c20bbc7970f2626aa06cc8dd0f1a237a04ec177005a027433385eb0f8205dc0c6801501b2027433385fd0cd200b4a1d809b193a327c3a18ab0831b03640bb8629003e4bfc0ee417781b202740c6801f09522fac5f6817681b318b40c680d91a9600a47208bed17d6129c3a2809d095213a433386690bbe17aca04872315922b047214139885e390206cc139013a03644068f391a5e34c44ab8634901b18b409c8015005a1d1404e86670cd217ac258884f0fbe1f4c4f9913115622eec5dc874282730cbc22a880d0c5a027401687450cce17ac258884710a204e463e868d1b7504e604e85df09d204e2406c09d095613a4698880c827304e417b856c8faf069c9744745894e341c68284ab09d249a43eb462d894e06343168e2f01b23c9c3a286351a0e341404e89568faf02743344745894e18b40688e99031a38bc06c8f271a0e341404e84ab09d23efc743886524d22caa31acab1002a027406c8a0b008118b604e84a70e8a18b468e8d1b0c6a005406881dd0c52135449b82f7161d18d63168745013a004c00e8635126e231c9d5807f0a4223a40898553253624e231acd1b05ae2a347b1462d8e8a00b404e80d909e618b400a863510e22ac49dd8865109212c42f5809d1a3d18d649b88c727fa01fc474462d81b21d14016802309da13a425380d103ba18a426a890512fe18b463a82570c6a1f5a316c4f3005a4eec2e5886510c6428c42488510a8a12c431684b6941712845054a5ba0f6236a523c97f0a9225da49ac8f30aaa25fa482c013003240e481d808a915b12a425388dd0aaa152445f93c711a91d160c688ad1bd603646fd8e372776172c432886310923ff45268ddb01a206345f68beb013a13b425584a9126a24143a281971a3e13f42c44905802a063406c8dfb013a0104250847702de241449fc5810cd124d600a818d17da2fac06c8dfb09da13a45e28041094211dc4b448ad831a03646fd88ad1bb638dc2e5818d1c6e438463f48ad831a2fb45f580d909da13a45c38b73168e060423485d9178a22b204ec2ed0139244e7fe885128ad24260238876842b009410a48b78c6218cc49646cd909630620f0c2730c4d054e46d867511c10276366809d05a6054c48482e30029054e0c680d9094e37ec79386f304ad027606c86cd00460b4c25584e9126a027463a8152813b1b3449a80d9031a010416984a702e602748af8865127e00542508477119e039434a88b70172244c0f09167064e3f2a0f0c1e112c601fc47848b788ee22dc467493f85a6034404e87d9109600b425885eb01b2008c52390bf177624fa523c4ab09d2129c683926a927f12ac274926a926b03640c686cd094e37ec717893501a242fc6a54935831a1b3406c8dfb0082004c00e8015094211dc467896301ca01fc47885cb12d217645b98deb02de24142bf89650226154c94d896e921301040c680d9065e11dc25080e1119d1b3602080d91e5e0b4c0c68e37005a05cc04f87d910961b3245bc9630102249c19a893e8d9b063471b802d1a36347427684e90fad06360c686cd05f2346c68e84ab09d2203633386690dce4572366c2ef002a063468d8d1d01b23cbc27481930082128423b893505aa2bf20c6c18d1156005231ac0d9094e3c9c27684e9192a22dc79a448392de23c42a68966831b063434a81390d360cbc06c8023094e298c02084a104be11dc46789630906136404a808105fe249c19d89348907036419780230d2a04e453184a100821a6c12f847712c60bbc33389350c9e0cec493425f957e3ce20c6c2ef031908f646583f71199063634a813901b2008c116801f0952177c0bbc6670cd2464c83c413989d21b3206cc13901b200540bb818d019603547508c1d183e357c34d8eab27ea298c73a804105060b545b5823e831b08f45f580d917da063400a8e370d3639042fe8a7509d215b20c6c23d0272129c0bb8ddb019e352c06c8e371c5e) (ReplayFast.packedGroup 6 0x198c0ed8625010e030c03a87b1094e12ac7f78128845f12ac254836d0c0d04a646e88db0c6201d43bd85a9119d021e061826f051e113c1e982b90c5222f423088df00ea1dec00980190cc619a44ab864f11ba021c09488cb045e0fd42138c670e3a2332117c461003208bc24d444f91be01d43bd84ab094e08b433181db04a2094c46e88c71196104c0e886290c62296a214c6fd0dfe1ec21e8c6370c5618c44cf42578e4207868ec88b2818713a4061868702560a3c46f88e11192236c03a877f215622ec443889f172223640ed87b10f5e237436586310dea22cc1e388cb117e0db4377820b0cd209c448b41db8c9a0f42061c0c308ca05dc3b781e10f42237c0ed88ce83c31bfc06183a1095612a423281770ed21b1c12b88de8187237c03a80c30f4a1e8c2dd412b8956129c0f040c391be01d4147801f00260064274801d119e232419b80c30256076c06c87a10d0a236c46b86771f1617147c841db91920cdc22780750ef612ac27484a711ba1b2c1e081db0d0a09cc31186290c92190c37a93af0a9d076e1e086cb00ea1dec91d88cd07fa210c24088d910822f9444f88db0c621bd2095c8cf066e115403a86ff0956004c25480190ece1b1c12b87a10b4e168446e88c311aa04ac2f981db010e2304080854511a5030e46488cf066e115446f8075018604ac468425780ea13b43dc86e30b05030e46488cf066e113c03a84e90032030c14784ed04ae12143dc80d90d0a48ec46683fd0852018a242c0750ef6129c3d088dd0d960f042428841113e296437a425784ae0a3c7858f09094e2e84783412b8dfe006400e84a709aa135c35891690106169c2d0812a8d63129c3dc865109a9191e1ce83ad057d10be4c2842f0aa615444cb442f91f210bc47e46458c5a179632285e5131a15544c8464591f223f42a488f68c5b13b425484e9094e14e429e81270b6d189e25484a7024e1502312c6d70d9625422f2c54d0a96265a2efc46727fd16ee00f8013003200742ad45a991ba23341e086f5089a0ff445a455b915a235a0bbc17700ea25c21bdc07506f626ba1e8c3d107270944334428f851e0e4c15985f28a9f18a403a877b0956129c32986270cde1a821c9c85b094e12ac147907b11b60a941c986310c5623741e888d88727034414784a7095641ec1c983430cd10e4e46d801309d22324342867703ba138471f428f865e231446f828f067323745e6863d113642441c9833905250e4e03a877b0956129c1c9826704d2153c46488db11c23fb43379358851f0cbc50585f30c522314009801900be0224325864511b2236c369828f046e08e446388cb0ab608b4a26455b886610b446788cd077e1134421428fa69a0a3a2a7c4ab094e099c13488c91fde236a149c3c50525147e1df851f1082146c2a7895f05270a4c8378bcc8a370efc28d454f877e0e4c1348a9b07fa257228fc89f10222f3414982691349146e22683fd1535121e31480750ef612ac2538fed0cde1b543af4463889a0ff424043d189561d0a11ac3d1046908161d2820484e3119413844358b762ba2217c54f11e910a60c88a8886f31b741bc428d8c7a0a321eac4fb18ed0ee601684b083eb07d421a41d9869607621dac6df0c490d1628d85a88663119482c40758e6201d2183c011207902ce01280b28603009418342f7a6621fda14ac4ff174504f609e9174846b036c5c04205873a4e220fcc65922c906ee2f28b12837310240dc41478a02156a050c0a10f79036625584a70c8d01d604e878d037602741bd81f9040a11940a380750d8608d425084a307ea0e6c1da83d3079620344a882f7052a0cc402f893b01b20c0407242f78956129c31488b70c46269211ac1f911ba01d40dd8161803e082203ac1f9037601d41a688dc80eb07e40dd809d06f6081423286ff028e1284251839700ea017c06c8a6301c901d60fc81bb013a0dec1028465028e128c1e589510dae129c2558fef134a0f4c406826907aa23f445b83b509420fd456e801d140e08d449d943f084e243c4af871d0776207c41a80751236036405c8160852b07e40dd809d06f60814232814709460f2c4a883d511fa0f4c40683b509420fd419a82670526203c41083ba84130d4c16542058f1a26b20fcc1bb07ae1bf40a3837b0956129c0fc862d093e0e841d3846508be2a3423a929b12aa258431386c90dc2100c4c18a6d041107e60dd83d7028e0dec00f83f5040a2b9c53686450c964a6c38986c90d62082423281f9272a1dca104c9311352268c4aa83b90472147a102c37b1306051c0dd83d703f21bf417b41bb852a05dc0dd89470dae02744b18ae714da192c3148645124e25ac4b683b9047209a42ed885d0d264072100c1af072906ee94d8294828f05dc0dd809d028e1e444b44147837605dc2ef814706f625cc3e08967041225942a388f08377177c0dd8205028e0074009820b021d06ee2ef837b09da12a427484a703760ea41d0846508c6117c13884871336258448f85b70dca15044aa899508062eb20ddc1bb0bbe0f5c24e801f04020b3c214801f049a2afa100c1bb0bbe0f5c24e8439151e2afa0ddc09d06f62b0424485df07ae06ec9b58772837729c41a28ad1013a0dec560848f0bbe13b400f8013003213a400e84a71fea20a423581bb206245e40b18353069e0804042842f0c8a1362560c7911335)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x78211ec0a312fe02240a987a512c60f043ce89810d961dec11e8975048a18a437a88a3111e0784051897f0112054c3ce89810d961e944b183c10ef618a437a889d10be12ac25486ed20ba256438e83fd0e6909164c086cb0956129c83d897d0c621bd444d88a3110621bc122897b0dda0e4c3004245894e12ac83d897d17223fa44a0822d21f908f6479855312fd078625584a70c52194c7f7812b128219bc19b86a082a7021c04e879712c60d5410683d320d1028e05189830f4201d40a98980814702241ed80a313021e9c80940a3811203644be86750e6201d43bf871b03b61eb44bd89630da6114c3e39358811324a4044897f0146260403a877b0f5a1e844b18983067e114c0f0812912fa19d431986d526b10786044897f0146260403a87ad12c61e844c184530e3624a419f83bf0ef6078454d883d212242ac3af89410cea121c4be41e19252028c4c0808912fe01d43d689630f42260c22981e112921c341fa81ca83c30efc36b840b20c62a6a051c08912fe021c00f87a7013a054c4c1878b12c608341eb82450cae0b42044c929010e007c00987050c7a022432d897b247a2604051809d0f2e1e0c4b18983041a119421b894904c22bfa051c77b0f3a51ac4c1812911360ce44be40898112021c04e80750f2e1e0c4c0896313061b9c10684650e8a0e5c22a832f09450226494877b0112258c3d587a51302260c3658bcd0e36226c44e909110be42ac051894081ff11742ca945881471184043834d13021cd44c08087041a007c0098019003a0fd454f8c2d01160f2c0728949082a19a40518142811324a431e833f08aa02244c0879d130629cc2748701274a1964695867512f9030e37a86cf0afa25d2044c473078a1c1425584a90e622f3421487b1113a2294410906b0a362564395905d045e1bb44a4897508160de2043c0c3013a022404388cf01fe1e5c46e81538dbe1d141cb944481ff030c04e8089119e1e2c47040c381fe022404384e90ef61e9c3ce83990186180c340823d078207841b686eb04ae0a3c470815308a60a3424083f514e60e7c6608d2b28ba0a9c55493d4851f180c2558629116e0f441298600851b20f48488841113e0e64229823d0782030c3bd86f50d4619d43af425783c20e6404380890b41078607f80870f3a238411e80c30c060e6407f80870f3a1dec22982570856113c39088cb02a618c40f04257847a030c3bd825711960a3445d889f0c6222ca146c39908a608f41e080c30c0603fc043879d0ef6054c46686310ebe22cc61086a91136101c44188c70c1a0b1438b42578732114c11e80c30c0603fc04387a70ef6232c1e084ab07ee220461088410c520f4441186e70c0208b45be423d81fe021c3d388dc818703fc04387a70186237211dc36d0dd61b1a061c54f09b6236c380855b01860e6407f80870f3a1dec25584a911c2232c46284531166331c4518407047a204c463836f0e4e0b1436388c90dce0a3c14640c38ab6030c380839901fe021c3ce877b095612a4274812b0c861a1c22a873f04ae232c46c88c7080e08ea12bc399058a0d0c11e806281870e6407f80870f3a1dec04480c3085604ac22788e1119619bc22682568b43030c21f842a8b27042408388e28ab7021c38086eb095612a41b6949c89b703fc043879d09b5153e07f80870f3a18a426dc12911b503fe043801f0026006400e88d701fe1d3404e44858956129c2c2875f127a19bc33a8fed129d113e46682c5066e232221dc45514e510d621a8afd12d110ae19e88c68733022446740ff81121e6446740898856021c07f88d30112004c00f8019003a15f446b844f08760e64474444f803e00740098019090a021a21dc42b010e03fc46986e90112027424e839707ae1d1446e878511c110ae215808684f70e7c1d5849a8113004c07f808709da12ac00f84a9003213a400e832f08761e7c3d5845511a6235c47086e901121cf43638701274a435c13d443b865e021c22a843b0dd21d14227443b81fe234a219c6e90e8904a625584a70252187a07fc433010e12ac00f80130952006400e80ff013a136c37f872308ca153c46b843b0f2a1b1c36f88dc8a9f021c26d904b11aa119407f87230dfe10cc25584a908761b1c36f854511b910ee043839708aa0cbc19d849d0876231a26dc0ff089f027404388e10f06516c46e40ff810e007c0098019003a1eac3d480fe84f7054c6914089811209ea219c087003e004c00c801d118a10cc19888e1089e12163d587a90ab5113e043809d0f062374803865111a110ce46284e9089e04a42198680889f2a3422783d3010e007c3cf8904889f12ac27484a706921a1483d84338c922342213c58d0b26163c48e862713250e0e7c48f7d0c0a3e2a044c58d0b1e189c46a40878112021a19cc8830cea2242043c0870671072e1c18662810f021c46281cb010e030c1e5833b118e10cc26d41cb91be01d43bd8089084e18a446e88cb079e113c04388c50676231c0e588cb11be100c16288cc8417082c804444f81120ce604388c50672237a213c08714150b9e01690d48113021c33182e70dc2004c00c8089010a192c53442e78cc6216c32588d0851f2314465823911b109ee2c988c28253004c00c84e9003a129c13d8a850d01030e462833f119d021e331866905ce021c1e68fa4810f030c33482c511be) (ReplayFast.packedGroup 6 0x1d42e885390f4a1dec378837506da022404384d509ae017c040862902c208341e28bcd1136228c44e88832122204c42f807f0bd619040a1854d0b26240447d8073215603fc26888ef11d6239419784250172450a0a1c995131e19d413484d10522183419d821f2045030e044801d0c420064253808709ae02040b080c300ea18943bd87a502862554476892312a21c6c22b854d1136252c84885a3090a11744884143811200743108019094e021c26a84d700be020406180750f4a18a40a1841302f20cbc1a68353126624e449082670525050e03a877b0c4a05840e589ad11fa1c6c0a183ba839701d43bd84a709aa18a41e74179811200743108019094e021c0618161041a0fd420a8149210a05e42bf890e82f305e42a6857f11c505e62bf890a8187129c04384d509ae020431481610c42083425489ab11fe254c1bb854d0da2264c3e0853d0a720dec4d7839d075216343bd845b128a0d341e783f50935028e85580ff1286246c1a680b9039a038448b943c80ff0dec3bd8d1308ea1c64399401d811201fc23280c3014600743d2820b0f8201d4095c9931356153447f401d818610bc051807f08ca021c00f8013003a081c54f812b02f2093408a4179810e081c051807f08ca2a7c095801f0cb904ae009801d122e10e408a40c380fe0224043801f02061e8c03a898b07ae119404380c3152604aa089c089022626aa095c8ff0aa2266203fc4a7003201fc26a41139436262a03fc07f010e022400c8161041a004c00e86630cd217ec1a98129122e044a03fc019010e01fc095842e82930e74890412b8112004c00e81130dfa13b41b686e508ea1cbc21283d7002600740e58112813b192c00c4089829205e4044874d086a0272044c089087a021c10181d9065e128413d812b03a229ca0ecc089087a021c10184550146128413d8a7283a30e5c22a832f0935022600c8013003a05840e886fd021a022439e929a83a305e400c816102921912033cb611c6a019c7134179803a160400c8161002615f408741498032129c0a48433074a0e5c8428161288a15f42f24161810e01fe253807e8293006404384a7029201fe03f84d68293007437f8723011205220a9c401190d0526009811282871f1439a412b87560e845394129874209c208fc3d3153209441244107860a036601691be8187021c3c98176811312ac254823a80db1b2c1e08b530de9006600c896300da25e404384e90f32027404487b513061edc22980c3067e0cdc19e8929128224dc06c8153058a10fc3408959129207643908245076e24543af81e308a1030e03689790032258c3cc809d01121ed4998843a81130064036897912c61e6404e84ab095202244c087b90186198c0ed86e1125241741df895907fa118c41f885f0e6d030e044801900da25e44b18799013a1ee419f892903b6198a044c0c308aa0cbc04440c38032258c03689790f3202749988a72811301b44bc801912c61e6404e879b12fe12ac253836d06de0e5c1d184551292256419f8337067a0fdc4948941126e08f47f781d1045a0ae43308652803301b44bc8087003e004c00c801d0112028c08384650f3e0274061836f072e11544ac84a3093a1a740fd820302f230dc48a81490285041e4c180a3011201b44bc80870f1202743d4897f0e9e041c1d08a9f0aaa23ca083c089130601b44bc8789013a1ea44bf84e9020e047c4a086870cf20cd41998929126e08f4095843f12fa252413588b31136220c848860d0d52161208fc08900da25e43c4809d0e9e1ea408f41078112260c03689790146041c09481538956129c33786751fda25f2094c789013a1ea425584a909d2047c39f93a51981047e0438aa11269041e044898300da25e43c4809d09d2028c4a086870cf2330453940a38146021a081c34d0411030e3cf8745013a1b7c3ca897e81470d340614089930201d405187a300da25e449a808900da13b425387cd0b05030e0b080868113260403a80a30f4601b404440a380da13b4274862d0b6225dc051897d130625e42c7808709d21a0433a8fcf0a96172c47982071e65028e3168089025218fc3314089948e25e2036c089014625fc0a980c307820f1c1de896311e62524083806d12ea047c2a28976818725fc4c18783013a08f404380c312c60d5410687ab07a62604365871b0dea226c44e909110be42ac4a0846109360fd439a40c392fe260c3c1809d047a021c23987b10186226c4528883106a41ac0f083f5048a25641b7872704a625241e6945d02060d2c8d84253848a25644c184e9080e24dc16286610d0e25044bd812b0cfa25f2081c97f047a12ac25486eb079a10fca2e86c7126e094c1d883ab067a040c65d424587ee0fe44a4843f126d0786229878309020cdc19e8941126e0b141f0895882a70224051897f047a054c3bd879d0f4a26044b186cb07821bd444e88a5104241ac12281e1079a0f644a488f308160eea122c087065e0d441a589371282103c54b423d8956129c314863120f625f20f0c089014625fc0a987a512c6021c25584e9094e08f403e81e120f641244be826f0c621a144a083370cee3e520f0c089010e08f403e80a312fe054c3d2896307821e744c086cb0ef612ac25486290dea229483581e10bfa17ec15b905d04de25644a0833708c507864bf86cb078218a437a88a3111e)) (q (ReplayFast.packedGroup 6 0x11b413a4103974237d2058c0430abe20ec2e8920b033614ac058907f26e903e628880cd274a14ea032c065047a065401380f9021213cc081824d046e106c1228253102e436484e87d51ffa214495590ed26ea14342c88f3084a70b4c16d92af05463c62122ce611cb20b6c95c4237846e091499e8af322be2a2c593424d89e637dc6e492f7267a1f246fc885126ea4aac286852f1be9040e032823d032a03e40848103049a08dc128d1a10bce4bfa11bcf37046e4ae2126cdf71bf24bdc8d087c90c06472211cc85305d62162032c62901f2008c032817d03ba08f401180f900ca05f46e4823d032a009c08482390bd612c44e88c951be908e6009823d248a37ec11c85c3266e066c0d78b47072905f628891a1274a05f2032c23d032a03e4084824d0c52077402f80dd1b920b8c0328df8849b03e411e8195004e04240818b6126e208de16d841b1e35019601389d5243e009c021866512261f24032827f06b60d8418183310c2e1f9441987cf0cea280411b8a3c849307746e442459cc24cf4731420797423bf20cac195047a03e40848245040e106434681dd1bed081e17a8029065e017c011820724be19a42f585ff0bf21d042588779108e213c06e88510fa627544e98aaf1b91081e2798f371bf21a5c1034245821208f40ca8ded012a4ae434b82d3255e3c0a0cac1950bfa497c07c41958c5208f407c8023189637b40ee8103032a3c0211ec8ab01f108362f581e3992a12c207cc20d0212078c0098c53004e008c07c8f0f26a63c2c11e8015255e491416985eb047e12c41438c951e1a1d5472b423d802603e478793531e1613cc2e1900b0a2903e6013804309e61a4400a92450bd612c407c884710962144433823b91624dd211cd3531be908360f18109202e1f2442887cf0c0641d443387cb1092009c27986950a2a1a74105c013096212bc2f59481248a3cec732851118aa1a020f1c10903c6082c6f7820d25721a5c117c2d303f508361058def09e60834787821f8d222e7400a420d9dea3c342fe8c51189a314c011866725520b4c31a8e568417441477a41fba55e00520f1c10903c61a6c0fd8df710e2326434e85eb248a3ce20fdc1fb09e6008c2fe869d0412199c92282d31bf631d437992a91cc9082634e86951bf2081e5ce8f3a83f71a6c0218ded014621c43ea846f27561c4464c41e38d361a5434e825f0e9a078c17f92ae83c700a40118c4b012a3c0433185eb0bea12c40bc894d1ca9078634a8df883b73c3c0ecc69b1e6d074660c914b25ed05de2f581638962058648988468213042477c81771e460a1c0b085ef047e058c6f881cb85b6106c789417782c637c40bb81610c52317401181dd032b46840bec61102f3004c288875524d505de792931b1e4a05840818163098637c20b1c8ab02c3042477c8f070506017c0b08df101ca21c4237803d007e396c34a92c51e4905860848ef91e0e0a0c34e8f2714ae3c4c16a8739047d04a678386951e49042608494730251050e35e8f26825304a4791812b8d1a3c92094d285021304246f88c5d00463c1c43886951e4a1a6c79184172552396a08dc73b248d042608482f32691042602f81131e4617f408441138d363c1a084d04102fa038a081c1090342040a084c66f03422d84169841923463be416d94491e25040e3378b61020643643ec884b1005040e20c8691248a3c9a080c0d116c6360207fc0cf0b69030e1b4836b0f7502e6139864320c9028e43889f2813b06549a48565002603b401b816317ba074c8d9920481131e043c38a40810f16340d3852c80ff004c2359353105101d6009827704fa0082039cee5206e4e6a036c01327ed007e9cd90651dc900765f38f8f05160a1c7a040198596415c95840138112198c255801f0dda12a4036905d003a18a4044801302ee129c00c816109ae193c325864100be1ee43e08073010e01d403f892c810f004c2414075867e147a039c089025501b600e8089002605dc04e87b0803f022400981770852007425584a90032193c32586410f721ec40b087c116da007c377822f20ba1c64089806d12de24b447e899112be26941df811b06ce146c226826920a101b600e80890032193c314801302ee1dec0398927124a0ff403640738d96022400e8629002605dc3bd94510e96227200fc01902c2267200ec4a709aa0062009c089003a004c37686628027022400e8073002601d400f87af08ca1bfc04384ed0952129c2c38197040604040e884750ece14e42f2401f80e60074044808709da007c37183d70252161c0cb82030206126a009c073003a0224276801f002613a44cc80b913561b8c1eb80190d8a2da453387a30e2a028c4d3892f0c5a26bc2d886810c96254c13084270cea268411c8f668173022403989990952129c0618993278e02e2061c073011215244cc40b98aaa23fa051c4ed0212161a039c01d011212a425386210032058403989ab11fe15344c987c10a7217441bd4073803a188400c80c301121bc409484a7010e135426b80810c52083425480750f4a174429c8073135a24b44c880a3117222ec42f888701721a94369899f0c82269433a82690c1902e603a87a5135a1c6c3bd8732814701d43bd80870026028a039c0190952129c03a85d10a72021c26b808102c201cc03fc8e7125501ce365801d0c42006425484a70186) (q (ReplayFast.packedGroup 6 0x25403887590e9a1a747b78ab108561bcc73a44398d2a13cc25a82d7213e1a7421c84b50de613cc5ce80710eb210ec21f842b243a082c753443f9d5a48749658fdc88773f7c1248eaa8873172c03244358d220052219d245002910be68f8062885710041df44298d3a376a213c18b1615109628680471ffa214480890ed0606066c34284bf2309101e2b784068843352c14a8ba11a890d4680b8351266510568fa901688270084027832c880f0fc40b443f98bde0e421f5c02915bd0f9ea24890c87c30cd491f43dba25a10821ecc9d12471035606a904087a3089448643cf89e620521e4cf4104163d121e3c20b1f1d0f163a689f7150d0db634e8dc486cf0c4c6488ff50d050d464a6836c86131a6c6c240e980164414074835084d712841b08a1284830bf4a1b4233802e0134120825a84631a546e641a58bd6050e014839081d342fc032400b80ca31cc00583668127082c71c40459b96329c702400ba77621944248863105e002c04a802f095e148410583b71c720f546f3400ba77621944248863105e19bc0118143005e12bc29083bf0016082c1db8dd507aa371a005d3bb10ca212401784af0a460de443188511ffa21ac2e584f30126011c63f8a4d200601149db8b770186069437d85470a8a09ac3848885111203a440c8831001608c4119830908fa0f220a1c143077f14449d2817886cf0d9c63980650b9631fc0cd819d077e0de42f583c10d2a470c5a38de087832d1c6f443bf968e377a1d8d1c31a7d0d9e0328c7307620d9c2898dd50a62218c41783d50732371a1b3c06518e60d9c01783b109e6172c9dd886510c6212441784af0a420efc20c86950e16384c5f883b71bc10efe71d83d5076e37a21dec5eb07770bb468f43b79f5632fc1f643b186ce0a9c6ec802f2776219442484af0a424bac1d4c6911bb50d9e7048dcb08320d9a1ccc56504a507ee34a82ef03f50e4e0188c6c86fb038c81f4163805e058a1bdc4a106c22d321bcc02f1e3a4eea1b0c361002a11ec03143778a1e094a1bac5cf0b8a3da20b4d0ed2006066c18186af02d10dbe8b48c1286a71434133835286db4fb480b8bb10f9104ae4288dcb216604aa194c86720ea010c01491d510ca218c424885109622de425d42758a1a09d41a940f985f2033407c832886d7244c3e443699c7e1a5470a413f826e0ecc09f837c86cf1a546fe436188ee29521adc32705950d4e28693a5203e094a1a8cd4903971a5469f41439b96011c5ff812ba55614347024129920e3b2a032c113025251cc63980031be23be401580651af6044c0688e5b09f2072c04d915f10ca4fac5ab8f26825304a4001812a8253000c6398df100ca35ec50f81138006044c72d84f918e637c47838871243a427c79085c90285044e0948003022504a60018f23000631740118179000604a21a1c69706732d5c6fd43378b7a4272009c01315050c8e009855685e7004c90242eb80264582091c01302450b4600986ac8497004c12542cd8026320a15cc01309910a9e009934a8527004c35a429180262e0a147c01314910a36009923484fb004c87d427b80264fe213bc013218109d6009872484e3004c9b44267802615a212bc01320310956009825484a7004c277402180260082127c3e706460b32124c013009614446418327228e057c16885e70d09076e6fb869b1bdd040e3ac807189e619a41698c5f00e1000e20e800282031a546f740038006019408181db28e60402104c85310920ee2080c101143e0bd43468697255e3cea080d47300ca04045948d8083b708240ed80130492018c9378e5715ca05c412983948493008c438869b0d3a45bc37985eb248a399479c8c752551076e0a581db041b1a5411b420989e635dc43886952756427c0518d8118c249bc6a74103800631cc08192851bee0bd495786971bf5040e6398def0d2a37e41048dc90416040a104c06518e634ec5e38023040f004c025822505d246ec60786b482f3004c641817914f21acc308824f0bd1000e00180650412081c1068a1f1832213c3ef8a8b13e60b4c34b8b92841b31cc0328d7905b613cc0118a8b213e4eac3ec884b173a30643538c61049205f46bf4207802635d477b80d1143e39543468ae51e0205c41ca9019040d08260018c7300ca34ec6f680d11b920b8c104420b80264d4a104c013005e08246fc93530cce08346fa42098cd21d349bc41e18bde0b6c173400398e6078400982d309e6000c4f9909f27561f644258b9d077217ac63086630e821d4c12b8c190412395c00a934b0b863c2a104d3ab09e6427c01689f30fb2212c6308b9d0faa2144011869504121a7479c8e65041618443bc42579dea1a747814003802637bc0018dc90d2a37e49a981028007004c279934b1bea16f48b3886310a220bc859800304ae20142ac8c830411095e29785bd09e6139426385971bf21d6c43941e198e6099c13a82710bba004c01782711bde095c9a981e084af37bc6fa85bd22ce219442484b10bd64d746fd84a10bb2095a13acef51bda21c42ee4273803603ac847427185b60b546f7426780c61a745c94177a38600bc0bb41fb8d2207ea130c74d0029097e2e18c7e84af11e458f416182c212ba129d01917423c2a126c89510c509162b39078847b004c8dd8225181e0c84885861d07d508de3468f0c832b1cb41674109859e) (ReplayFast.packedGroup 6 0x2c0ad8e090762372c1e18d3d0d2e382c14a92451c0a17ac01481e28793082c70243c398e602c40b0800b0d361a5c6fe919d1c150ec663980b102c2056c704800b096a1a6c34b8dfd1c16468458080b924890ea634d8dfc83a331cc058816102b638220b0c00b03a205821bccc7302f90dde34d8d3e86530bb4a01416182c2002c0588c730652082c6a285bd14f63062194c161001602c418ccc730d1a35220b0c3190162002c31484f3096a00bc60c869b0bde1354423884b06f221444338065276e14540b085490a96150c06d8a2b136e510c5114319880202c4005862918e612d418c868d053e05da18cc0b1001618a463984f3096a1a3434d86971b9a385c00a8511248a0b341058ac90ab2384c385875b0b7a165c83e916684eb0e446ea417d8d1a1a6c70b41779a9203446ec40b182ee002c34d8455096a18a40588b0904ea0a7c0be4275801602c4346869b04ea3d12188c0db089d05de0bb800b080218a425a8275053f0c4c17191c3059619a495786e70bce08ac06142758162002c3468b570d7507e634b8e748383364473992cb1ecd05e60db938282ef05e45d0800b0d1a02c40bb83c882fb082c7a0417982f202c40058629096a05dc6c28e67020609220bcc0b1001605dc3468f4482ef1a6c005415b8d1a002a058c02b00161a5c0ad8c19109e1f7c04d82d305b602c20b1c4f302062e744e3415b80161a6c60c884f0fbe2a2c210413d90ce1eca095c5eb0771030e1898c9104ea324a058d2af0836010202ac31305c645e4648835d0bce122424c90310d0614343958774801704f402a812b096a030c005817918e613cc2af85d302b638fc8ab850d1bae4e4c058886327d639020adc55f18e6062c3488b0b1c8104f60618c7300aa058c71c405582fa31cc061815b00aa082c704405598e6030c0ad8179096a002c095817d00aa372c34889131c16211c9f6852125d501565e5832f08aa034c0e08f150a1e4cfc02a8319001a349c0c5813c82b705e406184b5001604ac013817d02ee056c2af85d3059221248be910282b7017c63984f3096a135c0fc832902b505de0bb855f18e61a440fc83771bb507e62e9832f08aa07e20add3eb02b6376a0fcc18b078905f60958179065e12d4061800b08aa31cc279816317be402c9f5844c82c72c24095415b865e11547218bed24e104ae061817918e613cc0ad8d3d01a2372c0238ba11c0a058c704829502564254705416382b605e40618c7316ae1a44705415b818605e4639815b1a8e058c71c8c731a8e0c5c6398177041638fa0b1c17918e62e8418b415b896a030c005817902b631cc25a817d03f234e41978162842f40a47cf416398e6058c1058d4882c731cc0b185eb076107e65c2832f08aa034c93881c11e2a143c02a81c909ae0c64693829f03f2124c1ee85d3042d05f66398d45017e2e8469c40bf85c602fa0adc4b50186002c0bc8c7302b605f4159802f09e60c440ad8177065e1154105843e82fb03440be820b1bb105f60688b570751056e06882b301b605f45d08c73005e13cc0ad8311a7d6219442484af0a4216e20adce3d02b64ab492242698626493a0becc731baa0f3c01e914e82b703446ea815b1c79030e0be90bf02f20cbc061817d04d227cc16981dd096a02fc032426989e61f543ec885120ea212c9f391770fda471c1dc82690786176c36c885c82fb030c04a817903ba287c1978455062210640be8d908623030c04a8179143e2e540ee832f08aa49c46c880710d221d346c940c3805a13cc06180430472402c25c91670a96150c8de40c389e605e40ee80ad143e0cbc22a84b50622019420c93bb28c2219416d915f26e64f34061431182f2077450f84b509ae034c1f9831113e50fce27984b50faa1f648af8851109621948e391670a8615446668a25136e00f499f887481870fcc1df81031b5102ce012804701221f548af885101864f9c37c80b2889f062c11a8ad687e7369c6ad82c704310c4616980bf81a60d9497f8311002e0d7405f848f0cd206dc1f9443b8522199a215ceab0d223aa212fc5c91b8905e625a817904be002c2158c731b9a37f4017816198e613cc5d08e1302c2005434893eb1c2e1094431416198e64bac14a852102c2385a215c17904be31cc70a84b5001631cc5e783150856385c34883518872005212fc17906a210ec7338ae5096a01c4081874d00c600540b9817100ca3b04a428b471e82066c12f443b82f20d4404a807108561d3421a8f448843040c031435182f213cc03887590e9a018c00a82db0b92427a0bcc17906a2025463986951c1213cc2158dcb008e04ac5d088631c0a4fac14a8e0a86a305e463984f3005e113c1a8881b1a8d0d460bc86950d3a113c25a800b18e610ec1a884211a910d462798350889f1a7434a802f096a05e40058c73089e38fc72092c71bae0a5471c8c9526f9113e34e843b080200bc639843f089e12c42f59245174211461058e3c889f1a742008c73192a27445ef844d887238f221fcc73087d10ee2008c73087610fe5f484391c8510ee2158bbf1bb610e60c58a8682f310e421d81790de60b4c34e83330676400c3f187e5109241d41dc91770bd64d746c941798876025434a84f308021a745ce8f6f193e05e473a443b88721a54279840124ba0b5c379869d173a37146e18bbb02f2357a21cc6950872)))) (q (q (ReplayFast.packedGroup 6 0x10cc6be87d9109630646db83bf1ab2011c43b820b1b6910fe13582d7001649744f984330faa1f64428884b183236dc1df8d5909fe109462d8db484d7002c135843f001609ac6c58d59041636d4140d1bb18b60c0c94a426b812e002c25a844d01ca0a0422884d9012a3cac12c8eeb02da15dc4e585eb032e4914135444d80160a04226844e88a3002c8ad92630f960b4c16c8b2b0eb202ba226c18b0899113e021809522b6082c3e4929f1eb9113625a84d7012e002c01d844d24de037c1058fcd044a14bc51281230a7d1136012915b24c61f2c16982d91092408405742818086002c3378629141a02bc16c89f3243232649d587d50fb20a0436c885120ea40743f68547097910fe9378d8a886749745d44429a90a3b42213c9df02a505d607681752569108680183030ec20044906417982f202946e943f3a61619b21eed0eb0e9241021edc2571eb90f6693b8d8a879f49dc73643c3a0ce43ca1bcc82927fd0db63ce935682c305848aa42c98bde0a1c11f423b859202ba0b1c163047636da164c36121c63c2211dc1631b320a146c541cb85da0d6a0b1cbe71f120a1c79f407b97ce01ea0b0c3a720ca209a081c2c10c0a13745144045a55e144458c82cc8017002c022857309e61f2c429886504761fb2038c2fd2891002e02281cb015a058c038874d020607743468379008a02b40ee800b05ea00b40b1925f07b217ac34b81611b81040e02280710e9a040c0e5816300160b2437982d315621a7490d8d9c8397011400581cb06da468c0ee43b18d1a0de634b8dc486db0db40b1800b0d1a468c6ae436d808a01c43a9874d0e8210040b1800b24be4a142fc87791abe1a5c6ad41cb82c60de41b681cb1b3d0db602280710e9a058c34a836c86f3058c005837924de354a1bcc04500e21d34200816300161a6c34e8dc31abe2eec95442098c7208220e8c5eb1475058e0e88163171201121b5cab90a26094a0e8c1630397011403886950d2209820b1c1cb00160a9402284b506d60744942836900ca05cc0b1804486d7002c068804503a24a1457280451d5201c434b874d1d590da606d813b27dd0c8e09d92668397002c0a58323008a1004005810300e21d3416486f315621a7465d81cb1f290c8e2008045001612d408180710e9a0b241b48cbb1cfe3e540318015245a1444166806509420c8c2bd836102e650b21b4c04500e21d34200800b096a0dac1b480650d3a3aac698922c86d71a747ef436983ae0114038874d0206002c6398259147e4dcc34e915f10ca082c2988fda84b3095c12c42c9808a01c43a6817d8d362b2a0b0cc95077103a634d8e80808b03a40059285059231cc022817d0d1a05846a342c9801603a40228c73024b1a34092938a808b05f4164804518e6172c63f819b033a0f020f1cdd90d1a375a0becc73059205f46ec836b24a6002a0e4c0ed004105f61648c73008a078c074c2c9008a075c0be8629096a0724074417d859231cc0be836886d7002c639868d0249078e0eb90bf03c50d463bd85d8859301140058c7305920d44092925f248a082c6538e130d3a11421a8c2c9008e01140058c730d2e0d4417a92af17fe11421a8c69b05920114639820b182e384a164c045001631cc164812524be49143318351085237321a8c12524be075c922878f09420d840118511059a082c19185650af60d441b585c5156d0dae1b581250f1e075c0b78a3f17a64aa21b5c2cd0aca379c5e192a886a32f7c9548e38859301140eb8023001631cc16482f524be2d9495785ff0bf21d043bc86971bb50b2602281d70046002c639869b0d2e37345e78015059a500492242958ac2502212cc03b0aca06045a382cd17ba074c11282f283c710640bb41d1a8e6002a022c1d1001651cc02241d198e607440f18045096a01942798ba11c2614342af85d3052a4e4c84a801483a310040f18045096a01940058c7309e62e840e888630d364fac12c81250bee49143318bed1c7a1d043a991630fd109660058c730d36049411e41e3808a31cc0f180430592096410583cf06331a6c71c42c998e610040058bcf1b9a0b3495485630ac23854a04869708650966200800b18e617dc2fe92450cc61d043a98779085108f69228ad283c731cc0058045080249bc5df81cb1a7107467fe9003060646ec0054189870206249d08111003614848198516839700d40adc2e904790116022800b02b617f492941c98296002a0adcc73001638fc0ad82f50d2e4abc721415b98e60de471f40458016056c2fe91c3008a056c00581a58bfa089417491bb27fe119c646919482b7011425a806518e6056c3468dd702c30dac014900b0fda0b249da8551264d056e0058c73096a1a340928d47006a056c17a80db054a0f6a0adc69518e602c63468e14808b31cc02280b116120a9c71d40b1801612d403280b1250a100463986950d222f3c1a840b1808a010c25a806518e602c471f83cf1c721a442af84271c8102c6200800b18e62c243468be91c76143c1bc869701a60bd412c8e4303920a5c99d404580160114058814b016203446398368816331cc6a48c730016351c94281ca808b31cc18c80d102f9002e63980b102c2002c25a81e300ca01140ad8e090416381434b8e0b034a4912022c4b503c601940588c7302c2002c69e81d104161a6c6fe80d10089078e0588c7302c2) (ReplayFast.packedGroup 6 0x5e411dc0a5065e115425a856502f62c2ca0a831305c6199c93c81670cd217ec2fa822907de030c38080b90766124c1ac4179814a12d4059408f9ff6023a059c31305c60d9c64886690166199a0a8c1dd1ba502ce3b180b906b102960529105041602cc005817917b22f6c05281510eb20bf43c78197255e17e42ff91711a310546059800b1c6205e405282591bca15746f9819f17b23844571882d02a21fd43f787e70ff2293414d8dd3064638da0bcc0b3001605e46a180a51c6200ec25a80290476374c06f84d70a5e0fcc5518a251bca04b4a3d91dc82f302cc00581791c6108ee93780a482f302945ec8bdb245a0a046e940a58166002c052823b0aca095c1668e7b1cda09242b282cd1ba6095c0bc809c84770294059800b047638441358e7a8493002c6ac8e9b0086105211dc0b3014a08ec639824884d70c9c5fe8a448493002c6e98e031a862f6401383bf041638cc718913109f61f2442893e70c061444866423b814a02cc00582490062429c057820b2302444c1778e5d1cda393c0e68e9b255e067c16a823a8493002c25a8dd317b203d61df851104920c9c17689030776178418f827b20ca1a22052c00b014a02cc6398e10814b13fc059800b04d6095c05280f51b6a3d7471880270506060c44c819b15ee415207ac00b01ea060c17790b720aa066c98590ec81eb380c6a1802705064d54907923e814b095c00583cf014a0edc0058ca71be50296052800b02f615945858e3701ea1a6471940f5801602945ed817b0aca2c2c2048c5b10b21fac8769003080e05a40cd830300fe45ec34180f50c221b1c83c87530cc509ae05680b304d6109c1be80b304d6109c105800b031e10cc6da8f5d004e0a0c91f87c91ffa1082219c0b3084e063c02384ff241a00443b0830326164042135c0ad0166002c213918104160734219815b21da1f9c3ff826a8867002c05984270062429c057820b015a46040e68f5d1dd23ca416a819d040109ae01890a7015e46041778201255e09aa213c00b1bca0fcc1058e30879f38c41dbc031195109ae16a8ec51df63d8c0b7829a840300c4100920c847708ec25089e115da0bbc070420185de00c481e92af211608ec576415b834e0802059c00b096a02cc0ad826b076e082c1e784270aca05eca0a8b0b0a7e052c21982ad1d3614bc26a8b5920764a6c81c9035109910ce005838d05b232cc057438d805a0e32213c3cf07b7089417483e6879f082c1db826b02b602cc1ed83ce87e7011c1f943cf879e109c00582d305ae0b647ae80af18b61d645958852884f00b44f9916f237e1f5421385eb060621442b2817b248a059c5bb807f0c061a0a1edc00b084a00b44f987d50fb2214442583db1d3613ec29793ab141a12c425b85210bd604ec0c586030222491433186eb25360e141e6865487b7002c0168425237e111c18184b507b600cc09d818b24ce14e421943db89d64e9c1ed443393e61f54428800b18b64eac8b78b771a1a14842f58603258633721e7c00b079e3a72213c0470fb2212c3ea8ffd0016108c60c8fcd0cda3baa212c2d305b20742211cec50cda3d721edc2530d0a182499043b781664b1c13542ad9d3a1c1c750426b82b6025c005826b055a0f6c07083b70416108c0518f2921423972211c4b509aa082c005842304b207344f1819f034e393a211c02d00163a6c97982591dd10f6e135800b059a082c2b2926f1df63d748698ec4855b09ac016815b0166025c0058427077e03841db85fd055a49143c786670476128416989ef04160cd42ec91bf143239742e08e9a876f00b40058efb1cda4bcc65383db1d890e3690b91be86470b342b192450bf217fc3bc426b84d616340ad943b0fb2212c60c87d5105e0b5c00593ab0a420c8c79583d5076e3baa191c26b0b1a056ca1d87d9109600b425885eb248a176416b93ab0faa214404b800b141a08ec250832301c22864a408e5d0b9a3a82191c423077d09ae0ad943b0fb2212c60c87d505ae00b404b800b09624eac2f5924504163ca47e68d0b1fa20efc23f8a0d01c23a6c2508bb10473176450c415b801632c4059845502b608e479f922d1cf6011c1358f8718b6214c42c88490fd6471c336852118d63b42135c00b016611540ad8cb104723cfc9168e7b0a1a33cc12b855f0ba602bc768939302e22f0211cc15b001608e47c480b31832211c4278ffd0fbe2a2c0578cf3258e32cc7c38e7b1da2011c336415b801608e47c480b31e1209ac79f8035196211540ad426b801617bc2bb817302da02bc6598ed08473002c65880b308aa08e4784826b1e7e17dc2fe80350cc61d4c3a086c703160c8a135c00b08aa0efc73d804709fe08e47848a0d015e2a2c3ea8851084a12e42978f86847332c41058f8704723cfc2fe92a90cce39ec16989088473082c7c383bf1cf6011c43b82d305b60746a2480ae8167002c1358d9900860744784820b1f0e02cc7c492811e7e096476893cd02da0e320e8c00b04d6366402180b31f124a0479f818b04720b4c1058f8726aa2164843803b10a6216442487d303a20ee211cc00b13e64eac3ea852110a21fa49aa8f868167002c1358d99004a0c5450680af016608e416d8a8b077e4eac3ec8e7b20ea33ea059c00b04d636643148cb1062a3cfc2fe92a90cce39ec16984ff016627ca135c00b04d60b5c21f925d13e6)) (q (ReplayFast.packedGroup 6 0x1564430869b06250d662ec8af4862713e403183131da63d040ce816f1832211c7fe87ef215d0c4e298886510c6212460c8ec102de225213ac05500fe095c105886126ca09d479885bd26ca00c47bd839504163cc418983fa84eb1a6c13a4313991e225213acef5196e3c2a12bc07f26ca01547bd831304ea0d6412b841b06e239449e6915f10ca14c41058ea286e30dc49d48e4684af4d947bd83590a12095c72893cd22be2194298827d1d45095e1b88e4704ae392a1b8c16d0aee08ec2f781f886b300b472a8e61072a489442787df287619cc72b841b1cb109d6189807f26ca142402a827d1b96375c2f7802f04ea3722189c20b06b201fc7bd805506260dc450693651ef62c3427c8a3f1372287c11d85311fb61a747c74371941a13e41b88421033a05b44dc823b06ea4ed2210c4f91d863b1c0b981a7137214c2189c35900fe3dec9b28055072a108404a8f310626106c786842790e24872189c3951e3228fc1894421941a0dc477e8ef702e2101e9ee937286e300b427c85ef05464abc3a68b9886b3082c03f8f7b26ca01540e6834306b2025471c8b0d005e17141b8841b01c227a42ec83f98e720e421b8cf7b1bce28fc44a8c0286b3015403f93651ef60d0c1ac841b075200bc2f7869b0722384a1acc3591c0a377c6ff824d8a6205bc1264359805e17bc34d83911c261a5c5ab8e3c868737dc34d83431bdd0c4e9ee867284af05cc0f04213805e0fe209ec0330391022e425813c80ff0154052821301163d547488f1f00fe21840188f7d214e082c0578fb905aa069c1778201287a0732124ca7d289d01fe0528f1f1d22389c1058fb9034e0a847718cb3015e01fc0b98a8b22da3df2045c393011508e666283908117015403282130c5202940458e6b1ba2287c73c82d728c213c413e82568117029402a82130492380427c80650c5251841698a1f2892038411c407f85c63244159831306b2117c93c8011002e4abc333807f27921a0c320808a8493019412485cb0bd6082c1dd924523861764250836101c228621b3c5cf0b8a3f12124c02f1e3a3a1a11cc065255e082c25085cb06c208e2109c055014a09247aa821310c20bbc0c980a51efa3c7c05782d508ee082c9578fb90bb2128488f4213814a3c7c7dd8e911c4e00ac1b38f7d01c20a1416b8371015e0bb41094371814a11dc0b9809f0fba1f6c40e87ff0d320d047df830306e23ee40d3916a86cf0294677829e849302941248323812a101c1914249880e029412483671cf10926203805500ca02941248f81084238ac17780a51f021a74334874d1f9110862e584f9139d0a0623b8ba6849331cc02a8065080e0294070842105da084c12482d70501092665982488843108420f8e0f05aa386a210c69b09f2383c2e58cc8880f0c4c1718c9124f2179c11590310d061434334866710521d1c30043efa48a3f22124c065014a3b3c0ce820b039a064c07084d513c5084e26a89fa80ab46041f7805526ca0144124841b042628349b28406849301547bd83ef26ca1424057824900ee101c2108e6d1e7e3b1416c817113e622843ea8521112a1fa47ae4421815e102474e8eeb02e219cc3ea8895082b082c7e644098bde0b6c8b744079c66384434c8e3687df0fbc02a93650a12092403b817d1cfe1a7475543ef80aa4d940288407141a106c10983ef083605f2109c759032233cc7bd92450bae124453087b50f721804534876d088a51a4109440780aa1424124807709f24d94203817d012a0c6c4f9915f10ca487410593eb1fb5101e0be83ef95a6385203bc07704a5092602a820b1ef64d94284824904d10a8e15192b6849349142eb874d093209243dc839d0dc21c52124c0db248a175c3a6849904921ee40ea86e114d247ba151c2db05450c6618c8e1284d30b8c6488829281d0156052805504d23a4420e80a51c4e3df4212820b1f7202bc4f987d5186a4f6c771426984d2029402a8407141a029420f840907de105434e8e98883f0c6c79e82d91e91105627c80a513e6457c43283ef243a082c9f58fc487df175c1f74409a43a4eac8e78f7e880f383c5eb840103160d7e543869d1c5d09a6052805504d2029402a835f05010fbe3a6807725390d7e052835f07de27cc1f9c2d328920c6a1f7c02d0fb2457c4258865244a12c474a85eb09f249149f583ce84d33df47aa8e2724ee3eea02ac0db00aa036c13443cf802a1a6c7e4431b85b60c6a1dbd0650d050d9e34d8e9486bf0254191c69b1e790c6e16b806285cf1a6c03142819c56096634d8e0e84af13d427c8e9284670a9401a823327f5092618d876d09160d7a11dd245255e17ac16982e681e7461c079802082f317bc17340f98aca0b32061c2db1e7d029606181930492030c052832f08aa218407c89fd02f1030e0529473014a106c0614169815a0772061c0a5065e115425a829f001605e42b282cd0186374c023820b1c6208ec2598df282a3171c5bf40c3814a0cbc22a84b5053e05e40618565059a002c31481510149030e1248179001602bc06181731df62d1c16d819b12b627ca061c047049205e42b2825309e2082c00580af01860b6c7ae8efb005a1f5a061c179001602bc052832f08aa27cc3ee87d510723ff480183030aca12d4171866716ae05a433485fb0bea0f7c39880c3083e02e497c4249814a0cbc22a84b5053e) (q (ReplayFast.packedGroup 6 0x399c0b880f5259e15da049c401008b082c42a8509039617ac1dc884f0fbe27cc1698669008a186c934407f80aa020c20d8f7b0a1201fc16986690cce1d4c2f58601077215dc2f188470d0a3ff418186bf1c8e05c4734407f80aa020c20d80951ef603d47238e6902e208ec0fc401d88020154052801d00fe350404983bf1aae13e42618d970d3a2e746d94201834e05cc0a8409380aa029400e807f1b5e024c34d8d968127080403fc4010a12076c02a801d0126351c1bb801d00aa024c6a38b5700fd024e284840103b6007402a80f903a2082c04941d1883a044e27a802b06360cda049cd9b0d3636f203dc20b0499007620080a5004e007403d8bd701260efc6e881131c1e0a0c53587c91ffa082c71493b31936378c032817b06bd044e0528dd1041638a420d803f17fe01940598e290aca16f433d9336812701ec00e80a51c560964100807b880214240ed807a811745c48d6407b8116007401380550226074403d80930d362b7c6e641d18b1a095a089c01d00aa020c03d80930d2e17bc34d822f047d024e70a809305a64abc5694093847e17ac11e408b811600742848093050e17bc3df827d1ba9022e00e80550106082c18c401d880202940e8801d077e022c31484f5004e0774506831b21b242743ec85c320ea2e7474c8a6b0029022e05281d1003a10041df862903ba283418d90d90fb241d41058e9314d63dfa00ec1d1014a007404582011f020b5c64c85eb0d3a0fba00ec1d10402044c105801c8403100414f41d181f214249d281d083b718543408827037b4e9412981bd04f5072e42a8509039507461f98509004e100486c87d9109612c42f581cba72e49aa089c20b022617bc11f831b120605f2089cf8f05ae09d464c40f98416095a041c5091ef6015c18e8cf70106432c883868708e2073c09386c081eb00fc64c863908dd020e28480828117022c5d74083863a0b342d5910680ff1a5c6a5405580aa444c03f805501ea03e410581130396020c76282691eba4f343ed87ff257a08ec7b14083822603d40e580550416020c07c936500fe0b5c0e88ee91f9a05b40bc41d1822603d40e5943b0fb61ffc3ec884b005a015407c808326ca01fc93b8eeb257a4df47ea41cb8226020c02a820b01f203d40eb936500fe034479f81cb05a60c6c68f83271b46006412786ed0dde2e2c0e741cb81ea015407c807f01a23b44089816d1e7e020c9b281791f11044e0418055041603e407a81d726ca01fc0688e031c6638446f2811302d62b8c3ac81cb05a64abc68f85d9064e080400c41cb9db6086c0e541139c6238cc089811f85a60b540e8411398323b6c4238009263903d6041936500fe015402580d101f2082c08f8efb1e1237cc4388f2b050a00cc07a821b004203ac52f8da281eb17bc7fc408380fe01540528cef01e901fe02a911300aa01fc04184010d360efc04a408381a237f407c8ec104163d049638ef502da4264298407f80aa444c02a807f0226020c0ed802b26ca0344109943b05ae1f648af884b10ca4894105853122de09d634e85eb248a3f6a109c02b042617bc76a93cd22be219429883c6842715dc1c8816d04163b4a0edc20b010600ac02a811303b650ec16b87d91096489410940c1904a0302109d365258e487479841db80aa044c9b280d1258e3c2c65b8f0c8107082c01781db00aa044c9b2807f01a2020c70a8de71c72067c2e284f503ae0e441b885150bd638844329245032e1d6442485d9226a12ba041cc190d36212c4338082840314a42c541db82264d9402a80d1258e076a089c20b00aa08040178401014a044ca1d82d70fb2212c91283bf243a3f02089c05501a2047c089820100fe10040528ecf279a0efc3ec86cd1f01080602a80a501a2383c200869b077e38aa08fd2c700a9020e0688cac80ff03e402acc73040201fc7bd821300aa047c134820b1ef62b8c20d80e1039a020a134cec502da380a041cf7b26ca020c0b68ed124ee3baa041cf7b26ca38cc6e98de51c6238442f7819d050a27ac4ed91ad20a627b42e089e913c615c404189e50aa626ca08fc20b040201fc7bd8213023e3b147018e6d05423d7208fc20100fe3dec1099365005e047c6e98e9d1c9e3a6c13480af083639ec9098009101109a66e9936503c23a7208fc07f1ef60804109936504d217bc08f8577083637947188e11033a157428183fb0536240c71b42699c663bac1508fcc823f015403f8213040202bc7bd81cd26ca17bc13480e1081202bc6f28e11033a0a1416a847713d6276c4ee811f13c109a603f82578a1209365ab8268840301fc7bd821300aa397477d8395049a218401890a704163c240578f29039a0b540d78200849b01541098efb00fe4d947958f7b1be60934571841b24ee3c22126c07f0a1209f402a82131be601fc7bd83951cba101c794421380fe4d9402a825710c200c48d6824d1ef6429c10581cd04ea084c04a8e7f1ca23a2c75182d50b8a067c177920d0aea2bba109c69b1cce084c73e42759cc21a6c72b424d80fe095c018886126ca015427c8f7b214e082c0e6827506260254586824d06b20dd21fdc7fb0ff21fc47fe90ae86eb082c7bd93651de200c485381190b960dc64348c0686b300bc10585c5072217ac922836109420d62126cf7b1daa3e3c1268062862709d403f8f7b04ae082c01890a7235a) (ReplayFast.packedGroup 6 0xa9401a82f5008a029401c81f70bd607e49ab843704b6179c341822f0115017605c83490d050116105801d00ba01149f9405d808a007492f80a5007201bc169809300ba06f40df405d80ba024a037c0450ccd01760de8122808b029401c83e5003a17e42ff8353014a00e40fb801d007617ac022816100ba0814803824701aa0874109904121d601bc040807d04aa02242c08a5c81ab00e410280b9003a02941f281f700ba01142f580d5043a1d0411980f327fe20a42338682846732ac665823317ad08763ac81f681e703cca044205807202940fb8161008a007401d86610786081488287590bd6084e1bc80e10136010400a82331c5d081601c84d5003a00e405281f70cc200ec02283c3040a0e9c10e4205803a00e405283e503ee198401d804507860174102821284670b648b74205958a007c1cd820480bb00e40fb8161008a00743308233146a191c12380b926ae1a0c13782bf00ba0e7c9ff82550e4e2b341f34233803a00e426c80a503ee0584022803b0cc217ac1e1823301c62acc1134233803a00e405281f70cc200ec02283c30466058628882cd02c22b22119c37909b22aac06f8ab301363f22117ccf119ea31745eb802d0721089e7dd8daf1f82050c791421d803e084a10dc0651e3d084e7e481bd1f01081609d939c83f30e9c2328461076d03ce01a82a9048e03cc14c41f7803a076e1748668837f3df42e18f7e837b1a6434e8fba82473df46818e0e811314740444093879e3efa045c01d05ea00e41a682328113048c2a0407983ba38aa01cc01d007201e41c485090c2a1a043918827274a17f41138089040a1dac132865525361b7c9e088a90d8d02262848615104e1a049d285fd21a2089c9ab836d0c761e7c33f80930556099429a805880f300e400e82e927c500e600e8039006a01e4284803900a202ac00e822724d246b42b185612812281201cc20b003a022c00e81bd0072022403884a08113142417a841b24be4e9453a92af0bfe07dc24f4039837a3dec00e804501120e941cb83a1074600e420084551752342c61b8bc9039e0afc0728d110516067c4ed4089803a0224045d2450e9a2b3a044c01d0112494c00e8f7b03b606fa044c045037a0074113878f0eb20bec2ff80e501161bf437f80891a3a34c434d8014837b00740de925283b70eac0ed41f7844e0e5c04541bd803a0ba400e85ff044e06f41d583a1011506f60de801d0bfe3dec11381db156a46b20edc6b9228a4ffa0dfc5ff044e022a0dec01d088217fc113850909be132c1464187a0ce40ec12e411f94321e2c51b40fb8f2a1e2452140f9807e072c9d9400f81f6003c604409b81361e5c3c58a42818b27244eb840f138102261c380890efa2872059c02d106d02ae381862e814f029c5a08b48814f029c20584031689029e59c83fd1679026e50e87831441024e3dc8765248d01de11282e904c501b60ee8e3280ab07747204045a8e6007600e8193003a015402282ef00ee01b400e819300aa00740498f7b235a026c135801c81270cbc22a80928137158c1778195154e00440c380e2812746b4284820b05f219a49d292af24d2186c58c406d80da02ca03fc03f17fd01b600e82f900d901de01b80ab0e92029a036c03728790116522801d80aa029400e80451eaa380c6c585091ef63b140368e6d007e01dc3ac807f26e605b477d8cf308461f8c041ca7f21b101fe3ea8ffd04fa108a03bc055003a01146c5806d1cda00fc03b8e031e7e02947aa8f7b1d8a009405781e70faa3ff4105842280db00740228e03141a0074052804500da3d5203bc045003a029407c8f54808b107400e8055014a01146d680831efa0a0c71380af05b633bc03b83bf00fe3a42041c0a5003a01147138cef00ee0efc261407fa1b21f6483a93a280ef0074022805500ee02947dd8e271b5a3df416b802701361f644258bae80ef007402a80a5008a389c0528dad1f7609449448e90808b007428480450c2a1a04413807717b206f203bc41d008a142430a88270d02007402a8077037a11541418ba880ef01144f3805525ae037c00e80af0a121854413868121a218a405281bd08aa2a2c3ee881d05b60c0c3378321068211e434f888d110e01dc4fa89ff056e0f341628a0907ee284203bc60f0c1608742ed8ff880db031402a808301ca142403b820b064e14248838687037e01b203dc05726b649ec0724045803a015402285091c6601ec708811f0592350a022c055008a007403f8d9907b236da03fcf7b1ad6106c04180af1ab205c433987d5041622546da4045803a015404981631ef601142f79289250249dc2bb8e7b047e00f4768816d05a60c6c1dd9147258a3c241ad81f70375011602a801d01263dec7c48eeb28761f547fe804500fe3a72022c01d1a220112049c41b015e0b6c0418f7b13e61f543ec8ffd10962ebc74e8eeb00ff4ecc20a401d80aa0294200801d00fe38046c480930c520efc735803f03ba283479e841f21b211bc3ea83350615024e052801d064601fe200850903b6007403f80950752015400e807f1a7a02540418dcb007e024c0e5c02923a5024e02a801d00fe34f40418dcb007e3dec6ef866d079101fe284840103b6007402a809500fe0c2402a80831aa23dec6b1841b1b0e05c49b987d5112a082c6c6407f803a01fc7bd8093012a2834173869b1d82))))) (q (q (q (ReplayFast.packedGroup 6 0x3349768066819b1dec00e84e308321d7420e80af08f6171c0b990e1019a048c0e2816116462a54619858102ae2c5c59b8403163505862b280af05b6094c8d1850b1ea9048e0918af0819b138c0668b5515b62be40ab81f516960ffc5a14123815e0b6c8d194051ea9047e171841d003a02bc07d84190eba11ec2e3877b06a200742718b5527a22be40cf94051dc5026e00e800d00ea001c20e80af01f61a2c04d40ff8b02076a04dc35105c6007420e80af01f61d7423d85c70ef6138c5aa81dd0136374a07dc47b0b8e38d40b993730fb61ffc5d3819b033e4dba06ac5d92161026e0d3824915f101d60068007003a3cb403a8007001a22ac3bd801d1e5a10743ae85d90b7e0074796868b0ef602bc04d8f2a819b138c599409b85c637cc00e84e316660b6c9428efa80eb1a4c784406d90aa3402011c7710e52094a006c69d0046001c00e8691001a31cc70b400d8d22170c00e806d0136035417c80cd033202a449f80cd09c200343bd82f909c61dec03a811f07ae513c987849e81ab02b400e817701734a840a1409b9156007434b86911c7e37642e1806d034e4cdc6a482b30836388c23d800b1c5a4cdc6a48033138604b48888e8680db22ac6fc40238136001c00e869100463c3c0058f830a161074031817326e61f6c3ff8151033e0e6476b40238d221a5c27a85c30046007405c806d05a65182036c02d01aa13d42e1801d01f605cc03640fb801633947d08fb30a1610ea06acc2f0d5502e60118c6f00ca3cdc285909f05a610ea04dc0970b86001c3bd801d0d2227647408f0f01c201bc00581a71f064cdc6cf84d300a2400404d841d00c608048368a8a80f708040b9844280db426c9b9400780da001c03d801d1f9e02fc06a407b8d3a01b4003801d0d2202fc7c84073883a02ba036c06d0d2601ec00380ff000e01b403d80fb083a02e443f8f7d012202bc2808ed100e615740b88f3f26321f5442888050ce2360a07fc0bf249a384207dc8550a1611543bd801d017e01bc12980c78c124e34935407b8d2201b6003801d00da03ec20e81231ec201ec9268e3480f702bc16a8479003a0cbc3bd80c71b7216fc03d40c7815e345c68a80cf10fe062c195813b1dda05c40bc80ff1fa501ee04b82d5065e017c141925d21b23ef43ee80570a1620741a0830300f607cca0380c727b23bb2091c41d000e21fc03940fb8d3a01b6003801d00da02fc7c5406d800e00742e184f5083a03ec05c806d0636427a07fc2b501ae03fc877820e81f7001c20e801d01723d1400e84551982002c7c1850b0ad902e605f800680db493470b4007803a01b405c800701e73f3c06ac6931f0d001e57d80070d26001c05c806d0ef6115402a841d00c6384479f831b196239ec22a8501003a27cc3ea8ffd27b63b440bd856504a6144c06a8051168e066c05a830302ce0fc463593030a4e40a409e40d59cf638444f987d527b63b446cc90e100f9001e05c806d0ef6007468a8f8b1d3e38d402a85031ec20b5ca1d87dd0faa202c20e80af01aa4f6c776856504a6144c0288b4703362b84003900f1fa6134c019813b112e05d206ac01d1d3e3d84a1d87d920ea00b45fc8db88143007405040b9803a01b40508691017201b400e91810d3a170c7408d9f266e066c0d78b471dad02e6036801d01421dec200805500da0074348809b0d3a074470b40a18d221a747c8409b8d3a3d12036d18b00da0284718801d1c6a1d745ed877b065e115402a841b015e026c0c582e30cce10ec33485f50bf6182428987410d8e149c94c84c109c62b1c596840d08222d3c3f98b3e814301b400e80b901aa007434885c31bb22fa407980a11a9103ce99b80ef833606bc1e040d58d2238ea05cc6970d2238fa050c0db0566062c11a8bfa80db130c036407d892a4362036c77b065e115402a807d083602bc05c80a10d1601b2050c2db003a345c74f8fd3251236e40bc81711dda04ec8e181bb01421354028813c817300743bd832f08aa015403e8f610d160252052c2e3087501f6261807c8137007471a868b1c6502069d9887d270d01f600e80b880df024c052806f1f110156555805480df1a4c7e9405580aa00740ed822527fe0ba48dd872708ce0cb41d683af0736199c1f3803b159a0baa02ad28505ea199c0ed809b0eb20bd400e803b23760c34187935100e603540bd941500aa124c03e83b280ab05ec9a89415061e17aca05805500de09fc040829680df137c037409b83b61d6417a801d20ee46ec039803b01aa026c1a6807503fe2d1a04dc2f523760074a05809b0696137c03780b900d9035680383c281731a5c34881dd1c7d029634586991f15024e34e817d0d223e52045d1bb0113177c6464081983e1efc5dd407d9a3a34c43468d3680eb03ec51b8783146501ce17483d0803f18a400f406f8c5201ca02ec28f040d00e681a8186800712d40014013941e004a00ec01d05d200e2022c2f303a900e600e921b00721d340fb4039814a00e41f281f7003a01141da805d208243ac21e82032116218492f835509b217ac0fc807d093e089c1cd801e80bb0074937820b003a494c01c81f7008a1d6400e8661007607e402e849d07960f4c879405d814a00e40fb8741008a088c00e803b076a017403a836900dd01d61f284d900f22b1400f8ee5281203bc03a407d8bf217fc1a9406f803a) (ReplayFast.packedGroup 6 0x3540ee801d0d7a18a40c181c083ab3d2c032418383ba00fc0e586bf06060fac31486bd003a46ec0de40d583063d2c06a4183830607d400e81f28307002c0ea81831e9607da0c1c00b1e96060a0eac00b08aa07d40ea81f7803a38b20eac55f0ba6141c86b84f903aa074c181819b0b6616dc29981f721a213e472191031f6e4faa0fbc76720f249120facf4b00162d5c3488e2e83a713e499b911903a647020f9c029278637e20edc267204e091412941d5807e40449a3803f00520c9480881d38aa23ed43f141d18d1a39fa0e2d1b702be3d2c0e241ad96ae06b209ac16d026907162858057280a4bfc1638c05094a224c0e7415f8a1650141b2815f04a506162eb8a8709324cc2090d439030a0c3c09041c188561a340dfc6971d5906f63ab8094814f12642eb87b50f7248eca2680a6837706ec34692dc8377003472041218242074a0d9c15b0db505de27c8176835b1a446d94187801636c20c1c68d1c55053e3fd87fd0fe241d4873814e82f700747294179803a3a5a0b2c01d1cc505661c08a9d02ca2f745bd81b30765003e17f90eb006a46ec11280890bbe003c20940198062483417790270cd21d1c300801919fa119c218832d02b2013c5524085806a0a64042417789ee3a020b3c2d92539048e27a812282c33ffc3bb409b8066026a0abc5eb011501ce0ab80731e96001a0abc157003a01cc0b0800b0d223e0a0b0c073000e055c8c08e1119e6018c0b091cf1141055e039869d00e6001c965801d02ae1a4c74f415780e6001c67980af2302055c349801d1c6a3ef416c838c82af01cc003869319e602bc2e99181003a3d8471a8fbd05ae2a2c02384ff0faa2b84428819b168e3bb40b8815682730bb4971411b80163802039d181027201cc08d8f4b0016005400e86951f95046e08d813900e63d2c00586bd1c1d046e0398139080200740bb811b02ce033a08dc0510a0e02ac2ea811a82ef04e4005801d02ce05d634a8e2c82cf1af40394139a30201cc09c85f10029046e2698ad90236507a09cc073027217c471b413980e64b2c67980af05b217c400e8fd71d420c147a58138823714dc29986130c32430c08d82f682c305c42144157a76e4eac2a38543149504e67df8e3701b23a82039d18100e5033e34d8ad48153002c716407380e602a40678015062a2f3c21c40cf815201cc00e80cf0802062c34a8be901af2a1c72140cf815201cc5ec8e3717b610e2054c073003a02a47088e150d1a385a054c0730152007497d8139019e16f428a886510921d342eb8b5b09fa4912067c6951c7502a6039801d1c6a1a3c719407380e6002c00e840101ae02a4067887b173a3f1490e82d328922ac2067c04b019e134c42a911a8153035c00e80a902ae0052054c07301ae033c056801d00be058443d84f709ea02a47ec92770381058600e8073173a262206bc07301ae005400e816109ea2e7206bc073003a035c0918b9d0d2a3f720b0cb9d024713e45d940d789ea16f490e851505a6219459587590e9a2ac2039c01d00e6035c00a8315196210e40ab40d780e6048c02580cf006604ec62291510316499c13b84d30c9e14e49228d1d01ae083c5ea81ad22d1048e039801d0246055e2eb874d13ee012c0678033027631148a8818b233609dc26a8b0b248a084424684970a160d145f2805880e7007403980151fae3f4468d8ea1060a01547b1943b0faa3ff43bb92d9033644cc777407382ae175c3a68ee11da22d6c957852105a602cc0b8807282af4914212919082831a6c7ef408b81164a2a091c01d130d047e16c80b281ff06bc6f240fb8aca428c29080c38302030a07bc029051101fe03f8dcc81e7002c70740d580163742066c5c10a0615740b783fb180d030e8268bdd026e074a026c5d7233601348a740bb844a4b8a054c1411fc10136027804d218502862698458813f14a4146409b8276270a03ac03109a60324453406f85ae5182006c06f001a0074079806f001a0282037c8ab001a001c0378f291c62107408c847b00ea173404d4075801a01bc71880071e52107408c817326e61f6c3ff801d1f9e3ba48938f290336067474d8419280a3ee2037c00d00de007403a877b000e035408c85cf08f61a4408c8e3b013700b40b9809901f61f6a037c00d000e00740374075801a001c00e806f0b9e107408c847b0d2238ec77993cd00161f6c7e187ff174e066c0ce94051d4901be3488f32801b31cc00640678306159407b80a9216e038c82a80bb04a5003603380750b8e0034003877b01361d74037841d015e12841b0809f0d263844169877b06c212842b28351003a055a04fc77b003a138c5aa8b230d2638440b982db157603fc79f406f800e003403a8067013601bc3498e1080df0034003807500ce026c037841d15c60b4c280875d0b8e00b404f87d5105e43143498ed080df026c3ae85c70ef60074271841d015e12841b08ae316462d5455d806f0d2616049f180c31c21026e2e3877b003a3e2c71a847f01363bb4066811f024503ee3ff80fa82af2d5483b929c824700742719449015e128416c8b22819b00747c5809b1dda11fc2e3877b019a047e16989f30fb61ffc06a80af01f743845d340cd88fe1deca2480af094205cc16c8b1f152216043bf8b2081374af483693cc80cf22ac1718007001a01d404d811f0aca007420e80af01f6)) (q (ReplayFast.packedGroup 6 0x134c0c3408f815a00740478093021606ec0898f0f037b21c434e8f3b003a487435e8f3282271a540328f4b083a044c78541bb815a023c261808f015a024c085802b003a06ec79b9225109e1f7c545841d1e3506ee0568b29011d042e00e8f010d1a1a540ee8ef48127023c056804100e6130c27c8093005a010403984f9015a07745ce841b054502ae0568b28812700745ce81bc811f024c006808f003a02ac7808f331e7616f401786b7276902ae055804110c207ea055c093011e00746fc86951bde003419c40938082023c032809300a2100428380ab03b60194283804100a2134c26786190c262b6429985370156100400e8df90d2a1a446f7810b1bf5024e04780ad003a01041a18861003200740be80931e71023e0e980ad001a0104039886101b6100400e8b5703762fb40f1924f0a260c3c18684d3011d061e028818683a70104039886105c652145ab91c318620f9c3a9822b0c0207140e9869117d907b6020919d00e5078e0208861080202945ab8bec83a701040398861003a2fa40e241cb81b600cc09d83110316453c1cf939e838b010403982b30486036c20082e3290a493c48682b1061e0c3400891f2830f141c2678bef099905860b0804082eb39348538c291d0905660bf815882c30a9406d808d811a01020afc0512565050e99a8de881df15941b540e3844a0b4412d40d7a4a6500412940b98ba6175c02a40b5985205ea043d3cd033a058203fc565030203b401d8bdd23ca325c87280f107650106639804080cf142c1cc4041883a0074033807f1a9201046d482d9010e357427c8067003a2e7412f909e810f007403f80671a920a9c90e8dbe80b70bb41dd8013063e48da00bc01700b60b3c97082ca80ff1a54020406798e6019c03f80b5001600740ba4067883a035c05c808700fe0cbc0148f4b01de038c0a184b10bd60bbc1838b3b00ce3e7a0a1c01d1096253443381650a623a92077cafb01af02e404380b500fe00746ec894d27da1484077801d0fd207ca05cc0b903260a9c05c8855010e02d403f801d1c76035c6fc83bd0285035e0c88401003a1a6c34e80d71c7d02e6639850b017204e69ff91bb04a6119c8e640b9816a021c00e8e2300fe382414182d5047e17ac00e869d0cc61d3472140b580fe002c00e80b501721a5474b815f082d04661128139187902e603f8695016a002c00e82a710f62e7434e8fca80ef0ba49ff91bb251601dc18f8467189102d603f832f003a046434a80b505a60b6416b815f017102d634a8029003a43643ea87d922be3ff483a8865016a061c0b285311d4a1af40d64187805243643ea8ffd0fb241d405a93ab0a421a5400e8186835b1a747564187a43a1fa4752411980fe061c043850b10aa0a9c08c418f8776094c172829482330b64169832f003a1a6c34e811909ea1ecc5ce886527022ac208ccfd9002604620c3c07f193217ac04382a7003a1a74922921d1fb9057e01484f901770ccc19d87e1225102e673980bb23c502d61f086be810f1a5403f40418172106c05c88ab003a02e403f80410016061a020c18f017201fc7a581ad016a04646d4815f16ae03746aa80410bb2021a05ac07f0172063c7a581ad02be0b8c5ab80dd016a07146a440b58396048c05a8dbf00f6371205ac17326e61f6c3ff87d51ffa1a446e085c5034e02d20e5cd5d0d22357a0d6cb570d4d061e0d68186816b02d40f6830308e60d720e2c6911a95063e05c918b031d06ce0b88218831f01fc05c818f036600345ab8d4a836702fc0ee801d05c64abc1d8418fa90a01fc22a80b905c63d2c0c781a18abe062c3f49303214a149c3a08216831f002c5d240b998e602e20bbc1a70b8a00b49e7909f072226e4060c2d30bd605cc21740b980fe34fc03f801d1b3e13dc10f407f98e602e400e817701aa03040c7807f173a068203fce1300fe37ba0c7c1a1003a03542eb874d173a3b847098de1162a3732060c0b902ee002c060818f1c1d06be0b9875900c5063e00e800b1f06035410f40c1817205dc0c780e503423f8402b850b02ee0e64060850b003a0eb40938fe52796311c922418f817205dc22a81a10316142c42a85d70e9a2a1c5ad8405013e178c9224177835e02e40bb82a706f905de2af801d031e2edc86d8b0b0a4205dc00a93ed1096523a0d7c01d001602e40d78f4b1f0506be05c8f4b0016383c35e84348343003400a40f9807646ec03b837f0525035627b84f51f2102e605c81a1017200a422a801d054e03e400580d510f62d5c1b3851510ca06bc0068182835f002c0068e2e8307457c4249373096205cc2f586ab008103e606a80bf00c9035606a80f5803a071206ac50b10aa029205cc0b905c24d2405cc45501aa02e40ee801d024603e406e80f503062ca473185310b8a219484f915f05a64dcc59581730eb23a320c2c4df0bb2289a0c1c01d0d1a3a9207ac029007e03d40e582d3238227540cd84b10bd64d740c18b470365060e00e868d0d2e3f7207cc01d024607743148b9d038207740c180f9003a048c01f81cb2382066c1f58b9d0d1a01548998eca8307077401f81cb0d7e0c0c1f5801d0d1a46ec7b340b981aa11540c18dd5030a02e46e44185803a078c053c01d1baa00346ed81850e9a06445e885bd014e373a0c1c0d5001a2d5c71e81d3033606bc5a38dea81df38ec07781d281ab) (q (ReplayFast.packedGroup 6 0x1fc0478073084e0232007c041009e052c03f84f70002024c007809d1e9601bc737409d80fe002c27b800100de39aa007c001013a3d2c0078e7c813b002c0008e7916ae1a4474c409380020104047807303aa397a047c4c3009d003e006800e80ff010403f91130d2a010403f80d1011e024c2e5804b09ee013c2008bcf1c260274269850b15b20a742958619112e309c28a8fb11bc10276020807f01a203ca049c2a700fd023e020807f01a201cc027806500ea040203fc07f011e024c05384f70b9614544368801013a010402784d30215027602080310016075c0008e791d2602740ba40a780fe023c04980010461024e0278001008221849428dd51b9600bc9508390811f3d2c005800118e6374203fc001008201fc0398c731b9101fe0278001080201044308dc900fe029a046c001008201cc72b407f809e00040208861177e07146e4404f812601fc027801d011a38fc0008ea9008203447ca800b1f8e142c69582d7011e0252049c01d009e01fc02080011d5203440468e3f1f2a4eac90e85211fb21a749758fde811b013c03f801d00020234754407f80fe03a4285804f003a024c005806d011e02c206ac01d01aa01e2058c04101a202c4016801d054e172c08d85ef24ee0354854411b803a1a6c7a240e9809e007403f8093008203440058f8324ee3d6400e800b008201b402e40b1808201cc00e869b1e1d01fe000801d009e024c058816501d239cc0278001001605e400e8c1b0802172c08d812321461454290886500fe457c9e6817a8237013c07dc00100163d2c0bc40e98002007401685ef07223a9435e81be819f0a941b440b183da000400e81c081271a6c04940ab80820344039801d222637e2049c04101260344027801d0153444c70b4093809e000400e80411bb22184074404f8d2a013a047c1390802063a03cc02d0b96518428a82d310ca457c59581af0131013e03c84f7011e013c01685cb14ca5182047c0412226023a027c04f0161023e027800103a10236889804080f301040278073046d013e000804110c21a3418b4019846a466a007c04101a200045ab8f4b1d4d00060208019029601e40568001012e0104007832f00e6038427c946105a6013a03cc041001e0cbc0398079003a076200fc01d011a0102007c00f003e007403c8001011e3e540bb86bd02f9023e000802d00f2006427c8401003a3a1c432813522be21249b991c726da05cc2908ce500fe3b7a00fc00f003a01e4020801f011b01cc787401f800200b4020805100f2006427c801d25663d2c79985bd2609003e00e8079001600647c1801f1f8d00060208001065e0064056801d001e0104000832f00e602b4055400181260064882801d00f2385c0468079003a2fa400c84f90802023c6fc8e8710ca218c4248ffd015217ac25684b10a42000403f81428153007403c801905ea38fc9ae92dc811f058400c408d80f200740544079811e02b4046807903ae02ae07080ab009f010400c8035015a100400e91bb044a02242ef825b065a0eb41d7804f05a20212047c019011a023c02040ab85d20062046c0ab0119024e00c814b008102360208861024a006200fc4d500820a948dd938b16ae0c3481a801e80f301e40468065012e0064056804101260384050820c812702ac03c408d8032010403980db0119023e056801d001d02360a582a5011901e600c80ad003a010403c8073011e003c070408f808201e403980192082040203cc01900820a9417a807900a2089461e813d121901e600c82f500822184152800b015a019406d933b250a00e4717807909aa506a00cc019011e13e4067806f011e006427c8093019e1a74094811b054217142c681d7015a007402080fb1d9504a600e806f1edd046e27c808f01260064067806f003a1af47b34113803a01bc7ac40cf8032044c049808f001600747c18f4b02ed0066067814100820064269808f0126046c2e5800d0226075c00e81291c86176401890a706f504a6049811b025200bc04785cb09f21d340c1888b1675060e049811b025200bc047801d07f238ea0a0c11b001a044c049808f003a3d147c88015005e0fe2067c08f0126046c2e58113001613e400e80411c5a3e0c7e18031214e069c7d08371120e3b9a00cc08f0126046c2e5800d022613e4056801d0082145443288490306033c00c814083073d1460c8f9482373d2c0898093001600747168f830d3a046c7e541138226023c27c8187001a172c016909d0a2a0b4c4328b2b0e9a060a0c3c1130126002c056801d03ba1af434b8f4b1f95044e020886101260074089800d16ae390a089c04110c2024c00e8f4b0151024e34a81bb030e024c089808f09f210740e9c31b28c106ee0558187830e07ec34a8691030e00543a68093011e384c62f8238830f010443080930d22023c5ab8e3d254208e2049c0930d221a540c386bd0029061e05580938d221a54020809310c2005408dc5d10e9a443a049c0930d22023c27c85cb005e3d2c0058e2f0a2a4b9497540938abe1a4434a868d0016100402080950126218400a8f3d18f617442838a50812710040208dfd1796046c0498e0a82ef13e400e81771f2104a604784f9003a01047048f670062429c2e581a71ea20dc40944113811e13e40bb8f408217010401890a703ae0bbc95785cb09420d842ec8b4c8127) (ReplayFast.packedGroup 6 0x141422a81d3150e00540ff81ad0b7e02040b08b471966066c18d807c83ff00942af85d3194107f60f980250c5202ac0ff820106021bdc19d90d883e701cc05a821904262a1c34980e88397008c028c62903ba001a011c00700a2017c01284df045e11540d0802301424a2409441a180024962011c51900450446171810e8047062c02f84df0cde024c1718b570152043c058875d0b7e02040be8b870aca2d1c91d81fd0045043e67994850341014600380510142035409492770466000a028c00700a201cc0a080b524ee029a028c007065e1154107805104560502028c18b0cde04ec06d8c590222072c11880db00a2062c09d8c590066003411a8137021e006c0f989c5249108d606d818b027631640f9800b0afa30c2118c18b0276036c62c81110066499c26a85130a721c7c52e810f0ae2094a0e5c0db031604ec62c8cf30ba62b5c18881cb214a02bc198834f03e60b6c5564111a0ce1c3c088420f831619bc04a80a70462024c019813b00160c4411a926718b202c410780a925de28b4383875d146226ec52185470e1e28ba119cb570d160632118c0db014108be5f386f684572d5c34580e883df50348ed40b788ee0b541a0408598e6009e0038041010a023c01381fb00c300fc2cc901a804f009c0a5822a804f023c020809d016e07ec01f901b0262009c1418060816f02740eb808f01c208ac020822f0eee1f9c3ff80b70202134c0288f4b25b6074409685c10cbe07bc0fa8477120602ba05bc22f0eee1f8c3f28833109200bc62d81d10d2607d4922945525d50216003822b010a2d5c7a5800d03e90216080820b008201fc33780a516ae30c48e184eb0a2607d43a085cd20f2149c94c852b0b5a167c2d793b707da21640fb87eb033a02dc33c8af8806b014401a88af27fe46ec17480eb08ce02240718084845f066c0ce8b4703ed08ae046822b0d1e023a115cb57011a1a2c0fa4007800e058e63981f8800f2bec00340018002058a113c0010559088e000838284430004571421f800244aa10ec001187108660008ba8842f00047e9421380022eaa106c001187502be00080ae841700045ec4207800238d2102c0011e59080e0008d1a8403000464241ff800232220fdc0011a8507e60008df283ef00046f241f5800238da0f9c0011a3907b60008d1683c7000468641db8002318a0ecc001181907560008f8a83a7000465841d1800238c20e2c0011fa107060008f28837f00046da41bd80023f3a0ddc0011b7106be0008fd6835b00047c341a780023c220c7c0011dd506360008f2e830f0004727418380023bb20bec0011d8905ee0008c3682f30004774417780023bba0bac0011ad505960008ee282c30004768414380023e220a0c0011b6d04d60008fcc82530004795412580023f52091c0011f79046e0008dac822700047aa410b80023eea080c0011c4d03fe0008f7c81f7000467840f380023efa074c0011b7503560008d7c816b00046cc40b180023d72055c0011e7d02a60008f62814f00046c540a180023bea04ec0011c05026e0008f6081270004645408f80023842046c0011c6501fe0008bda80f3000474f407580023972037c0011d3501b60008e9c80cb0004736404f8002302a026c0011ab101060008dd280330004750400f800239ea003c00f003200040c58bd917b62a1c00340198002374c00c8d43005201047088a390dee380c13f8c3d000252145ec8bdb05d20682020c0010ba6062c2af8bd917b6440c2c385270e820632003c0071c6d008e2c3907716b90066000918100e6374c159809b000201cc06d82b323022f645ed8e27031604ec188804d046a083c7188e3703361672007c001001e31cc6f9400f95f600046e98e33001e38440398d43051600a437b400f800238cc00c82f5001d00660008dd30a0a38cc70180191a8600fc013933d050e40ac71388990f923ff480883030045006606d8018806300046cc82211b59008e000819b24f23d2c00d8e3122f603fa00fc02316dd0066000903f1c660b8c007d2af0d1638da005c18b0031000e00080731e110006001804f001e01042698001053a184c285801d001601b420082530c1249aa007c031001e007c0058003009e00740208065108a052c0894065854e0006007801f000200740018041001605e4027832f012e01cc07080a11ce60b5c26980310b96518451381230ba206b2018c00f003e01041978073000600740de401f8006007c055800b003a01b4020804b009e100401884d300ea0a749e586190a56172c44b8c271bd2019497d919f1c750196153801e8063000c00f800b003a01048898e2c803f000c000801d1bb2000c00e8001008200c48538e8d001e0cbc03981650b96007c0918ea50a2a21b440089070169007e00180fa801f000c000801d001e0194740801f054e0352032c04f0c52287c020400f80060074020800f01a202a2007c003000200740208dd910c23a02001c6950006010400780d100fe13dc03c4003800601bc03f8041001e03440398426800701bc0078041009e0344039806509a64f2c295850b0006000443c807f09ee10040a5825300263bd42ac85650c12018c1ca92450ce600543ea875d0b863382037c041001e03440398695054e3c2a007c695001e01fc037838f0082013c0a584f70002023c7338e491966074a037c00f0082)))) (q (q (ReplayFast.packedGroup 6 0x2e00b80750016005c00c800d002e0764188400b802e01d400b81d90bae002a017c01703ae025c0178049044205b40c380d102c250ec3ec884b0115012600b801d0b820534048802f26e61f543ec87db10a2212c3ff8083030e05ec106818301a2051c0b09277031e021c0cd81a90346022c057847703e204cc01980490a16134c56c910704a6507c15c82c30c12199a024c21d02ca42cc8e383b90092148c29285ec8117487c1dd408785020a6c057890302ed020e00b801d00e213c4280807903da03440ea802b24ee004c10b4081830610640b2401f8bfa007a03ec1730165001e0eb800680f717e43c740718b82067c9b987d50fb620bc3ff8bf124662282015c073015e00ac9b987db0ffe01c452980b103c60172038c1db00ba0282015c0af0056079c3ec884b00e2018e0318077801a0712038c0af0056079c3ed87ff14a602bc01581e70fb2212c0398063001a0632031c12b2489016610384190201014e06881bb0832046a023c2050832086a008c8550a160b8c1b292ff280a0c7c0ae801108d2073c1ce811d024e0d8c9e58059188e1992022c2d9188500fe43893aa807315940258399168e060409e8bdd2646070c114836e803f00ec07c805300ed005e00e8017008a06ec01f801f00720754023809b23f21f2c0c5931f22be50ec1034047802e00740228039015a0f74103803b0376075403880af05b2055c64c4039802e007402281bb003e02b48c5820703ba0fac314809b09be0bd4314918b040e07b40c592af035e00e43838ac3008e02bc0b88183037203b407740478eb21122022c017003a007c039813b01b607b4188818b18b200340d7402380e606fa00fc01f002e0074102401f98e6007400f8023002e060c103802d25e63d2c0914023803a007c00b80470046064c4308017030606f4057804503a9011e1038183054206f200fc907003a011c00b820703764bc400f87cb02e6020c3ac80ae808f007400b8063073213c45a3819b0aca02b41038173005a4ba402381230ad6465c0614063803a005c0568399030206d42b2930317ba00cc5a38b8701da07b405790b11c4a077c61f85a50a4e461c65e86c7021a2a942168d1e80c315940768bdd00c101160ce80cc806b26d450b85471429009e08a8c9728b9008e00b81bb01ee06f200fc025227e026200bc027015a001c04b8023008a007c00b80970cde02b406a8bc9034e076c070830510e2036401a821a804f31cc013403d85ae2702013c41d00c600f40568027008a007c00b8087060a02b40708175044202bc019937308ee0b643ee868f020e20740c78165068209fc9834063803e19bc0568063015a009c01e80af02e64dcc3ea8ffd21c21dda031c17f05da0fa41948109176900f600f80ad004e00f46598062807b02b4013801f007a018e016816105424bcc0d68f4b01fd00f60568027003e018c0b993730fb61ffc3ea8ffd005a01ec00b850501c215945a3818103364ba48769127007a03fc00a813d1e961d348d99143018901ee00f804501690186878891702190116030801f002e01140d34061807e32043e5884922be04c4030801f015a01f403d802680fb04149b980c10771011600b8505015a0c14022800680f702b400b801f00be0df202acc43015d011643883e2803f007c056804500f6022c03e82f50c52005c04b80dd00aa00ec0408f4b16ae06fc2e081848117007c16e8055026201141128505042a0c0c165408982420b7a03dc07b003d02060a0866f0206046a03dd38b0bd6089416e82a5008a01542bb81731a6602ba00fc07d01023d2c5ab804500aa005c2ec807b0bde15dc314866f02d605b40b980af0eb232cc1dd858702f205dc81a84eb0b82007a03dc0a9016201ec1508085815e32cc0be40818102106c0574081808a01540b981e1008a044c0f7937280ab011402a8025012e02b4011850505ea46ec1819129042a1f8c3f2812d22be212483a9373077212bc91f816b137d015602a807d82d2011202ac045012e02b4011801701aa076c152805505ea08944578c0f01d601f202ac017008a025c056802305ea18a401d866f04361354160860523b608245834045815a0212018c03b05d24ffc8dd822525c6119c61e90f3065a04e41bf83ad075e09e48d380fd04e1005e02a80ad03ae001c04b80230cde00ec00b85fd0115005e0c5815b015a075c00380970102015406f802d0046028c28284df002e02ec22a80b9144e06c42df82610105005e04b80ad01be062c01d866f0426086405a814101720c140188a03037202242ef82e9044a005c02280e30421056e02a8081015a075c00380a3037e02ec0d64055814602b40eb8007012e008c197845505ea4abc02a40a395f6028a05dc02d060a141405d83e2814702040eb80ad0046009c28282e91232028a040c0ad03ae4604040407d8ea201f2071c03b01c5002e06d800a814b1d44052414b8bae0f12087c2e91ea5020e8af8082819f0dcc13940a3a90a46ec18180a3225208543f1812d22be21249b991c7031205ac2908139105604ba051c213021d0206011808102be01ca040c0230296033c039401f8e0e1d7400f407d85c60b2c96691e880a306cc0f04023800e008c03e80a100a2069c16b80a3020e1f5410d8f4b1ffa07043bb819b168e056a03ec023000e062c0e5807301be07cc0fe8a390316) (q (ReplayFast.packedGroup 6 0x3c9e687db0ffe05445ab8018804f013400e804f000e006c0b98049004e27340c080f1026226c2011c01d009e001c026801b0082009c01180af05b243d462140239966005e00e804f000e0124026801b008201940e6819f02da065c4de4005809e001c00d804b00920014025804d0c52000409884df0d7a26dc00b9426800b013c003801b03ba00040278007003600d4007804b009a04c493681a50059000600280230bae1d347708051015e0004053806d03f6009c8d1822505d202d40ca816680a300041098219014e1d640c882fd00f6008c5858b7522e21bb43354023809600340394001804602d400e81bb0042035410c821300020144543869300e50146010818b01a9008e01080d5017e009a000c01d0376008406a804b004600040578141004e137c60c884710a2490c08d82ed07760c7c91b829c8003009c000887f0282014403681fa80e31d34038406d804e40fc0658005800a0352013c00b004d012e2f8804b054e00ac036811080970a9c00c800f0d26012a03cc029245101d607981f50152497400a404981c2012406e407381d20084037818c80e319a416989f30fb2212c095866280df01240394061a4ba02c2011c023009206fa000c00101a9017609481a7242a086a025c01d009d0126068800a805f509426788571609001e4558097000e002c1be40218002022a002c001015e064c00e81bb004e0004057800503f61d643e1817502da0a9c0df850100e1001600080af0776148400285eb00de00040578021016a000405781fb057a166c16b816d014e4fa40ba4021804e066405e8bfc800b17ac2908001015e064c1cc81fb02ea05b42cd4001800a008405a8001014e468c013402180020014053801d03761a3c3498141262203a2002c001005e012c02480090a420084002807e80a7215407d404b801603440e9805c805f002c06880ab001214841c9809d000b05cc08f40018002002c889800b009603441fa81d700ea00cc029847700f20a9c0e885c1000a05ac10f856503920e645a3850b251a0404297802f0bb201848d98b1c80c30184957402f965e01845a840058016075c00480d1054e07442e083f5000a142c12983990af215c40fb8ab7033e05241368a76800b002c004804b006609dc03f82a703a20404017800509aa00e40fb402f820251ec0e8852f000a00bc55e40798012002c06880750a4201f203bc04b04ee142c42a941f1e960a343098c0080a7002c06880750012148403e808e8003009c0eb801d0002159403b92ed00a501de0008565004e075c1538253037e142c08d852f120e2d1c26b80e5251a2892000c06f02ea05bc013822d054e06fc0008005023500060ba8027054e06fc0cf85c10a16094c03b82bb000201e41a286c080f329bc2ba8aea80ef009c285825304260864063406f803a084c01381d700a6142c037407587ea0c6c16a808e80df029407a4009803a002200bc017044d01b600b81d880cb005c0c3404f802e01e2026c01700e9010600b806e806b005c036402d802e0192015c017009d009e00b804c8037005c0204019802e0062007c017001d0026013801b02d6021c1c9800b01a201cc01a800903f206041ca800b01a200aa004c01b07260024016802f830207da016c01b001200d40058181005e05e2004c393003600d40b5800b001207b410381bd00ba020c04d40098726021c01380af003600d4016816b00121f543fc937314a60742016c00b05aa0b6404e807f00b9002641787ef0016009c1c9801b010e00d4057816b005a01fc0e8805d25fa0274004800b0b82294c1ea925b0ff6040429588070a162b64807808c805b009c00580d10036021c01a816b0055009e0cb801a80430174005401b8016008404880870726034403982a70036076c0fc839500ee0884015401b8016034403983930122008407382a70036009c03f81d103ee00b43f787f900ee02bc529808680ef0bb468480ce805b067c2ae92fd02aa08841ef838a804f002c048802101ce0a9c0168027242600be106805d005e05f2013c087001600cc15381bd004e04bc3a68076804f002c15381e3009609dc34781350d260a4492281c48043002c019804b004202441c980d100e60894153802703b601fc049802f03c5009e0058033054e012c0108229044a034408a8c9704ee04dc03991530766178412580270b1649142ec40918016012c019813d01da325c2b2937b1c4a4c0c1128384810f0e4c00580d103a6000c0478091015e00cc02e80ab010e1f543f78035035a02640518fab0302009a051c00b01a2074c02e8035001603440d680ab0726023c01780028133039c07691fd02c1024600580d105da093c18f81d308aa065c09f40499f46002a01ec10b003a1a3c0914035854e002e00b800b00e60e4c070804100ea003c01e80af08ee0b640b98035030e00cc0c089c900c2270201ac017001601cc1c98041007a038400b80af001e01d40b993730fb61ffc529806f0fb2212c23b827d238e1af42908019094217349e98a19025a167c01a403d802e0e4c020800b00e601d4659818702da03840cb8017001e007408c82ed007a0192005c01710c201040ee80170092019443080410016306442787df010e022e20e80ae810f05cc98c4049802e218402082af002e2184020800b03b2013c0b68173030e02bc2b282f102b1) (ReplayFast.packedGroup 5 0x9600780270042010ca14402388aa014400f8057001e009c010803b00be025c02c8025096a13640238073202a31f4514827f10a65074160824122be0b4c02a400f801e01bc00080230a4200e4014804f009612d400e887b00de0004007804300f214bc0f1844b003d013e00e806f0002012c0068015035e485409240398316018c58583470ac6043a011c18b18f201bc0008afb009612d400e887b007215640298023009e0b6450680ae809f00a486c93ab0faa1f64428907509cd00e6007818b00c616243a08759021d003e25a8afb007214bc037804b003a21ec0008043001e148403c40398096013c01c81d0801f12d40c58c7900de000457d804b001a003a011c06f0002012c0e88023040d014e03780010096013c02b84c5002900fe3478206807301bc000804b00c1009e0b18027000200a400e8205009a076c5e484b524ba017400f80a0804f013400485210072009c01f81f880730024290801d040a01340ed8bc9207e07e400588710166471c0e088470a5e214495f812900721074110400580a60012007c00f00e90176007805c80ef01dc002401f803e001201cc0390009000e007800280b7016c002407f9802001203ec00f063501ce0078222802b003c00a406d853a0012035c9f90009019e9ad800480cb3f84002406390fe001202cc00f01c9015e00781d480a3003c0e9404f801e06b2026c00f034d01260078160808f003c0a14041801e03fa01ac00f057500b600780aa8057003c04740278192001200dc50b0009004602b8004801f00141538005017e004400e800f003613ac052401b800a006c00e82530a16009a00cc4df00610046002802d002203d400c4011800a034426f801b065e1154015803101a60042015c005003602fc0154019800a007400c80d10002060c0c7817d267a0592018c0050a164f2c7f0834504a500b68d18004804f009c015c005003a00b4023401b800a006c00c8179005602fc0e0401b8fb2212c031801a805b001400d816d01a20004012855d2246067c0a740118b1a001400e8019002100ae9e6801a804f001400c8080804713140fa401b800a02fc002801d065e31cc00d801908aa002c0084019803a00145a381b70046019c00c4023800a2d1c0e3800c803701640024019800a2d5c00c81ae801f003c0024019883203ca00bc44303d5003e029841903d9002e1538004800f0cf419f806b149d00160058007003a0012003c00f003a013c003802b0016062c00b85d70296137c5ab80310341005e0068018801f008c007801b015e005c0448064802f006c0578145002d006e00e804f0082001c00d802700ca01340cf81730046))) (q (ReplayFast.packedGroup 4 0x1bc00080030016001454381f5022e035c054400f8316052a001cc73001600140078455008200ac00d8011009a000c025818b003231e4290809f2756137c169806d0bc6199a00cc00d0029004600784550016010400d83990092011c639802b02da00441ab802c801f002c01e8c73001e075c010805f00b20062008c01b0016001406b400f8022003c00d8c7300160014011806f0012079409481f9004e14842948399050a02cc14680a100f60882011c011001e0004145828309be008a008cc730016042c080821b00c649dc1ed8112801f31cc007802700de0b4c008801b09be00a4046801d004a08b42f78035005d00a6639800f004e01bc26f82d70049009e43881f8801f003c639802700de00240d581f8804f137c012c06d003631cc0058005003a00c41cc80590096062c03f803b013a05f401a8a8102e2016c057402382520254025803b003a01fa007cc73045a003c000803509be27c402c818b0046045c046402398e6007493b803e801f31cc037812924ee07e2005cc73001e009c01180210052002c98081d080470094011800f004e0084021925d285200e60108045279a0212012c023001e009c0168025279a27cc0248cb300f90096007802722920082011c01d001e009c01080430046009402289f3015e0b4c3ac8b2b2279) (q (ReplayFast.packedGroup 3 0x4041f28041000600140c5801f022e044a003c003000e1154004804b001a003c00a4009800e0134010805f003631cc02c8065033631cc015802102620e64024816d002e15dc2e685eb248a0052003c01d002200240008c73000e009c0fc820500261a4c0c64009803a000c004803309a614a403b40138e9a317c64c40078036002c0028011000600641cc80210262017c02c806500ce066c1818023000e027414180690fa2207405b8013015d008e00d80d6800f0084936803902fa1f6c0b687ff000e07a200cc1e5179201ac0008131006e00ec105926d02a5004600d804b001a2bec008820300e2082a008cafb0316) (ReplayFast.packedGroup 1 0x2001c005804118e6040410d80210262000c93681128007001c00583e50006001400f400180de0004005800718e6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36765 : (runProg 6 (evenMask 217) (s36765,get4 s36765 0) p36765).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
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
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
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
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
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
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [6] [24, 58] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [24, 58] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [24, 58] 0 1 (by decide))
  have Z5899 := (m.poolC false [17] [24, 58] 1 0 (by decide))
  have Z5906 := (m.poolC false [23] [24, 58] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [24, 58] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [24, 58] 0 1 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6013 := (m.poolC false [3, 51] [24] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 46] [24] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6273 := (m.poolC false [12, 46] [24] 0 0 (by decide))
  have Z6277 := (m.poolC false [12, 51] [24] 0 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6397 := (m.poolC false [17, 63] [24] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 46] [58] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6517 := (m.poolC false [29, 51] [24] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 51] [58] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6529 := (m.poolC false [29, 63] [24] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 63] [58] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 46] [24] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 51] [24] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 63] [24] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6685 := (m.poolC false [46, 63] [24] 0 0 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6697 := (m.poolC false [51, 63] [24] 0 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6709 := (m.poolC false [54, 63] [24] 0 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h34 h36 h38 h44 h46 h56 h74 h85 h98 h104 h108 h110 h118
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u102 := (R u118 (R u110 (R u101 Z1939 101) 110) 118)
  have u117 := (R u118 (R u101 (R u85 Z2736 85) 101) 118)
  have u54 := (R u118 Z2753 118)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have good : Claims4 f s36765 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3475,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z815,(R Z4812 u8 8),Z815,Z815⟩,⟨Z1506,Z6125,Z1506,Z1506⟩,⟨(R Z2591 u98 98),Z6950,(R Z2591 u98 98),(R Z2591 u98 98)⟩⟩,⟨⟨Z186,Z3780,Z186,Z186⟩,⟨Z995,(R Z5078 u36 36),Z995,Z995⟩,⟨Z1628,Z6365,Z1628,Z1628⟩,⟨(R (R Z2853 u117 117) u120 120),Z7116,(R (R Z2853 u117 117) u120 120),(R (R Z2853 u117 117) u120 120)⟩⟩,⟨⟨(R u74 Z498 74),Z4120,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u118 Z1141 118),(R Z5363 u36 36),(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R u37 Z1972 37),Z6596,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7409,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u110 (R u74 Z704 74) 110),(R Z4584 u36 36),(R u110 (R u74 Z704 74) 110),(R u110 (R u74 Z704 74) 110)⟩,⟨(R u74 Z1350 74),Z5946,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u110 Z2371 110),Z6791,(R u110 Z2371 110),(R u110 Z2371 110)⟩,⟨Z3268,Z7656,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3564,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z852 u21 21),(R Z4858 u8 8),(R Z852 u21 21),(R Z852 u21 21)⟩,⟨Z1525,Z6233,Z1525,Z1525⟩,⟨Z2642,Z6988,Z2642,Z2642⟩⟩,⟨⟨Z284,Z3861,Z284,Z284⟩,⟨Z1025,Z5112,Z1025,Z1025⟩,⟨Z1656,Z6449,Z1656,Z1656⟩,⟨(R u56 (R Z2881 u54 54) 56),(R Z7151 u104 104),(R u56 (R Z2881 u54 54) 56),(R u56 (R Z2881 u54 54) 56)⟩⟩,⟨⟨(R u91 Z550 91),Z4256,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u85 Z1187 85),Z5462,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨Z2117,Z6682,Z2117,Z2117⟩,⟨(R u57 Z3118 57),Z7456,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z729,Z4688,Z729,Z729⟩,⟨(R u91 Z1383 91),Z5993,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2414,Z6828,Z2414,Z2414⟩,⟨Z3296,Z7703,Z3296,Z3296⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3616,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z907,(R Z4901 u8 8),Z907,Z907⟩,⟨Z1547,Z6280,Z1547,Z1547⟩,⟨Z2676,Z7033,Z2676,Z2676⟩⟩,⟨⟨(R Z348 u69 69),(R Z3980 u8 8),(R Z348 u69 69),(R Z348 u69 69)⟩,⟨Z1041,(R Z5151 u36 36),Z1041,Z1041⟩,⟨Z1796,Z6488,Z1796,Z1796⟩,⟨(R u121 Z2942 121),Z7308,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z608,(R Z4384 u36 36),Z608,Z608⟩,⟨(R Z1222 u8 8),Z5636,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2222,Z6722,Z2222,Z2222⟩,⟨(R u118 (R u110 Z3192 110) 118),Z7507,(R u118 (R u110 Z3192 110) 118),(R u118 (R u110 Z3192 110) 118)⟩⟩,⟨⟨Z759,(R Z4753 u8 8),Z759,Z759⟩,⟨(R u27 Z1401 27),Z6038,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u44 Z2442 44),Z6877,(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3322,Z7787,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3670,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z933,(R Z5018 u36 36),Z933,Z933⟩,⟨(R u91 Z1584 91),(R Z6318 u104 104),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u118 Z2797 118),Z7078,(R u118 Z2797 118),(R u118 Z2797 118)⟩⟩,⟨⟨(R Z403 u104 104),(R Z4048 u8 8),(R Z403 u104 104),(R Z403 u104 104)⟩,⟨(R u85 Z1124 85),Z5182,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u37 Z1879 37),Z6525,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u121 Z2974 121),Z7352,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z665 u69 69),Z4512,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R Z1253 u120 120),(R Z5776 u36 36),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R u110 (R u101 Z2307 101) 110),Z6764,(R u110 (R u101 Z2307 101) 110),(R u110 (R u101 Z2307 101) 110)⟩,⟨Z3234,(R Z7544 u104 104),Z3234,Z3234⟩⟩,⟨⟨Z784,(R Z4773 u8 8),Z784,Z784⟩,⟨(R Z1469 u21 21),Z6086,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R u57 Z2506 57),Z6920,(R u57 Z2506 57),(R u57 Z2506 57)⟩,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3491,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z821,(R Z4833 u8 8),Z821,Z821⟩,⟨Z1512,(R Z6137 u104 104),Z1512,Z1512⟩,⟨Z2613,Z6957,Z2613,Z2613⟩⟩,⟨⟨Z190,Z3792,Z190,Z190⟩,⟨Z1006,Z5083,Z1006,Z1006⟩,⟨Z1640,(R Z6371 u104 104),Z1640,Z1640⟩,⟨(R Z2858 u117 117),Z7123,(R Z2858 u117 117),(R Z2858 u117 117)⟩⟩,⟨⟨(R u74 Z504 74),Z4156,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R Z1170 u21 21),(R Z5379 u36 36),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u101 Z1996 101),(R Z6609 u104 104),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z3074,(R Z7426 u104 104),Z3074,Z3074⟩⟩,⟨⟨(R u74 Z709 74),Z4612,(R u74 Z709 74),(R u74 Z709 74)⟩,⟨(R u27 Z1363 27),Z5958,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u110 (R Z2380 u102 102) 110),Z6797,(R u110 (R Z2380 u102 102) 110),(R u110 (R Z2380 u102 102) 110)⟩,⟨(R u56 Z3272 56),(R Z7663 u104 104),(R u56 Z3272 56),(R u56 Z3272 56)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3572,(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R Z4863 u8 8) u36 36),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1529,Z6245,Z1529,Z1529⟩,⟨Z2647,Z7004,Z2647,Z2647⟩⟩,⟨⟨(R (R Z297 u69 69) u102 102),Z3868,(R (R Z297 u69 69) u102 102),(R (R Z297 u69 69) u102 102)⟩,⟨Z1029,Z5120,Z1029,Z1029⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6458,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u57 Z2923 57),Z7168,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R u91 Z558 91),(R Z4276 u36 36),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1193,(R Z5468 u36 36),Z1193,Z1193⟩,⟨(R u110 (R u74 Z2162 74) 110),Z6694,(R u110 (R u74 Z2162 74) 110),(R u110 (R u74 Z2162 74) 110)⟩,⟨(R u121 Z3143 121),(R Z7463 u104 104),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z734,Z4708,Z734,Z734⟩,⟨(R u91 Z1388 91),(R Z5998 u104 104),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2421,Z6837,Z2421,Z2421⟩,⟨Z3303,(R Z7710 u104 104),Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3633,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z914,(R Z4911 u36 36),Z914,Z914⟩,⟨Z1552,Z6294,Z1552,Z1552⟩,⟨Z2683,Z7056,Z2683,Z2683⟩⟩,⟨⟨Z380,(R Z3996 u8 8),Z380,Z380⟩,⟨(R u85 (R Z1089 u69 69) 85),Z5158,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨Z1811,Z6498,Z1811,Z1811⟩,⟨Z2946,Z7316,Z2946,Z2946⟩⟩,⟨⟨Z621,(R Z4432 u36 36),Z621,Z621⟩,⟨Z1232,Z5691,Z1232,Z1232⟩,⟨(R u44 Z2229 44),Z6729,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u110 Z3196 110),Z7513,(R u110 Z3196 110),(R u110 Z3196 110)⟩⟩,⟨⟨Z768,(R Z4757 u8 8),Z768,Z768⟩,⟨Z1420,Z6046,Z1420,Z1420⟩,⟨(R u44 Z2452 44),Z6886,(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3351,Z7793,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3692,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R u27 Z945 27),Z5029,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u91 Z1591 91),Z6336,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R (R u118 (R (R Z2803 u102 102) u117 117) 118) u120 120),Z7084,(R (R u118 (R (R Z2803 u102 102) u117 117) 118) u120 120),(R (R u118 (R (R Z2803 u102 102) u117 117) 118) u120 120)⟩⟩,⟨⟨(R Z429 u10 10),Z4064,(R Z429 u10 10),(R Z429 u10 10)⟩,⟨(R u118 (R u85 Z1128 85) 118),Z5192,(R u118 (R u85 Z1128 85) 118),(R u118 (R u85 Z1128 85) 118)⟩,⟨(R u101 Z1894 101),Z6530,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u121 Z2978 121),(R Z7372 u104 104),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R Z670 u69 69),Z4528,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5799,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u101 Z2316 101),Z6770,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3241,Z7560,Z3241,Z3241⟩⟩,⟨⟨(R Z798 u8 8),(R Z4777 u8 8),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u85 Z1481 85),Z6096,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R Z2537 u117 117),Z6930,(R Z2537 u117 117),(R Z2537 u117 117)⟩,Z3388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3510,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z825,(R Z4844 u8 8),Z825,Z825⟩,⟨Z1517,Z6150,Z1517,Z1517⟩,⟨Z2621,(R Z6974 u104 104),Z2621,Z2621⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3830,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1013,Z5091,Z1013,Z1013⟩,⟨Z1648,Z6386,Z1648,Z1648⟩,⟨(R u56 Z2867 56),(R Z7137 u104 104),(R u56 Z2867 56),(R u56 Z2867 56)⟩⟩,⟨⟨(R u74 Z508 74),Z4204,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R u85 Z1177 85),Z5409,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u101 Z2000 101),(R Z6614 u104 104),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z3100,Z7433,Z3100,Z3100⟩⟩,⟨⟨(R u110 Z713 110),Z4640,(R u110 Z713 110),(R u110 Z713 110)⟩,⟨(R u27 Z1369 27),Z5973,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨Z2389,Z6804,Z2389,Z2389⟩,⟨(R u56 Z3278 56),Z7680,(R u56 Z3278 56),(R u56 Z3278 56)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3579,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z887,(R Z4882 u8 8),Z887,Z887⟩,⟨Z1536,Z6252,Z1536,Z1536⟩,⟨(R u56 Z2652 56),(R Z7011 u104 104),(R u56 Z2652 56),(R u56 Z2652 56)⟩⟩,⟨⟨(R Z322 u8 8),Z3876,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1033,Z5135,Z1033,Z1033⟩,⟨(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38),(R Z6464 u104 104),(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38)⟩,⟨(R u121 Z2931 121),Z7295,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u44 Z583 44),Z4312,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1202,Z5491,Z1202,Z1202⟩,⟨(R u44 Z2177 44),Z6700,(R u44 Z2177 44),(R u44 Z2177 44)⟩,⟨Z3158,Z7479,Z3158,Z3158⟩⟩,⟨⟨Z742,(R Z4733 u8 8),Z742,Z742⟩,⟨(R u91 Z1392 91),Z6014,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2429,Z6854,Z2429,Z2429⟩,⟨(R Z3312 u120 120),Z7726,(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3642,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z922,(R Z4981 u36 36),Z922,Z922⟩,⟨(R u27 Z1559 27),Z6303,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2693,Z7064,Z2693,Z2693⟩⟩,⟨⟨Z385,(R (R Z4012 u8 8) u36 36),Z385,Z385⟩,⟨(R (R u85 (R Z1094 u69 69) 85) u117 117),Z5165,(R (R u85 (R Z1094 u69 69) 85) u117 117),(R (R u85 (R Z1094 u69 69) 85) u117 117)⟩,⟨Z1817,Z6513,Z1817,Z1817⟩,⟨(R u57 Z2950 57),(R Z7335 u104 104),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z642,Z4460,Z642,Z642⟩,⟨Z1239,Z5725,Z1239,Z1239⟩,⟨(R u44 Z2236 44),Z6734,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u110 Z3200 110),Z7520,(R u110 Z3200 110),(R u110 Z3200 110)⟩⟩,⟨⟨Z774,(R Z4761 u8 8),Z774,Z774⟩,⟨(R u91 Z1424 91),Z6058,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u110 Z2464 110),Z6892,(R u110 Z2464 110),(R u110 Z2464 110)⟩,⟨Z3357,(R Z7811 u104 104),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z174,Z3729,Z174,Z174⟩,⟨(R u91 Z970 91),Z5059,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u91 Z1598 91),Z6345,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u56 Z2807 56),Z7091,(R u56 Z2807 56),(R u56 Z2807 56)⟩⟩,⟨⟨(R u65 Z443 65),Z4080,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1132,Z5221,Z1132,Z1132⟩,⟨Z1958,(R Z6572 u104 104),Z1958,Z1958⟩,⟨(R u121 Z2982 121),Z7388,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z679,Z4548,Z679,Z679⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5854,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u110 Z2356 110),Z6777,(R u110 Z2356 110),(R u110 Z2356 110)⟩,⟨Z3258,Z7634,Z3258,Z3258⟩⟩,⟨⟨(R Z803 u8 8),(R (R Z4789 u8 8) u36 36),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u85 Z1493 85),Z6109,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R u34 Z2561 34),Z6937,(R u34 Z2561 34),(R u34 Z2561 34)⟩,Z3443⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3543,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z829,(R Z4852 u8 8),Z829,Z829⟩,⟨Z1521,Z6161,Z1521,Z1521⟩,⟨Z2630,Z6981,Z2630,Z2630⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3854,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1018,Z5107,Z1018,Z1018⟩,⟨Z1652,Z6394,Z1652,Z1652⟩,⟨(R u56 Z2877 56),Z7144,(R u56 Z2877 56),(R u56 Z2877 56)⟩⟩,⟨⟨(R u27 Z518 27),Z4228,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1182,Z5447,Z1182,Z1182⟩,⟨(R u121 Z2093 121),(R Z6625 u104 104),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z3105,Z7440,Z3105,Z3105⟩⟩,⟨⟨(R u110 Z717 110),Z4668,(R u110 Z717 110),(R u110 Z717 110)⟩,⟨(R u91 Z1379 91),Z5982,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2404,(R Z6821 u104 104),Z2404,Z2404⟩,⟨(R u56 Z3284 56),Z7687,(R u56 Z3284 56),(R u56 Z3284 56)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3603,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z898,(R Z4889 u8 8),Z898,Z898⟩,⟨Z1540,(R Z6263 u104 104),Z1540,Z1540⟩,⟨(R u56 Z2660 56),Z7027,(R u56 Z2660 56),(R u56 Z2660 56)⟩⟩,⟨⟨Z334,Z3882,Z334,Z334⟩,⟨Z1037,Z5146,Z1037,Z1037⟩,⟨(R (R Z1787 u33 33) u36 36),Z6478,(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,⟨(R u121 Z2935 121),Z7302,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z596,Z4360,Z596,Z596⟩,⟨Z1212,Z5591,Z1212,Z1212⟩,⟨(R Z2217 u108 108),Z6713,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R (R Z3184 u46 46) u54 54),Z7485,(R (R Z3184 u46 46) u54 54),(R (R Z3184 u46 46) u54 54)⟩⟩,⟨⟨Z753,(R Z4748 u8 8),Z753,Z753⟩,⟨(R u27 Z1396 27),Z6026,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2433,(R Z6861 u104 104),Z2433,Z2433⟩,⟨(R Z3316 u120 120),(R Z7771 u104 104),(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3651,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z929,Z4991,Z929,Z929⟩,⟨(R u27 Z1570 27),Z6308,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R Z2698 u120 120),Z7071,(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨Z393,(R Z4028 u8 8),Z393,Z393⟩,⟨Z1109,Z5176,Z1109,Z1109⟩,⟨(R (R Z1867 u98 98) u104 104),Z6517,(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨(R u57 Z2954 57),Z7342,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z650,(R Z4476 u36 36),Z650,Z650⟩,⟨(R Z1249 u120 120),(R Z5765 u36 36),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z2276,(R Z6740 u104 104),Z2276,Z2276⟩,⟨(R u118 (R u110 Z3204 110) 118),Z7537,(R u118 (R u110 Z3204 110) 118),(R u118 (R u110 Z3204 110) 118)⟩⟩,⟨⟨Z778,(R Z4767 u8 8),Z778,Z778⟩,⟨(R u91 Z1428 91),(R Z6070 u104 104),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R (R Z2486 u104 104) u108 108),Z6899,(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,⟨Z3375,Z7844,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z180,Z3754,Z180,Z180⟩,⟨(R u91 Z979 91),Z5067,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1621,Z6354,Z1621,Z1621⟩,⟨(R u56 Z2815 56),Z7109,(R u56 Z2815 56),(R u56 Z2815 56)⟩⟩,⟨⟨(R u74 Z489 74),Z4096,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u118 Z1137 118),Z5297,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R u37 Z1962 37),Z6586,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7402,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z700,(R Z4564 u36 36),Z700,Z700⟩,⟨(R Z1330 u10 10),Z5899,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u110 Z2362 110),Z6782,(R u110 Z2362 110),(R u110 Z2362 110)⟩,⟨Z3263,Z7641,Z3263,Z3263⟩⟩,⟨⟨Z809,(R Z4802 u8 8),Z809,Z809⟩,⟨Z1502,Z6114,Z1502,Z1502⟩,⟨(R u118 Z2574 118),Z6944,(R u118 Z2574 118),(R u118 Z2574 118)⟩,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3479,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z817,(R (R Z4816 u8 8) u36 36),Z817,Z817⟩,⟨Z1507,Z6126,Z1507,Z1507⟩,⟨Z2594,(R Z6951 u104 104),Z2594,Z2594⟩⟩,⟨⟨Z187,Z3784,Z187,Z187⟩,⟨Z1001,Z5079,Z1001,Z1001⟩,⟨Z1629,Z6366,Z1629,Z1629⟩,⟨(R (R Z2854 u117 117) u120 120),Z7117,(R (R Z2854 u117 117) u120 120),(R (R Z2854 u117 117) u120 120)⟩⟩,⟨⟨(R u74 Z499 74),Z4144,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨Z1148,(R Z5374 u36 36),Z1148,Z1148⟩,⟨(R u37 Z1973 37),Z6597,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7410,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u110 Z706 110),(R Z4588 u36 36),(R u110 Z706 110),(R u110 Z706 110)⟩,⟨(R u74 Z1353 74),Z5954,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u110 (R Z2376 u102 102) 110),Z6792,(R u110 (R Z2376 u102 102) 110),(R u110 (R Z2376 u102 102) 110)⟩,⟨(R u56 Z3269 56),Z7658,(R u56 Z3269 56),(R u56 Z3269 56)⟩⟩⟩,⟨⟨⟨Z35,Z3566,Z35,Z35⟩,⟨(R u65 Z859 65),(R (R Z4859 u8 8) u36 36),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1526,Z6234,Z1526,Z1526⟩,⟨Z2644,Z6990,Z2644,Z2644⟩⟩,⟨⟨Z287,Z3862,Z287,Z287⟩,⟨Z1026,Z5113,Z1026,Z1026⟩,⟨Z1657,Z6450,Z1657,Z1657⟩,⟨(R u57 Z2915 57),Z7163,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u91 Z554 91),Z4264,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u85 Z1188 85),Z5463,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u44 (R u34 Z2119 34) 44),Z6684,(R u44 (R u34 Z2119 34) 44),(R u44 (R u34 Z2119 34) 44)⟩,⟨(R u121 Z3132 121),Z7457,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z731,Z4692,Z731,Z731⟩,⟨(R u91 Z1384 91),Z5994,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2415,(R Z6831 u104 104),Z2415,Z2415⟩,⟨Z3297,Z7704,Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3619,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z908,(R Z4902 u8 8),Z908,Z908⟩,⟨Z1549,Z6285,Z1549,Z1549⟩,⟨Z2677,Z7036,Z2677,Z2677⟩⟩,⟨⟨(R Z349 u69 69),(R Z3984 u8 8),(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u85 Z1069 85),(R Z5154 u36 36),(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨Z1797,Z6490,Z1797,Z1797⟩,⟨(R u121 Z2943 121),Z7309,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z616 u108 108),Z4412,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1228,Z5637,Z1228,Z1228⟩,⟨(R u44 Z2224 44),(R Z6723 u104 104),(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u118 Z3193 118),Z7508,(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩,⟨⟨Z761,(R Z4754 u8 8),Z761,Z761⟩,⟨(R u27 Z1402 27),Z6040,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2443,Z6880,Z2443,Z2443⟩,⟨Z3327,Z7789,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3689,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z934,Z5021,Z934,Z934⟩,⟨(R u91 Z1585 91),(R Z6320 u104 104),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R (R u118 (R (R Z2800 u102 102) u117 117) 118) u120 120),Z7080,(R (R u118 (R (R Z2800 u102 102) u117 117) 118) u120 120),(R (R u118 (R (R Z2800 u102 102) u117 117) 118) u120 120)⟩⟩,⟨⟨(R Z404 u104 104),Z4052,(R Z404 u104 104),(R Z404 u104 104)⟩,⟨(R u118 (R u85 Z1125 85) 118),Z5184,(R u118 (R u85 Z1125 85) 118),(R u118 (R u85 Z1125 85) 118)⟩,⟨(R u37 Z1880 37),Z6526,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u121 Z2975 121),(R Z7362 u104 104),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R Z666 u69 69),(R Z4516 u36 36),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1254,(R Z5780 u36 36),Z1254,Z1254⟩,⟨(R u110 (R u101 Z2310 101) 110),Z6765,(R u110 (R u101 Z2310 101) 110),(R u110 (R u101 Z2310 101) 110)⟩,⟨Z3236,(R Z7545 u104 104),Z3236,Z3236⟩⟩,⟨⟨Z787,(R (R Z4774 u8 8) u36 36),Z787,Z787⟩,⟨Z1470,Z6088,Z1470,Z1470⟩,⟨(R u121 Z2516 121),Z6923,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3384⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3495,(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨Z822,(R Z4835 u8 8),Z822,Z822⟩,⟨Z1513,(R Z6138 u104 104),Z1513,Z1513⟩,⟨Z2615,Z6958,Z2615,Z2615⟩⟩,⟨⟨Z191,Z3823,Z191,Z191⟩,⟨Z1008,Z5085,Z1008,Z1008⟩,⟨Z1641,(R Z6372 u104 104),Z1641,Z1641⟩,⟨(R u56 Z2864 56),Z7124,(R u56 Z2864 56),(R u56 Z2864 56)⟩⟩,⟨⟨(R u74 Z505 74),Z4160,(R u74 Z505 74),(R u74 Z505 74)⟩,⟨Z1173,(R Z5380 u36 36),Z1173,Z1173⟩,⟨(R u101 Z1997 101),(R Z6610 u104 104),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z3089,Z7429,Z3089,Z3089⟩⟩,⟨⟨(R u110 (R u74 Z710 74) 110),Z4616,(R u110 (R u74 Z710 74) 110),(R u110 (R u74 Z710 74) 110)⟩,⟨(R u27 Z1364 27),Z5965,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u110 (R Z2381 u102 102) 110),(R Z6798 u104 104),(R u110 (R Z2381 u102 102) 110),(R u110 (R Z2381 u102 102) 110)⟩,⟨(R u56 Z3273 56),(R Z7665 u104 104),(R u56 Z3273 56),(R u56 Z3273 56)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3574,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u85 (R u65 Z875 65) 85),(R (R Z4865 u8 8) u36 36),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1530,Z6246,Z1530,Z1530⟩,⟨(R u56 Z2648 56),Z7005,(R u56 Z2648 56),(R u56 Z2648 56)⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),Z3873,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨Z1030,Z5127,Z1030,Z1030⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6460,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u57 Z2925 57),Z7169,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z560,Z4284,Z560,Z560⟩,⟨Z1194,(R Z5470 u36 36),Z1194,Z1194⟩,⟨Z2170,Z6696,Z2170,Z2170⟩,⟨(R u121 Z3144 121),(R Z7464 u104 104),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z735,Z4724,Z735,Z735⟩,⟨(R u91 Z1389 91),(R Z6000 u104 104),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2424,Z6838,Z2424,Z2424⟩,⟨Z3306,(R Z7711 u104 104),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3635,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z918,Z4914,Z918,Z918⟩,⟨Z1553,Z6296,Z1553,Z1553⟩,⟨Z2687,Z7057,Z2687,Z2687⟩⟩,⟨⟨Z381,(R Z4000 u8 8),Z381,Z381⟩,⟨(R (R u85 (R Z1091 u69 69) 85) u117 117),Z5159,(R (R u85 (R Z1091 u69 69) 85) u117 117),(R (R u85 (R Z1091 u69 69) 85) u117 117)⟩,⟨Z1812,Z6500,Z1812,Z1812⟩,⟨(R u57 Z2947 57),Z7318,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z622,Z4440,Z622,Z622⟩,⟨Z1233,Z5692,Z1233,Z1233⟩,⟨(R u44 Z2230 44),Z6730,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨Z3197,(R Z7514 u104 104),Z3197,Z3197⟩⟩,⟨⟨Z771,(R (R Z4758 u8 8) u36 36),Z771,Z771⟩,⟨(R u91 Z1421 91),Z6048,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u44 Z2453 44),Z6887,(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨Z3352,Z7796,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3694,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u27 Z954 27),Z5033,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u91 Z1592 91),Z6341,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u118 (R (R Z2804 u102 102) u117 117) 118),Z7086,(R u118 (R (R Z2804 u102 102) u117 117) 118),(R u118 (R (R Z2804 u102 102) u117 117) 118)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4068,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u85 Z1129 85),Z5201,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u101 Z1895 101),Z6531,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u121 Z2979 121),(R Z7373 u104 104),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z671,Z4532,Z671,Z671⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5820,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u101 Z2317 101),(R Z6771 u104 104),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3245,Z7562,Z3245,Z3245⟩⟩,⟨⟨(R Z799 u8 8),(R Z4778 u8 8),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u85 Z1482 85),Z6098,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2541,Z6931,Z2541,Z2541⟩,Z3390⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3512,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z826,(R (R Z4849 u8 8) u36 36),Z826,Z826⟩,⟨Z1518,Z6153,Z1518,Z1518⟩,⟨Z2623,Z6977,Z2623,Z2623⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3835,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1014,Z5099,Z1014,Z1014⟩,⟨Z1649,Z6387,Z1649,Z1649⟩,⟨(R u56 Z2868 56),Z7140,(R u56 Z2868 56),(R u56 Z2868 56)⟩⟩,⟨⟨(R u74 Z509 74),Z4212,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R u85 Z1178 85),(R Z5421 u36 36),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R Z2009 u104 104),(R Z6621 u104 104),(R Z2009 u104 104),(R Z2009 u104 104)⟩,⟨(R Z3101 u108 108),Z7435,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u74 Z714 74),Z4644,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u27 Z1371 27),Z5974,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2392,Z6805,Z2392,Z2392⟩,⟨(R u56 Z3279 56),Z7681,(R u56 Z3279 56),(R u56 Z3279 56)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3586,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z892,(R Z4886 u8 8),Z892,Z892⟩,⟨Z1537,Z6257,Z1537,Z1537⟩,⟨(R u56 Z2654 56),(R Z7012 u104 104),(R u56 Z2654 56),(R u56 Z2654 56)⟩⟩,⟨⟨(R Z323 u8 8),Z3879,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1034,Z5136,Z1034,Z1034⟩,⟨(R (R u34 (R Z1737 u33 33) 34) u38 38),Z6473,(R (R u34 (R Z1737 u33 33) 34) u38 38),(R (R u34 (R Z1737 u33 33) 34) u38 38)⟩,⟨(R u121 Z2932 121),Z7296,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u44 Z584 44),Z4316,(R u44 Z584 44),(R u44 Z584 44)⟩,⟨(R u56 Z1205 56),Z5493,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z2207,Z6709,Z2207,Z2207⟩,⟨(R (R Z3179 u46 46) u54 54),Z7481,(R (R Z3179 u46 46) u54 54),(R (R Z3179 u46 46) u54 54)⟩⟩,⟨⟨Z749,(R Z4734 u8 8),Z749,Z749⟩,⟨(R u91 Z1393 91),Z6016,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2430,Z6855,Z2430,Z2430⟩,⟨Z3313,Z7728,Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3644,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z924,Z4982,Z924,Z924⟩,⟨(R u27 Z1560 27),Z6304,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2694 u120 120),Z7066,(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨Z387,(R Z4016 u8 8),Z387,Z387⟩,⟨Z1095,Z5171,Z1095,Z1095⟩,⟨Z1854,Z6514,Z1854,Z1854⟩,⟨(R u57 Z2951 57),Z7338,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z643,Z4464,Z643,Z643⟩,⟨Z1241,Z5736,Z1241,Z1241⟩,⟨(R u44 Z2239 44),Z6736,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u118 (R u110 Z3201 110) 118),Z7521,(R u118 (R u110 Z3201 110) 118),(R u118 (R u110 Z3201 110) 118)⟩⟩,⟨⟨Z775,(R Z4762 u8 8),Z775,Z775⟩,⟨(R u91 Z1425 91),Z6060,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u110 Z2465 110),(R Z6893 u104 104),(R u110 Z2465 110),(R u110 Z2465 110)⟩,⟨Z3359,(R Z7813 u104 104),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z175,Z3750,Z175,Z175⟩,⟨(R u91 Z971 91),(R Z5063 u36 36),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1606,Z6346,Z1606,Z1606⟩,⟨(R u56 Z2808 56),Z7093,(R u56 Z2808 56),(R u56 Z2808 56)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4084 u36 36),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1133,(R Z5237 u36 36),Z1133,Z1133⟩,⟨(R u37 Z1959 37),Z6581,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2999,Z7390,Z2999,Z2999⟩⟩,⟨⟨Z685,Z4552,Z685,Z685⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5882,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u110 Z2358 110),Z6778,(R u110 Z2358 110),(R u110 Z2358 110)⟩,⟨Z3259,(R Z7635 u104 104),Z3259,Z3259⟩⟩,⟨⟨Z805,(R Z4793 u8 8),Z805,Z805⟩,⟨Z1496,Z6110,Z1496,Z1496⟩,⟨(R Z2563 u54 54),(R Z6938 u104 104),(R Z2563 u54 54),(R Z2563 u54 54)⟩,Z3445⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3545,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z830,(R Z4853 u8 8),Z830,Z830⟩,⟨Z1522,Z6164,Z1522,Z1522⟩,⟨Z2632,Z6983,Z2632,Z2632⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3858,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1019,Z5108,Z1019,Z1019⟩,⟨Z1653,Z6397,Z1653,Z1653⟩,⟨(R u56 Z2878 56),(R Z7147 u104 104),(R u56 Z2878 56),(R u56 Z2878 56)⟩⟩,⟨⟨(R u27 Z522 27),Z4244,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1183,Z5453,Z1183,Z1183⟩,⟨(R u121 Z2102 121),(R Z6626 u104 104),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z3106 57),Z7442,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z724,Z4672,Z724,Z724⟩,⟨(R u91 Z1380 91),Z5985,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2406,Z6824,Z2406,Z2406⟩,⟨Z3291,(R Z7697 u104 104),Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3613,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z901,(R Z4891 u8 8),Z901,Z901⟩,⟨Z1541,(R Z6264 u104 104),Z1541,Z1541⟩,⟨Z2662,Z7029,Z2662,Z2662⟩⟩,⟨⟨Z335,Z3883,Z335,Z335⟩,⟨Z1038,Z5147,Z1038,Z1038⟩,⟨(R (R Z1788 u33 33) u36 36),Z6480,(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,⟨(R u121 Z2936 121),Z7303,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u74 Z602 74),Z4364,(R u74 Z602 74),(R u74 Z602 74)⟩,⟨(R u56 Z1214 56),(R Z5598 u36 36),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R Z2219 u108 108),Z6716,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u118 Z3186 118),Z7488,(R u118 Z3186 118),(R u118 Z3186 118)⟩⟩,⟨⟨Z754,(R Z4750 u8 8),Z754,Z754⟩,⟨(R u27 Z1397 27),Z6028,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2435,(R Z6862 u104 104),Z2435,Z2435⟩,⟨Z3317,(R Z7772 u104 104),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3661,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z930,Z5010,Z930,Z930⟩,⟨(R u27 Z1571 27),Z6313,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2699 u120 120),Z7073,(R Z2699 u120 120),(R Z2699 u120 120)⟩⟩,⟨⟨Z396,(R Z4032 u8 8),Z396,Z396⟩,⟨Z1112,Z5177,Z1112,Z1112⟩,⟨(R (R Z1868 u98 98) u108 108),Z6518,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R u57 Z2955 57),(R Z7345 u104 104),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z654,Z4488,Z654,Z654⟩,⟨(R Z1250 u120 120),(R Z5771 u36 36),(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨(R u37 Z2290 37),Z6744,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z3211,Z7538,Z3211,Z3211⟩⟩,⟨⟨Z780,(R Z4768 u8 8),Z780,Z780⟩,⟨(R u91 Z1429 91),(R Z6072 u104 104),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u57 Z2490 57),Z6900,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3376,Z7845,Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z181,Z3756,Z181,Z181⟩,⟨(R u91 Z980 91),Z5070,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1622,Z6356,Z1622,Z1622⟩,⟨Z2821,(R Z7110 u104 104),Z2821,Z2821⟩⟩,⟨⟨(R u74 Z491 74),Z4104,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨Z1138,(R Z5342 u36 36),Z1138,Z1138⟩,⟨(R u37 Z1969 37),Z6588,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7403 u104 104),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u110 Z701 110),(R Z4568 u36 36),(R u110 Z701 110),(R u110 Z701 110)⟩,⟨(R Z1331 u10 10),Z5906,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R u110 Z2365 110),Z6784,(R u110 Z2365 110),(R u110 Z2365 110)⟩,⟨Z3264,Z7642,Z3264,Z3264⟩⟩,⟨⟨Z811,(R (R Z4803 u8 8) u36 36),Z811,Z811⟩,⟨Z1503,Z6116,Z1503,Z1503⟩,⟨(R u118 Z2578 118),Z6945,(R u118 Z2578 118),(R u118 Z2578 118)⟩,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3483,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z819,(R Z4827 u8 8),Z819,Z819⟩,⟨Z1510,Z6128,Z1510,Z1510⟩,⟨Z2600,Z6954,Z2600,Z2600⟩⟩,⟨⟨Z188,Z3786,Z188,Z188⟩,⟨Z1002,Z5081,Z1002,Z1002⟩,⟨Z1631,(R Z6369 u104 104),Z1631,Z1631⟩,⟨(R (R Z2855 u117 117) u120 120),Z7119,(R (R Z2855 u117 117) u120 120),(R (R Z2855 u117 117) u120 120)⟩⟩,⟨⟨(R u74 Z500 74),Z4148,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨Z1158,(R Z5376 u36 36),Z1158,Z1158⟩,⟨(R u37 Z1974 37),Z6598,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z3052,Z7423,Z3052,Z3052⟩⟩,⟨⟨(R u110 Z707 110),Z4592,(R u110 Z707 110),(R u110 Z707 110)⟩,⟨Z1355,Z5956,Z1355,Z1355⟩,⟨(R u110 (R Z2377 u102 102) 110),Z6794,(R u110 (R Z2377 u102 102) 110),(R u110 (R Z2377 u102 102) 110)⟩,⟨Z3270,Z7659,Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3568,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u85 (R u65 Z862 65) 85),(R (R Z4860 u8 8) u36 36),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1527,Z6236,Z1527,Z1527⟩,⟨Z2645,Z6991,Z2645,Z2645⟩⟩,⟨⟨(R (R Z295 u69 69) u102 102),Z3864,(R (R Z295 u69 69) u102 102),(R (R Z295 u69 69) u102 102)⟩,⟨Z1027,Z5114,Z1027,Z1027⟩,⟨Z1658,Z6452,Z1658,Z1658⟩,⟨(R u57 Z2916 57),Z7165,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u91 Z555 91),Z4268,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u85 Z1189 85),(R Z5466 u36 36),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u44 (R u34 Z2131 34) 44),Z6685,(R u44 (R u34 Z2131 34) 44),(R u44 (R u34 Z2131 34) 44)⟩,⟨(R u121 Z3137 121),Z7459,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z732,Z4700,Z732,Z732⟩,⟨(R u91 Z1385 91),Z5996,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2417,Z6834,Z2417,Z2417⟩,⟨Z3300,(R Z7707 u104 104),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3620,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z911,(R Z4903 u8 8),Z911,Z911⟩,⟨Z1550,Z6289,Z1550,Z1550⟩,⟨Z2681,Z7053,Z2681,Z2681⟩⟩,⟨⟨(R Z350 u69 69),(R Z3988 u8 8),(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u85 Z1070 85),(R Z5155 u36 36),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1799,Z6492,Z1799,Z1799⟩,⟨(R u121 Z2944 121),(R Z7312 u104 104),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z618,Z4416,Z618,Z618⟩,⟨Z1229,Z5656,Z1229,Z1229⟩,⟨(R u44 Z2226 44),Z6726,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u110 Z3194 110),Z7510,(R u110 Z3194 110),(R u110 Z3194 110)⟩⟩,⟨⟨Z764,(R Z4755 u8 8),Z764,Z764⟩,⟨(R u27 Z1403 27),Z6042,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2444,Z6883,Z2444,Z2444⟩,⟨Z3339,Z7790,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3690,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z935,Z5022,Z935,Z935⟩,⟨(R u91 Z1586 91),Z6329,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R (R u118 (R Z2801 u117 117) 118) u120 120),Z7081,(R (R u118 (R Z2801 u117 117) 118) u120 120),(R (R u118 (R Z2801 u117 117) 118) u120 120)⟩⟩,⟨⟨(R Z405 u104 104),Z4056,(R Z405 u104 104),(R Z405 u104 104)⟩,⟨(R u85 Z1126 85),Z5190,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u37 Z1885 37),Z6528,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u121 Z2976 121),Z7366,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z668 u69 69),Z4520,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5789,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u110 (R u101 Z2311 101) 110),Z6767,(R u110 (R u101 Z2311 101) 110),(R u110 (R u101 Z2311 101) 110)⟩,⟨Z3239,Z7557,Z3239,Z3239⟩⟩,⟨⟨Z789,(R Z4775 u8 8),Z789,Z789⟩,⟨(R Z1473 u21 21),Z6093,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨(R u121 Z2523 121),(R Z6924 u104 104),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3508,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z823,(R Z4838 u8 8),Z823,Z823⟩,⟨Z1514,(R Z6140 u104 104),Z1514,Z1514⟩,⟨Z2616,Z6971,Z2616,Z2616⟩⟩,⟨⟨Z192,Z3828,Z192,Z192⟩,⟨Z1011,Z5086,Z1011,Z1011⟩,⟨Z1642,Z6382,Z1642,Z1642⟩,⟨(R u56 Z2865 56),Z7126,(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨(R u74 Z506 74),Z4164,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R u85 Z1175 85),Z5403,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u101 Z1998 101),(R Z6612 u104 104),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z3096,Z7430,Z3096,Z3096⟩⟩,⟨⟨Z711,Z4624,Z711,Z711⟩,⟨(R u27 Z1367 27),Z5966,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨Z2382,Z6801,Z2382,Z2382⟩,⟨(R u56 Z3275 56),(R Z7666 u104 104),(R u56 Z3275 56),(R u56 Z3275 56)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3575,(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨Z883,(R (R Z4867 u8 8) u36 36),Z883,Z883⟩,⟨Z1531,Z6249,Z1531,Z1531⟩,⟨Z2649,Z7007,Z2649,Z2649⟩⟩,⟨⟨Z300,Z3874,Z300,Z300⟩,⟨Z1031,Z5131,Z1031,Z1031⟩,⟨(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38),(R Z6461 u104 104),(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38)⟩,⟨(R u57 Z2929 57),Z7172,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z565,Z4304,Z565,Z565⟩,⟨Z1199,(R Z5472 u36 36),Z1199,Z1199⟩,⟨(R u44 Z2171 44),Z6697,(R u44 Z2171 44),(R u44 Z2171 44)⟩,⟨(R u121 Z3150 121),(R Z7466 u104 104),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z737,Z4728,Z737,Z737⟩,⟨(R u91 Z1390 91),Z6010,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2425,(R Z6848 u104 104),Z2425,Z2425⟩,⟨Z3309,Z7723,Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3639,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z920,Z4924,Z920,Z920⟩,⟨(R u27 Z1554 27),Z6301,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2688,Z7059,Z2688,Z2688⟩⟩,⟨⟨Z382,(R Z4004 u8 8),Z382,Z382⟩,⟨(R (R u85 (R Z1092 u69 69) 85) u117 117),Z5162,(R (R u85 (R Z1092 u69 69) 85) u117 117),(R (R u85 (R Z1092 u69 69) 85) u117 117)⟩,⟨Z1813,(R Z6502 u104 104),Z1813,Z1813⟩,⟨(R u57 Z2948 57),Z7332,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z639,Z4444,Z639,Z639⟩,⟨Z1235,(R Z5710 u36 36),Z1235,Z1235⟩,⟨(R u44 Z2233 44),Z6732,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u118 (R u110 Z3198 110) 118),Z7517,(R u118 (R u110 Z3198 110) 118),(R u118 (R u110 Z3198 110) 118)⟩⟩,⟨⟨Z772,(R Z4759 u8 8),Z772,Z772⟩,⟨(R u91 Z1422 91),Z6054,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u44 Z2454 44),Z6889,(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨Z3353,(R Z7808 u104 104),Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z172,Z3696,Z172,Z172⟩,⟨(R u91 Z964 91),Z5039,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u91 Z1596 91),Z6342,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R (R u118 (R Z2805 u102 102) 118) u120 120),(R Z7087 u104 104),(R (R u118 (R Z2805 u102 102) 118) u120 120),(R (R u118 (R Z2805 u102 102) 118) u120 120)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z4072,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u118 (R u85 Z1130 85) 118),Z5211,(R u118 (R u85 Z1130 85) 118),(R u118 (R u85 Z1130 85) 118)⟩,⟨(R u101 Z1898 101),Z6532,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u121 Z2980 121),(R Z7375 u104 104),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z673,Z4536,Z673,Z673⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5829,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u101 Z2320 101),Z6774,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3246,Z7563,Z3246,Z3246⟩⟩,⟨⟨(R Z801 u8 8),(R Z4781 u8 8),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1483,Z6100,Z1483,Z1483⟩,⟨(R u34 Z2551 34),Z6932,(R u34 Z2551 34),(R u34 Z2551 34)⟩,Z3403⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3539,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z827,(R Z4850 u8 8),Z827,Z827⟩,⟨Z1519,Z6154,Z1519,Z1519⟩,⟨Z2626,Z6978,Z2626,Z2626⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3839,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1015,Z5101,Z1015,Z1015⟩,⟨Z1650,Z6388,Z1650,Z1650⟩,⟨(R u56 Z2869 56),Z7141,(R u56 Z2869 56),(R u56 Z2869 56)⟩⟩,⟨⟨(R u74 Z510 74),(R Z4216 u36 36),(R u74 Z510 74),(R u74 Z510 74)⟩,⟨Z1180,Z5436,Z1180,Z1180⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R Z6622 u104 104),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R Z3102 u108 108),(R Z7436 u104 104),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u110 (R u74 Z715 74) 110),Z4648,(R u110 (R u74 Z715 74) 110),(R u110 (R u74 Z715 74) 110)⟩,⟨(R u27 Z1377 27),Z5976,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2401,Z6818,Z2401,Z2401⟩,⟨(R u56 Z3281 56),Z7683,(R u56 Z3281 56),(R u56 Z3281 56)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3589,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z894,(R Z4887 u8 8),Z894,Z894⟩,⟨Z1538,(R Z6261 u104 104),Z1538,Z1538⟩,⟨Z2656,(R Z7014 u104 104),Z2656,Z2656⟩⟩,⟨⟨(R Z324 u8 8),Z3880,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1035,Z5137,Z1035,Z1035⟩,⟨Z1765,Z6474,Z1765,Z1765⟩,⟨(R u121 Z2933 121),Z7298,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u74 Z592 74),Z4328,(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R u56 Z1208 56),Z5507,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z2211,Z6710,Z2211,Z2211⟩,⟨(R Z3180 u54 54),Z7482,(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨Z751,(R Z4740 u8 8),Z751,Z751⟩,⟨Z1394,Z6021,Z1394,Z1394⟩,⟨Z2431,(R Z6858 u104 104),Z2431,Z2431⟩,⟨(R Z3314 u120 120),Z7729,(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3645,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z925,Z4983,Z925,Z925⟩,⟨(R u27 Z1565 27),Z6305,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2695 u120 120),Z7068,(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨Z390,(R Z4020 u8 8),Z390,Z390⟩,⟨Z1106,Z5172,Z1106,Z1106⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),Z6515,(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,⟨(R u57 Z2952 57),Z7339,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z644,Z4468,Z644,Z644⟩,⟨Z1244,Z5737,Z1244,Z1244⟩,⟨(R u44 Z2242 44),Z6737,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u118 Z3202 118),(R Z7531 u104 104),(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩,⟨⟨Z776,(R Z4765 u8 8),Z776,Z776⟩,⟨(R u91 Z1426 91),Z6066,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2471,Z6896,Z2471,Z2471⟩,⟨Z3372,(R Z7814 u104 104),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z176,Z3752,Z176,Z176⟩,⟨(R u91 Z973 91),Z5065,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1614,Z6348,Z1614,Z1614⟩,⟨(R u56 Z2811 56),Z7094,(R u56 Z2811 56),(R u56 Z2811 56)⟩⟩,⟨⟨(R u65 Z450 65),Z4088,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u118 Z1134 118),Z5261,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R u37 Z1960 37),Z6584,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7399,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u74 Z698 74),(R Z4556 u36 36),(R u74 Z698 74),(R u74 Z698 74)⟩,⟨Z1307,Z5894,Z1307,Z1307⟩,⟨(R u110 Z2359 110),Z6779,(R u110 Z2359 110),(R u110 Z2359 110)⟩,⟨Z3260,Z7638,Z3260,Z3260⟩⟩,⟨⟨Z806,(R Z4794 u8 8),Z806,Z806⟩,⟨Z1500,Z6112,Z1500,Z1500⟩,⟨(R u118 Z2568 118),Z6941,(R u118 Z2568 118),(R u118 Z2568 118)⟩,Z3446⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3550,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u1 Z833 1),(R Z4856 u8 8),(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1523,Z6166,Z1523,Z1523⟩,⟨Z2639,(R Z6984 u104 104),Z2639,Z2639⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3859,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1021,Z5109,Z1021,Z1021⟩,⟨Z1654,Z6398,Z1654,Z1654⟩,⟨(R u56 Z2879 56),(R Z7148 u104 104),(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨(R u91 Z544 91),Z4248,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1184,Z5456,Z1184,Z1184⟩,⟨(R u121 Z2106 121),(R Z6628 u104 104),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z3112 57),Z7443,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z726,Z4676,Z726,Z726⟩,⟨(R u91 Z1381 91),Z5986,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2407,Z6825,Z2407,Z2407⟩,⟨Z3293,Z7700,Z3293,Z3293⟩⟩⟩,⟨⟨⟨Z88,Z3614,Z88,Z88⟩,⟨Z904,(R Z4893 u8 8),Z904,Z904⟩,⟨Z1542,Z6273,Z1542,Z1542⟩,⟨(R u56 Z2665 56),Z7030,(R u56 Z2665 56),(R u56 Z2665 56)⟩⟩,⟨⟨Z336,Z3884,Z336,Z336⟩,⟨Z1039,(R Z5149 u36 36),Z1039,Z1039⟩,⟨(R (R Z1789 u33 33) u36 36),Z6485,(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,⟨(R u121 Z2938 121),Z7305,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u74 Z603 74),Z4372,(R u74 Z603 74),(R u74 Z603 74)⟩,⟨(R u56 Z1216 56),Z5601,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R Z2220 u108 108),Z6717,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u110 Z3187 110),Z7503,(R u110 Z3187 110),(R u110 Z3187 110)⟩⟩,⟨⟨Z755,(R Z4751 u8 8),Z755,Z755⟩,⟨(R u27 Z1398 27),Z6030,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u44 Z2440 44),Z6874,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3319,(R Z7774 u104 104),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z139,Z3663,Z139,Z139⟩,⟨Z931,(R Z5013 u36 36),Z931,Z931⟩,⟨(R u27 Z1572 27),Z6316,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u37 Z2712 37),(R Z7074 u104 104),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R Z401 u104 104),(R Z4040 u8 8),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u85 Z1122 85),Z5180,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R (R Z1869 u104 104) u108 108),Z6519,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R u57 Z2956 57),Z7349,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z656,Z4496,Z656,Z656⟩,⟨(R Z1251 u120 120),(R Z5773 u36 36),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u37 Z2291 37),Z6746,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3219,(R Z7541 u104 104),Z3219,Z3219⟩⟩,⟨⟨Z781,(R Z4769 u8 8),Z781,Z781⟩,⟨(R u91 Z1430 91),Z6082,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u57 Z2493 57),Z6917,(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3378,Z7848,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z184,Z3757,Z184,Z184⟩,⟨(R u91 Z982 91),Z5072,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1623,Z6357,Z1623,Z1623⟩,⟨Z2824,Z7113,Z2824,Z2824⟩⟩,⟨⟨(R u74 Z495 74),Z4112,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R u118 Z1139 118),Z5350,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R u37 Z1970 37),Z6593,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7406,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u74 Z702 74),(R Z4572 u36 36),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u74 Z1345 74),Z5910,(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R u110 Z2367 110),(R Z6785 u104 104),(R u110 Z2367 110),(R u110 Z2367 110)⟩,⟨Z3265,(R Z7652 u104 104),Z3265,Z3265⟩⟩,⟨⟨Z812,(R Z4805 u8 8),Z812,Z812⟩,⟨Z1504,Z6121,Z1504,Z1504⟩,⟨(R u118 Z2580 118),Z6947,(R u118 Z2580 118),(R u118 Z2580 118)⟩,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3489,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z820,(R Z4831 u8 8),Z820,Z820⟩,⟨Z1511,Z6133,Z1511,Z1511⟩,⟨Z2606,Z6955,Z2606,Z2606⟩⟩,⟨⟨Z189,Z3787,Z189,Z189⟩,⟨Z1005,Z5082,Z1005,Z1005⟩,⟨Z1635,(R Z6370 u104 104),Z1635,Z1635⟩,⟨(R (R Z2856 u117 117) u120 120),(R Z7120 u104 104),(R (R Z2856 u117 117) u120 120),(R (R Z2856 u117 117) u120 120)⟩⟩,⟨⟨(R u74 Z501 74),(R Z4152 u36 36),(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1167,(R Z5377 u36 36),Z1167,Z1167⟩,⟨(R u101 Z1995 101),Z6600,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u44 Z3069 44),Z7425,(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨(R u74 Z708 74),Z4596,(R u74 Z708 74),(R u74 Z708 74)⟩,⟨(R u27 Z1362 27),Z5957,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u110 (R Z2379 u102 102) 110),Z6795,(R u110 (R Z2379 u102 102) 110),(R u110 (R Z2379 u102 102) 110)⟩,⟨Z3271,(R Z7662 u104 104),Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3570,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z866 65),(R (R Z4861 u8 8) u36 36),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1528,Z6237,Z1528,Z1528⟩,⟨Z2646,(R Z7001 u104 104),Z2646,Z2646⟩⟩,⟨⟨(R (R Z296 u69 69) u102 102),Z3866,(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,⟨Z1028,(R Z5117 u36 36),Z1028,Z1028⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6457,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u57 Z2918 57),Z7166,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u91 Z557 91),Z4272,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u85 Z1190 85),(R Z5467 u36 36),(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u110 (R u74 Z2150 74) 110),Z6693,(R u110 (R u74 Z2150 74) 110),(R u110 (R u74 Z2150 74) 110)⟩,⟨(R u121 Z3138 121),Z7460,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z733,Z4704,Z733,Z733⟩,⟨(R u91 Z1387 91),(R Z5997 u104 104),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2418,Z6835,Z2418,Z2418⟩,⟨Z3302,(R Z7708 u104 104),Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3632,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z913,Z4910,Z913,Z913⟩,⟨Z1551,Z6293,Z1551,Z1551⟩,⟨Z2682,Z7054,Z2682,Z2682⟩⟩,⟨⟨(R Z352 u69 69),(R Z3992 u8 8),(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u85 Z1073 85),(R Z5156 u36 36),(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨Z1801,Z6497,Z1801,Z1801⟩,⟨(R u121 Z2945 121),Z7315,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z619,Z4428,Z619,Z619⟩,⟨Z1230,Z5690,Z1230,Z1230⟩,⟨(R u44 Z2227 44),Z6727,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u118 Z3195 118),Z7511,(R u118 Z3195 118),(R u118 Z3195 118)⟩⟩,⟨⟨Z765,(R Z4756 u8 8),Z765,Z765⟩,⟨(R u27 Z1404 27),Z6044,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2445,Z6885,Z2445,Z2445⟩,⟨Z3341,Z7792,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3691,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u27 Z941 27),Z5026,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u91 Z1590 91),Z6330,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R (R u118 (R (R Z2802 u102 102) u117 117) 118) u120 120),Z7083,(R (R u118 (R (R Z2802 u102 102) u117 117) 118) u120 120),(R (R u118 (R (R Z2802 u102 102) u117 117) 118) u120 120)⟩⟩,⟨⟨Z406,Z4060,Z406,Z406⟩,⟨(R u85 Z1127 85),Z5191,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R (R u37 (R Z1888 u33 33) 37) u38 38),Z6529,(R (R u37 (R Z1888 u33 33) 37) u38 38),(R (R u37 (R Z1888 u33 33) 37) u38 38)⟩,⟨(R u121 Z2977 121),Z7368,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z669 u69 69),Z4524,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5793,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u101 Z2313 101),Z6768,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3240,Z7559,Z3240,Z3240⟩⟩,⟨⟨Z790,(R Z4776 u8 8),Z790,Z790⟩,⟨(R u85 Z1475 85),Z6094,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R u121 Z2529 121),Z6928,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3386⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3509,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z824,(R Z4842 u8 8),Z824,Z824⟩,⟨Z1515,Z6149,Z1515,Z1515⟩,⟨Z2619,Z6973,Z2619,Z2619⟩⟩,⟨⟨Z193,Z3829,Z193,Z193⟩,⟨Z1012,Z5087,Z1012,Z1012⟩,⟨Z1646,Z6385,Z1646,Z1646⟩,⟨(R u56 Z2866 56),Z7127,(R u56 Z2866 56),(R u56 Z2866 56)⟩⟩,⟨⟨(R u74 Z507 74),Z4180,(R u74 Z507 74),(R u74 Z507 74)⟩,⟨(R u85 Z1176 85),Z5405,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u101 Z1999 101),(R Z6613 u104 104),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R Z3099 u108 108),Z7432,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u110 Z712 110),Z4632,(R u110 Z712 110),(R u110 Z712 110)⟩,⟨(R u27 Z1368 27),Z5968,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨Z2388,Z6802,Z2388,Z2388⟩,⟨Z3277,Z7678,Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3577,(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨Z884,(R Z4875 u8 8),Z884,Z884⟩,⟨Z1533,Z6250,Z1533,Z1533⟩,⟨Z2651,Z7008,Z2651,Z2651⟩⟩,⟨⟨(R Z321 u8 8),Z3875,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1032,Z5132,Z1032,Z1032⟩,⟨(R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38),(R Z6462 u104 104),(R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38)⟩,⟨(R u121 Z2930 121),Z7293,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z582,Z4308,Z582,Z582⟩,⟨Z1201,Z5481,Z1201,Z1201⟩,⟨(R u44 Z2175 44),Z6698,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R Z3155 u117 117),(R Z7467 u104 104),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z739,Z4732,Z739,Z739⟩,⟨(R u91 Z1391 91),Z6013,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2426,Z6852,Z2426,Z2426⟩,⟨(R Z3311 u120 120),Z7725,(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3641,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z921,Z4980,Z921,Z921⟩,⟨(R u27 Z1558 27),Z6302,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2689,(R Z7060 u104 104),Z2689,Z2689⟩⟩,⟨⟨Z384,(R Z4008 u8 8),Z384,Z384⟩,⟨(R (R u85 (R Z1093 u69 69) 85) u117 117),Z5163,(R (R u85 (R Z1093 u69 69) 85) u117 117),(R (R u85 (R Z1093 u69 69) 85) u117 117)⟩,⟨Z1814,(R Z6504 u104 104),Z1814,Z1814⟩,⟨(R u57 Z2949 57),Z7334,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z640,Z4452,Z640,Z640⟩,⟨Z1238,(R Z5716 u36 36),Z1238,Z1238⟩,⟨(R u44 Z2235 44),Z6733,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u118 Z3199 118),Z7518,(R u118 Z3199 118),(R u118 Z3199 118)⟩⟩,⟨⟨Z773,(R Z4760 u8 8),Z773,Z773⟩,⟨(R u91 Z1423 91),Z6056,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2455,Z6890,Z2455,Z2455⟩,⟨Z3355,(R Z7810 u104 104),Z3355,Z3355⟩⟩⟩,⟨⟨⟨Z173,Z3727,Z173,Z173⟩,⟨(R u91 Z967 91),Z5057,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u91 Z1597 91),Z6344,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2806,Z7090,Z2806,Z2806⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4076,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u118 (R u85 Z1131 85) 118),Z5215,(R u118 (R u85 Z1131 85) 118),(R u118 (R u85 Z1131 85) 118)⟩,⟨(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u117 117),(R Z6570 u104 104),(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u117 117),(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u117 117)⟩,⟨(R u121 Z2981 121),(R Z7376 u104 104),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z674,Z4544,Z674,Z674⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5851,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z2322 101),Z6775,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3247,Z7566,Z3247,Z3247⟩⟩,⟨⟨(R Z802 u8 8),(R Z4788 u8 8),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u85 Z1487 85),Z6105,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R u34 Z2557 34),Z6934,(R u34 Z2557 34),(R u34 Z2557 34)⟩,Z3441⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3540,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z828,(R Z4851 u8 8),Z828,Z828⟩,⟨Z1520,Z6156,Z1520,Z1520⟩,⟨Z2627,Z6980,Z2627,Z2627⟩⟩,⟨⟨Z247,Z3841,Z247,Z247⟩,⟨Z1016,Z5106,Z1016,Z1016⟩,⟨Z1651,Z6393,Z1651,Z1651⟩,⟨(R u56 Z2876 56),Z7143,(R u56 Z2876 56),(R u56 Z2876 56)⟩⟩,⟨⟨(R u74 Z511 74),Z4224,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨Z1181,Z5442,Z1181,Z1181⟩,⟨(R u57 Z2067 57),(R Z6624 u104 104),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R Z3103 u108 108),Z7439,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R u110 (R u74 Z716 74) 110),Z4664,(R u110 (R u74 Z716 74) 110),(R u110 (R u74 Z716 74) 110)⟩,⟨(R u91 Z1378 91),Z5981,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2403,Z6820,Z2403,Z2403⟩,⟨(R u56 Z3282 56),Z7684,(R u56 Z3282 56),(R u56 Z3282 56)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3602,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z896,(R Z4888 u8 8),Z896,Z896⟩,⟨Z1539,(R Z6262 u104 104),Z1539,Z1539⟩,⟨(R u56 Z2658 56),(R Z7015 u104 104),(R u56 Z2658 56),(R u56 Z2658 56)⟩⟩,⟨⟨Z326,Z3881,Z326,Z326⟩,⟨Z1036,Z5141,Z1036,Z1036⟩,⟨(R (R Z1786 u33 33) u36 36),Z6477,(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,⟨(R u121 Z2934 121),(R Z7299 u104 104),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u74 Z593 74),(R Z4332 u36 36),(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u56 Z1210 56),Z5508,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z2214,Z6712,Z2214,Z2214⟩,⟨(R (R Z3182 u46 46) u54 54),Z7484,(R (R Z3182 u46 46) u54 54),(R (R Z3182 u46 46) u54 54)⟩⟩,⟨⟨Z752,(R (R Z4741 u8 8) u36 36),Z752,Z752⟩,⟨(R u27 Z1395 27),Z6022,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2432,(R Z6859 u104 104),Z2432,Z2432⟩,⟨(R Z3315 u120 120),Z7732,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3647,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z927,Z4988,Z927,Z927⟩,⟨(R u27 Z1566 27),Z6306,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2696 u120 120),Z7070,(R Z2696 u120 120),(R Z2696 u120 120)⟩⟩,⟨⟨Z391,(R Z4024 u8 8),Z391,Z391⟩,⟨Z1107,Z5175,Z1107,Z1107⟩,⟨(R (R (R Z1866 u98 98) u104 104) u108 108),Z6516,(R (R (R Z1866 u98 98) u104 104) u108 108),(R (R (R Z1866 u98 98) u104 104) u108 108)⟩,⟨(R u57 Z2953 57),Z7341,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z647,Z4472,Z647,Z647⟩,⟨Z1248,(R Z5761 u36 36),Z1248,Z1248⟩,⟨(R u44 (R Z2248 u36 36) 44),Z6739,(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,⟨(R u110 Z3203 110),Z7535,(R u110 Z3203 110),(R u110 Z3203 110)⟩⟩,⟨⟨Z777,(R Z4766 u8 8),Z777,Z777⟩,⟨(R u91 Z1427 91),Z6068,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u110 Z2477 110),Z6897,(R u110 Z2477 110),(R u110 Z2477 110)⟩,⟨Z3373,(R Z7817 u104 104),Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z179,Z3753,Z179,Z179⟩,⟨(R u91 Z977 91),Z5066,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1620,Z6353,Z1620,Z1620⟩,⟨(R u56 Z2813 56),Z7107,(R u56 Z2813 56),(R u56 Z2813 56)⟩⟩,⟨⟨(R u74 Z488 74),Z4092,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u118 Z1136 118),(R Z5269 u36 36),(R u118 Z1136 118),(R u118 Z1136 118)⟩,⟨(R u37 Z1961 37),Z6585,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7400,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z699,(R Z4560 u36 36),Z699,Z699⟩,⟨Z1329,Z5898,Z1329,Z1329⟩,⟨(R u110 Z2361 110),Z6781,(R u110 Z2361 110),(R u110 Z2361 110)⟩,⟨Z3262,Z7639,Z3262,Z3262⟩⟩,⟨⟨Z808,(R Z4796 u8 8),Z808,Z808⟩,⟨Z1501,Z6113,Z1501,Z1501⟩,⟨Z2571,Z6942,Z2571,Z2571⟩,Z3460⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3563,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u1 Z840 1),(R Z4857 u8 8),(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1524,Z6168,Z1524,Z1524⟩,⟨Z2641,Z6987,Z2641,Z2641⟩⟩,⟨⟨(R Z272 u38 38),Z3860,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1022,Z5110,Z1022,Z1022⟩,⟨Z1655,Z6400,Z1655,Z1655⟩,⟨(R u56 (R Z2880 u54 54) 56),(R Z7150 u104 104),(R u56 (R Z2880 u54 54) 56),(R u56 (R Z2880 u54 54) 56)⟩⟩,⟨⟨(R u91 Z548 91),Z4252,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u85 Z1186 85),Z5457,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z2112,Z6681,Z2112,Z2112⟩,⟨(R u57 Z3116 57),(R Z7453 u104 104),(R u57 Z3116 57),(R u57 Z3116 57)⟩⟩,⟨⟨Z728,Z4684,Z728,Z728⟩,⟨(R u91 Z1382 91),Z5988,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2413,Z6827,Z2413,Z2413⟩,⟨Z3294,Z7701,Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3615,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z906,(R Z4895 u8 8),Z906,Z906⟩,⟨Z1544,Z6277,Z1544,Z1544⟩,⟨Z2675,Z7032,Z2675,Z2675⟩⟩,⟨⟨(R Z347 u69 69),(R Z3976 u8 8),(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1040,(R Z5150 u36 36),Z1040,Z1040⟩,⟨(R Z1791 u33 33),Z6486,(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨(R u121 Z2941 121),Z7306,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u74 Z605 74),Z4380,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u56 Z1219 56),(R Z5616 u36 36),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R Z2221 u108 108),Z6719,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨Z3188,(R Z7504 u104 104),Z3188,Z3188⟩⟩,⟨⟨Z758,(R Z4752 u8 8),Z758,Z758⟩,⟨(R u27 Z1399 27),Z6032,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u44 Z2441 44),Z6876,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3321,(R Z7775 u104 104),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z141,Z3665,Z141,Z141⟩,⟨Z932,(R Z5014 u36 36),Z932,Z932⟩,⟨(R u91 Z1580 91),(R Z6317 u104 104),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u37 Z2714 37),Z7077,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R Z402 u104 104),(R Z4044 u8 8),(R Z402 u104 104),(R Z402 u104 104)⟩,⟨(R u85 Z1123 85),Z5181,(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R (R (R Z1870 u98 98) u104 104) u108 108),Z6520,(R (R (R Z1870 u98 98) u104 104) u108 108),(R (R (R Z1870 u98 98) u104 104) u108 108)⟩,⟨(R u121 Z2973 121),Z7351,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z660,Z4504,Z660,Z660⟩,⟨(R Z1252 u120 120),(R Z5774 u36 36),(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R u110 (R u101 Z2304 101) 110),Z6747,(R u110 (R u101 Z2304 101) 110),(R u110 (R u101 Z2304 101) 110)⟩,⟨Z3233,(R Z7542 u104 104),Z3233,Z3233⟩⟩,⟨⟨Z783,(R Z4771 u8 8),Z783,Z783⟩,⟨Z1447,Z6084,Z1447,Z1447⟩,⟨(R u57 Z2497 57),Z6918,(R u57 Z2497 57),(R u57 Z2497 57)⟩,⟨Z3380,Z7851,Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z185,Z3776,Z185,Z185⟩,⟨Z989,Z5074,Z989,Z989⟩,⟨Z1626,Z6358,Z1626,Z1626⟩,⟨Z2850,Z7114,Z2850,Z2850⟩⟩,⟨⟨(R u74 Z497 74),Z4116,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u118 Z1140 118),(R Z5353 u36 36),(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u37 Z1971 37),Z6594,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7407,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u74 Z703 74),(R Z4580 u36 36),(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u74 Z1347 74),Z5918,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u110 Z2368 110),Z6789,(R u110 Z2368 110),(R u110 Z2368 110)⟩,⟨(R u56 Z3266 56),Z7655,(R u56 Z3266 56),(R u56 Z3266 56)⟩⟩,⟨⟨Z813,(R Z4808 u8 8),Z813,Z813⟩,⟨Z1505,Z6122,Z1505,Z1505⟩,⟨(R u118 Z2585 118),Z6948,(R u118 Z2585 118),(R u118 Z2585 118)⟩,Z3472⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36765 ok36765)
