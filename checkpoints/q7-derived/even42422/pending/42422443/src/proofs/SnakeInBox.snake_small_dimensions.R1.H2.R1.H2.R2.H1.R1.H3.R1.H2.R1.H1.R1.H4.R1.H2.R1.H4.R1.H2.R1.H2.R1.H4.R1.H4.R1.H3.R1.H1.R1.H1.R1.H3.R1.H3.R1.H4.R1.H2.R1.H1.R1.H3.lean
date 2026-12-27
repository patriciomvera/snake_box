import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1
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
private def s11829 : Store4 := (node (node (node (node (node (lf 57349) (lf 12839492372788973043740) (lf 12013748250) (lf 57349)) (node (lf 2080579607) (lf 138554371768492) (lf 10737680398) (lf 2080579607)) (node (lf 8412490009117514285188) (lf 3227907) (lf 129754989428796) (lf 8412490009117514285188)) (node (lf 138001394393243) (lf 3195245) (lf 138001394393243) (lf 138001394393243))) (node (node (lf 2483134469) (lf 70925010329633) (lf 16577495108) (lf 2483134469)) (node (lf 85232590957989897410068490) (lf 1728691) (lf 1044942872669356046) (lf 85232590957989897410068490)) (node (lf 1044936279962452104) (lf 3244303) (lf 127558113624156) (lf 1044936279962452104)) (node (lf 565315) (lf 10201464856) (lf 565315) (lf 565315))) (node (node (lf 4765048839) (lf 130307766132901) (lf 1466478) (lf 4765048839)) (node (lf 121506840682651) (lf 1121531563521933496) (lf 127553684439066) (lf 121506840682651)) (node (lf 103915460010125) (lf 3547567) (lf 103915460010125) (lf 103915460010125)) (node (lf 14430150867) (lf 1144019866924875840) (lf 14430150867) (lf 14430150867))) (node (node (lf 1215997190170861578) (lf 62129454243881) (lf 140746616209416) (lf 1215997190170861578)) (node (lf 52229017165839) (lf 141304224522429) (lf 127554087092256) (lf 52229017165839)) (node (lf 9002857885867424759972) (lf 3342667) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5839167513) (lf 1144040757645934694) (lf 5839167513) (lf 5839167513)))) (node (node (node (lf 286727) (lf 14832795804) (lf 12013797408) (lf 286727)) (node (lf 10671546515) (lf 62129856946281) (lf 1153011673150554126) (lf 10671546515)) (node (lf 3154452519) (lf 3211529) (lf 13154107460) (lf 3154452519)) (node (lf 4228341791) (lf 3285391) (lf 4228341791) (lf 4228341791))) (node (node (lf 13221568645) (lf 7181492323) (lf 14764703795) (lf 13221568645)) (node (lf 1286173) (lf 16712114405) (lf 7382745102) (lf 1286173)) (node (lf 12483657890) (lf 3244315) (lf 15570108510) (lf 12483657890)) (node (lf 1459212463387459588) (lf 11275075624) (lf 1459212463387459588) (lf 1459212463387459588))) (node (node (lf 1188972292462395396) (lf 134706081079461) (lf 9126920200) (lf 1188972292462395396)) (node (lf 103914386186381) (lf 16980598971) (lf 90170691190816) (lf 103914386186381)) (node (lf 61027123585039) (lf 3260741) (lf 61027123585039) (lf 61027123585039)) (node (lf 14295916741) (lf 15435874400) (lf 14295916741) (lf 14295916741))) (node (node (lf 1319049) (lf 66527500738601) (lf 87970325725196) (lf 1319049)) (node (lf 1318945) (lf 70927023726687) (lf 103365099356196) (lf 1318945)) (node (lf 1515687) (lf 3178845) (lf 1515687) (lf 1515687)) (node (lf 8120967193) (lf 12013600776) (lf 8120967193) (lf 8120967193)))) (node (node (node (lf 1204357) (lf 12913153249393756520478) (lf 11006271524) (lf 1204357)) (node (lf 2214797321) (lf 111830139851395718072385586) (lf 14764703758) (lf 2214797321)) (node (lf 1384489) (lf 3178765) (lf 140750642741316) (lf 1384489)) (node (lf 12819325103) (lf 3252619) (lf 12819325103) (lf 12819325103))) (node (node (lf 1351813) (lf 59930430971941) (lf 770099) (lf 1351813)) (node (lf 51129237069837) (lf 974935) (lf 87971265249306) (lf 51129237069837)) (node (lf 59926403915789) (lf 3277089) (lf 129757942218856) (lf 59926403915789)) (node (lf 15302434948) (lf 136350717116456) (lf 15302434948) (lf 15302434948))) (node (node (lf 1155085) (lf 9003056068993060733092) (lf 90169080578056) (lf 1155085)) (node (lf 14832378013) (lf 70926889361469) (lf 8117306070738196004896) (lf 14832378013)) (node (lf 417827) (lf 3211591) (lf 417827) (lf 417827)) (node (lf 1098999269653364932) (lf 136354743648356) (lf 1098999269653364932) (lf 1098999269653364932))) (node (node (lf 1728659) (lf 59930565189677) (lf 9395814412) (lf 1728659)) (node (lf 1351717) (lf 2105473) (lf 11006623780) (lf 1351717)) (node (lf 1368215) (lf 3342685) (lf 1368215) (lf 1368215)) (node (lf 8255152219) (lf 882803942382665736) (lf 8255152219) (lf 8255152219)))) (node (node (node (lf 1089541) (lf 70925010329693) (lf 12616958003) (lf 1089541)) (node (lf 85231410240267290920763402) (lf 2007251) (lf 901134) (lf 85231410240267290920763402)) (node (lf 10920940896786378440740) (lf 3293453) (lf 15838576710) (lf 10920940896786378440740)) (node (lf 70922862567457) (lf 3383707) (lf 70922862567457) (lf 70922862567457))) (node (node (lf 1006706695) (lf 128108474425509) (lf 15570108467) (lf 1006706695)) (node (lf 51131384602653) (lf 2023639) (lf 107762474844186) (lf 51131384602653)) (node (lf 15906218149) (lf 3408183) (lf 15906218149) (lf 15906218149)) (node (lf 1468229558381068294) (lf 117660227125306) (lf 1468229558381068294) (lf 1468229558381068294))) (node (node (lf 9887652997285959254020) (lf 1108013067185963174) (lf 120955406614536) (lf 9887652997285959254020)) (node (lf 14832607389) (lf 141304224768237) (lf 107762877497376) (lf 14832607389)) (node (lf 1466531) (lf 3162443) (lf 1466531) (lf 1466531)) (node (lf 16510542034) (lf 136347495825504) (lf 16510542034) (lf 16510542034))) (node (node (lf 810733705035399300) (lf 13429788191944845590572) (lf 129751768203276) (lf 810733705035399300)) (node (lf 88255274414894044026257412) (lf 70926889525313) (lf 12617039932) (lf 88255274414894044026257412)) (node (lf 1531963) (lf 3318163) (lf 1531963) (lf 1531963)) (node (lf 1810525) (lf 1466382) (lf 1810525) (lf 1810525))))) (node (node (node (node (lf 155653) (lf 12839492374438441811996) (lf 16577151002) (lf 155653)) (node (lf 5838675991) (lf 62129856897071) (lf 87968312459278) (lf 5838675991)) (node (lf 8412526037914533249156) (lf 3252619) (lf 140750105870396) (lf 8412526037914533249156)) (node (lf 12819325083) (lf 3244397) (lf 12819325083) (lf 12819325083))) (node (node (lf 4630618117) (lf 6510321697) (lf 573491) (lf 4630618117)) (node (lf 837756402579759250) (lf 9224480056518695862450) (lf 107759522054158) (lf 837756402579759250)) (node (lf 12550774947) (lf 3260687) (lf 129757136912476) (lf 12550774947)) (node (lf 581699) (lf 136349643374616) (lf 581699) (lf 581699))) (node (node (lf 91269532549255) (lf 134705812644037) (lf 103360401735731) (lf 91269532549255)) (node (lf 10537361549) (lf 8523849851) (lf 129752707727386) (lf 10537361549)) (node (lf 130304812884109) (lf 3178821) (lf 130304812884109) (lf 130304812884109)) (node (lf 1744981) (lf 14362083414) (lf 1744981) (lf 1744981))) (node (node (lf 9961448981879698046982) (lf 66527500754985) (lf 8117450172732132589576) (lf 9961448981879698046982)) (node (lf 52228882915343) (lf 139104127525053) (lf 129753110380576) (lf 52228882915343)) (node (lf 93696104730989123072213014) (lf 3162451) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 8120967255) (lf 1144050653250650224) (lf 8120967255) (lf 8120967255)))) (node (node (node (lf 548871) (lf 16913244316) (lf 16577200160) (lf 548871)) (node (lf 10671546503) (lf 70926084202605) (lf 12616957966) (lf 10671546503)) (node (lf 11745435815) (lf 3227913) (lf 127556503011396) (lf 11745435815)) (node (lf 4228243487) (lf 3391859) (lf 4228243487) (lf 4228243487))) (node (node (lf 1155205) (lf 15504023779) (lf 14765416540) (lf 1155205)) (node (lf 18143888236557) (lf 16443547861) (lf 140746079059982) (lf 18143888236557)) (node (lf 1417261) (lf 3277083) (lf 15838576734) (lf 1417261)) (node (lf 1459221259480481796) (lf 125355600674856) (lf 1459221259480481796) (lf 1459221259480481796))) (node (node (lf 106507) (lf 130307497435301) (lf 84671522357256) (lf 106507)) (node (lf 121506572230797) (lf 17114816699) (lf 6936714450018637217824) (lf 121506572230797)) (node (lf 12752117926) (lf 3293509) (lf 12752117926) (lf 12752117926)) (node (lf 14832804037) (lf 917600) (lf 14832804037) (lf 14832804037))) (node (node (lf 10738565256) (lf 66528037642281) (lf 90169349013516) (lf 10738565256)) (node (lf 10625756950164884652056) (lf 140754603163894) (lf 107763145932836) (lf 10625756950164884652056)) (node (lf 1515671) (lf 3195229) (lf 1515671) (lf 1515671)) (node (lf 1549304248956272724) (lf 9127780360) (lf 1549304248956272724) (lf 1549304248956272724)))) (node (node (node (lf 1335429) (lf 12913288357932669026334) (lf 12013830180) (lf 1335429)) (node (lf 10268893321) (lf 2023669) (lf 770062) (lf 10268893321)) (node (lf 22542605918217) (lf 3195149) (lf 14764703814) (lf 22542605918217)) (node (lf 12819325087) (lf 3187075) (lf 12819325087) (lf 12819325087))) (node (node (lf 1613957) (lf 57731139018789) (lf 1466462) (lf 1613957)) (node (lf 51131384569883) (lf 2040055) (lf 7231844337501482516506) (lf 51131384569883)) (node (lf 59927477723149) (lf 3309861) (lf 1044942872669569092) (lf 59927477723149)) (node (lf 125358554259588) (lf 954855486422417448) (lf 125358554259588) (lf 125358554259588))) (node (node (lf 1206980094170578948) (lf 61029942616135) (lf 103363220307976) (lf 1206980094170578948)) (node (lf 121508719763613) (lf 68727329366077) (lf 738678306127511584) (lf 121508719763613)) (node (lf 417811) (lf 3227975) (lf 417811) (lf 417811)) (node (lf 5839151175) (lf 15435956326) (lf 5839151175) (lf 5839151175))) (node (node (lf 10403111059) (lf 13429788193594314408036) (lf 120955675049996) (lf 10403111059)) (node (lf 29139809902627) (lf 70926889590897) (lf 127554355527716) (lf 29139809902627)) (node (lf 3825541145) (lf 3162463) (lf 3825541145) (lf 3825541145)) (node (lf 6241869851) (lf 1112496869227397128) (lf 6241869851) (lf 6241869851)))) (node (node (node (lf 872488965) (lf 53332690051105) (lf 13153894451) (lf 872488965)) (node (lf 85232590831888008332066826) (lf 2007219) (lf 17180917774) (lf 85232590831888008332066826)) (node (lf 828755251310133384) (lf 3326221) (lf 901190) (lf 828755251310133384)) (node (lf 141300197728417) (lf 14362001419) (lf 141300197728417) (lf 141300197728417))) (node (node (lf 4764803079) (lf 130307497681061) (lf 15570722920) (lf 4764803079)) (node (lf 51131384569869) (lf 8658034793) (lf 10335338522) (lf 51131384569869)) (node (lf 12684992653) (lf 3522871) (lf 12684992653) (lf 12684992653)) (node (lf 876635) (lf 105560633245760) (lf 876635) (lf 876635))) (node (node (lf 94568470126724) (lf 135255501365414) (lf 9127575560) (lf 94568470126724)) (node (lf 1302559) (lf 141304224719069) (lf 10737991712) (lf 1302559)) (node (lf 1466515) (lf 3195211) (lf 1466515) (lf 1466515)) (node (lf 135254360342678) (lf 138546787516512) (lf 135254360342678) (lf 135254360342678))) (node (node (lf 954848893111255172) (lf 16913375460) (lf 9396142092) (lf 954848893111255172)) (node (lf 125905692598437) (lf 70926621089857) (lf 120958896275516) (lf 125905692598437)) (node (lf 11585104751532957909018) (lf 3342687) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 12839492374438441861204) (lf 2023438) (lf 12839492374438441861204) (lf 12839492374438441861204))))) (node (node (node (node (lf 90119) (lf 139103053717661) (lf 806234503990509600) (lf 90119)) (node (lf 2080563219) (lf 61030076833839) (lf 11006148622) (lf 2080563219)) (node (lf 8412526040113556504708) (lf 3326211) (lf 13153910852) (lf 8412526040113556504708)) (node (lf 9224227824150620029082) (lf 3260781) (lf 9224227824150620029082) (lf 9224227824150620029082))) (node (node (lf 4630814725) (lf 70925010313249) (lf 1466438) (lf 4630814725)) (node (lf 86871888846994) (lf 8389599349) (lf 127550328717326) (lf 86871888846994)) (node (lf 11678351522) (lf 3326223) (lf 14764851292) (lf 11678351522)) (node (lf 680003) (lf 1144000075715575836) (lf 680003) (lf 680003))) (node (node (lf 1122313) (lf 134705812644005) (lf 6308806707) (lf 1122313)) (node (lf 12684861595) (lf 8523833403) (lf 140747824168986) (lf 12684861595)) (node (lf 1433647) (lf 3195205) (lf 1433647) (lf 1433647)) (node (lf 6241820741) (lf 126458199326806) (lf 6241820741) (lf 6241820741))) (node (node (lf 1155209) (lf 66528037642341) (lf 9395355660) (lf 1155209)) (node (lf 88521357615255) (lf 9445872513900345131196) (lf 10738319392) (lf 88521357615255)) (node (lf 1515699) (lf 3277145) (lf 1515699) (lf 1515699)) (node (lf 6510272537) (lf 1466487) (lf 6510272537) (lf 6510272537)))) (node (node (node (lf 548883) (lf 138553297895580) (lf 846764694902824992) (lf 548883)) (node (lf 14429708439) (lf 70926084202601) (lf 13153894414) (lf 14429708439)) (node (lf 15503532199) (lf 3260681) (lf 129755526299716) (lf 15503532199)) (node (lf 8523341855) (lf 3506547) (lf 8523341855) (lf 8523341855))) (node (node (lf 11074117765) (lf 1876069) (lf 14764925020) (lf 11074117765)) (node (lf 51129505521691) (lf 16443416757) (lf 1153049056546455566) (lf 51129505521691)) (node (lf 33538124849165) (lf 3178785) (lf 901214) (lf 33538124849165)) (node (lf 11953940565910645915652) (lf 126455112319016) (lf 11953940565910645915652) (lf 11953940565910645915652))) (node (node (lf 122891) (lf 134705543946405) (lf 6051252706886319079432) (lf 122891)) (node (lf 121508719730843) (lf 2072701) (lf 7231862355198526914592) (lf 121508719730843)) (node (lf 1466419) (lf 3342661) (lf 1466419) (lf 1466419)) (node (lf 16443482325) (lf 16643981408) (lf 16443482325) (lf 16443482325))) (node (node (lf 1237139) (lf 7449976939) (lf 103363488743436) (lf 1237139)) (node (lf 10625756967207516225564) (lf 140754603131070) (lf 11006427172) (lf 10625756967207516225564)) (node (lf 1466535) (lf 3277149) (lf 1466535) (lf 1466535)) (node (lf 1549291054145634328) (lf 16577003528) (lf 1549291054145634328) (lf 1549291054145634328)))) (node (node (node (lf 1335443) (lf 12913288357932668993566) (lf 11006828580) (lf 1335443)) (node (lf 828750302635278472) (lf 2056437) (lf 15570108430) (lf 828750302635278472)) (node (lf 31338833158153) (lf 3244301) (lf 770118) (lf 31338833158153)) (node (lf 17114325179) (lf 3219847) (lf 17114325179) (lf 17114325179))) (node (node (lf 13221798021) (lf 59930162274341) (lf 974942) (lf 13221798021)) (node (lf 33537319477261) (lf 2089207) (lf 90170288537626) (lf 33537319477261)) (node (lf 12684992677) (lf 3375401) (lf 12684992677) (lf 12684992677)) (node (lf 1468229559387742274) (lf 1026913080728879144) (lf 1468229559387742274) (lf 1468229559387742274))) (node (node (lf 1206988890263601156) (lf 61029808365639) (lf 107761266884616) (lf 1206988890263601156)) (node (lf 12684861581) (lf 68727329235005) (lf 8707601881097975398432) (lf 12684861581)) (node (lf 1482931) (lf 3260743) (lf 1482931) (lf 1482931)) (node (lf 6376054855) (lf 136354877866086) (lf 6376054855) (lf 6376054855))) (node (node (lf 14161240211) (lf 13429734148749317144620) (lf 9396011020) (lf 14161240211)) (node (lf 55528357437477) (lf 70926889590849) (lf 129753378816036) (lf 55528357437477)) (node (lf 8120639513) (lf 3211615) (lf 8120639513) (lf 8120639513)) (node (lf 6376087579) (lf 12013633548) (lf 6376087579) (lf 6376087579)))) (node (node (node (lf 2483101701) (lf 8657838175) (lf 13154803780) (lf 2483101701)) (node (lf 85232590957989897477251082) (lf 1859795) (lf 103358791122958) (lf 85232590957989897477251082)) (node (lf 1044928033423917192) (lf 3162383) (lf 17180917830) (lf 1044928033423917192)) (node (lf 1153027620231151776) (lf 117657945423896) (lf 1153027620231151776) (lf 1153027620231151776))) (node (node (lf 4764852231) (lf 125909316706469) (lf 15570231400) (lf 4764852231)) (node (lf 10805813403) (lf 1153058410315284712) (lf 120956614574106) (lf 10805813403)) (node (lf 15906349229) (lf 3391803) (lf 15906349229) (lf 15906349229)) (node (lf 1486246157188874250) (lf 1116998268757999680) (lf 1486246157188874250) (lf 1486246157188874250))) (node (node (lf 1215988393071165446) (lf 1908841) (lf 127552476479496) (lf 1215988393071165446)) (node (lf 18144022454287) (lf 141304224653533) (lf 120957017227296) (lf 18144022454287)) (node (lf 1482805) (lf 3244363) (lf 1482805) (lf 1482805)) (node (lf 16510541974) (lf 139646433362016) (lf 16510541974) (lf 16510541974))) (node (node (lf 954862087250788484) (lf 15906668716) (lf 140746884644876) (lf 954862087250788484)) (node (lf 6641602578041397330052) (lf 141304291885248) (lf 12617236540) (lf 6641602578041397330052)) (node (lf 12685107355) (lf 3514795) (lf 12685107355) (lf 12685107355)) (node (lf 12839366271999406669852) (lf 738675004706947098) (lf 12839366271999406669852) (lf 12839366271999406669852))))) (node (node (node (node (lf 155655) (lf 16913244372) (lf 1112479278651703328) (lf 155655)) (node (lf 10671562903) (lf 69826438324271) (lf 90167335747598) (lf 10671562903)) (node (lf 8412526040113757855876) (lf 3178761) (lf 120959433146436) (lf 8412526040113757855876)) (node (lf 9298023808193998979228) (lf 3309933) (lf 9298023808193998979228) (lf 9298023808193998979228))) (node (node (lf 1122437) (lf 8657838113) (lf 2023494) (lf 1122437)) (node (lf 102265051635858) (lf 16980582645) (lf 140746078863374) (lf 102265051635858)) (node (lf 12483674284) (lf 3162395) (lf 140752253354076) (lf 12483674284)) (node (lf 1613893) (lf 117659019165736) (lf 1613893) (lf 1613893))) (node (node (lf 1188963496369373188) (lf 128108474179749) (lf 76974940848136) (lf 1188963496369373188)) (node (lf 14832345243) (lf 17114833147) (lf 7231970438291049119770) (lf 14832345243)) (node (lf 61026049777679) (lf 3227973) (lf 61026049777679) (lf 61026049777679)) (node (lf 14832804051) (lf 136353804124246) (lf 14832804051) (lf 14832804051))) (node (node (lf 1319053) (lf 62129454227497) (lf 84671790792716) (lf 1319053)) (node (lf 104464343359638) (lf 2089087) (lf 140748226822176) (lf 104464343359638)) (node (lf 1564857) (lf 3490139) (lf 1564857) (lf 1564857)) (node (lf 8120885273) (lf 9127223304) (lf 8120885273) (lf 8120885273)))) (node (node (node (lf 77978150488493595035746308) (lf 12913288357932669026390) (lf 87965628260384) (lf 77978150488493595035746308)) (node (lf 1253401) (lf 70926084186217) (lf 573454) (lf 1253401)) (node (lf 11745419399) (lf 3326217) (lf 13154238532) (lf 11745419399)) (node (lf 17114341567) (lf 3539315) (lf 17114341567) (lf 17114341567))) (node (node (lf 13221601413) (lf 59930430971973) (lf 16577691740) (lf 13221601413)) (node (lf 33537051025421) (lf 974951) (lf 140746079191054) (lf 33537051025421)) (node (lf 59927477723173) (lf 3211553) (lf 17180917854) (lf 59927477723173)) (node (lf 14228693124) (lf 11275206696) (lf 14228693124) (lf 14228693124))) (node (node (lf 221195) (lf 9003074085041039229124) (lf 87970057289736) (lf 221195)) (node (lf 12684894365) (lf 68727732019261) (lf 738678304516898848) (lf 12684894365)) (node (lf 483379) (lf 3162439) (lf 483379) (lf 483379)) (node (lf 16443416773) (lf 15301738596) (lf 16443416773) (lf 16443416773))) (node (node (lf 1269907) (lf 1941613) (lf 107761535320076) (lf 1269907)) (node (lf 1351843) (lf 140204511772862) (lf 120957285662756) (lf 1351843)) (node (lf 1466519) (lf 3293533) (lf 1466519) (lf 1466519)) (node (lf 6376104027) (lf 846751500763291656) (lf 6376104027) (lf 6376104027)))) (node (node (node (lf 89070240841860) (lf 6510338141) (lf 16577232932) (lf 89070240841860)) (node (lf 32437673615379) (lf 2007267) (lf 15838576654) (lf 32437673615379)) (node (lf 57727112224777) (lf 3260685) (lf 15570108486) (lf 57727112224777)) (node (lf 17114325167) (lf 3416479) (lf 17114325167) (lf 17114325167))) (node (node (lf 1105927) (lf 128108474425541) (lf 2023518) (lf 1105927)) (node (lf 51129505521677) (lf 2023655) (lf 103364428267546) (lf 51129505521677)) (node (lf 11611185293) (lf 3359031) (lf 11611185293) (lf 11611185293)) (node (lf 1468220762288046086) (lf 117659824472116) (lf 1468220762288046086) (lf 1468220762288046086))) (node (node (lf 1206988891270258698) (lf 135255501365474) (lf 9127378952) (lf 1206988891270258698)) (node (lf 14832345229) (lf 68726792364093) (lf 103364830920736) (lf 14832345229)) (node (lf 1532083) (lf 3342663) (lf 1532083) (lf 1532083)) (node (lf 5839052823) (lf 16643981424) (lf 5839052823) (lf 5839052823))) (node (node (lf 12147990681) (lf 13429788193594314407980) (lf 127552744914956) (lf 12147990681)) (node (lf 55528894308389) (lf 70926889525345) (lf 107764756545596) (lf 55528894308389)) (node (lf 12416524441) (lf 3277151) (lf 12416524441) (lf 12416524441)) (node (lf 104576584825608357357961242) (lf 417806) (lf 104576584825608357357961242) (lf 104576584825608357357961242)))) (node (node (node (lf 4630585349) (lf 6510338081) (lf 13154312260) (lf 4630585349)) (node (lf 85232590957988797898440714) (lf 1859763) (lf 1044938474622779406) (lf 85232590957988797898440714)) (node (lf 1044936279962468488) (lf 3211535) (lf 14764720220) (lf 1044936279962468488)) (node (lf 1153027620096901280) (lf 10201333784) (lf 1153027620096901280) (lf 1153027620096901280))) (node (node (lf 4764917767) (lf 130307766132933) (lf 15839158380) (lf 4764917767)) (node (lf 103914654638235) (lf 9445854497302812360888) (lf 10335535130) (lf 103914654638235)) (node (lf 15906218125) (lf 3350935) (lf 15906218125) (lf 15906218125)) (node (lf 102157552558725185994768402) (lf 1135012667535917120) (lf 102157552558725185994768402) (lf 102157552558725185994768402))) (node (node (lf 1215997189164187654) (lf 66528037642343) (lf 129751499767816) (lf 1215997189164187654)) (node (lf 52229017165851) (lf 141304224653501) (lf 10738188320) (lf 52229017165851)) (node (lf 12685058213) (lf 3260747) (lf 12685058213) (lf 12685058213)) (node (lf 6510272597) (lf 1135043453861691488) (lf 6510272597) (lf 6510272597))) (node (node (lf 954862087519223940) (lf 16913375404) (lf 10334978062) (lf 954862087519223940)) (node (lf 8412526040113757855906) (lf 3162371) (lf 127555966140476) (lf 8412526040113757855906)) (node (lf 16845873339) (lf 3178861) (lf 16845873339) (lf 16845873339)) (node (lf 12839492374438441861148) (lf 10335182874) (lf 12839492374438441861148) (lf 12839492374438441861148))))))
set_option maxRecDepth 524288 in
private def p11829 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x6c0ed433f8a6e0c7419f426b845e06aa0f4c133026213a20f3c501025a13d20f1c1e903ce0e7c0f183a283cf079c0f283cc83d30f0c1ce81e9078d0986135826107a909a601185530351099e01e803908ad01e6018807884cb099413383cf04d20f5a133c26704d60f42132c3af076209941d545e38a8a07f22f0c03d0371177e011856e8bbb150c10145db85d2084a1c3c38700b117661b682008baf07142adc1a906da07f2084c01b00720dcc02e855b008e062c04081090231175600a81288ba700ec0db45d18046014a2e7c06f02fa029a2dcc021046216e22e6c04d01c607d41b0805c8b9703d41b945c98042171e09880548b7b068c2de400f801e0d5a0c9c1930a8d171606082088b8700ac06b805a872b073c1ca45c18186151a2b7c0b700a50c1e2b783068b7f0bbc18a45a78aaa07bc2d345bd871e09b42d745bb803616e613a853500a916de0f98300872f007c1cb4361864a0d822dac01f038a15941b681a88b67009411a81ac8b6300f402e45af86a60c122d6c3250b310c8e04883228b570d641b445a981b60e220c9c193014d169e2a181bc8b4b160c2cc85a3864a0dc22d0c1df036d0c8e01c83228acb07142b241dd83aa0842046c08d03b9167e0f080ea8b07086c2c1459d818e01bc053438d861215b41c640df81be07d404d432783e6037404d832701d50cae0f980dd0656026a191c0e1043e166407585610645166e183831d0b33038402e4597807a0374055859580ba14e4029459384da0a0c13a437d81220df22c8c02b00b5163e09f805a8b1707542c5458d83aa0f1612983c48b17094c0da42bb863e0ab62b6805484870aec121416180f201ec15681608b13092c2b5458782560152181c01b022e03fc181855a81eb0c7c190856d068a0c2c07a855c8b0b038c02e42ed85ba09ea165c31f0ada015a0cac19505960bb204fc1f3013d160e0f781fc8aab07bc2aa4581869a15fe18d80528afb06dc2bdc1a90af30d3c1a140ff846606aa07ac02301fe03d40d54577832206122bac21106260d522b9c3510ae315b40294383869e0c1a045c275070604840d540898112022c00b456f863a0172195c32b064601722aac21703f9153605e85468a77008c1cbc1c503510e560e482a2872706ec0ff424d847a093415143918a6e07cc04d800d05fd0e3e12981b8871b006c029438b804606a21c4c03900b90df601c804686e700e41cc4367807a0d960ea81b6867f038c19f800700b90d8e01e81b68233006c08c432d80960cb21afc04b0a990b260d082c8867f013c2aa41a9834206a20d6c1a1035906ae0d081aa82f7053c0bd40a1809e028204cc04f0131027e027809e813b013c04e41b5834606d20dcc1a30371026e027809a80c301340304063809a018a02ec04d00b906de0d181b680a7012c02940578096015a02cc04b00b1003e19f800e864b0cfc1924301872a0c020fbc37d03ed0d761cb838a867b0e5c19e435b87120d92177c39105dd0d4e1c88352837f0e4c0df42ff87260bfa175c39305d50d661c9837285230e3c1484339871a0a420fbc36703ed06fe1b181be837b0d7c0de430586ba06f2180c35b03790bfe1ac81bc82c70ce40b1400f860a003a177c301001d0bae17f800e856f013429d42b3805206c2154c2b30551043615b810c856b0ad417542ed856a0bba160c2b305810afe15982be857b0acc15e42b9856a0bb212cc2b704b1095e15b825683b30ae40ec41dd857207721f1c139033d0dde0e1820886270e241bb4123802a048c0534303868a0c220edc05506260e540ed424385d20f8a11bc1d5037a06dc1ad839506a1020e11b82430545017e01e804d03460c2418f8351008e012402e805f036e020c0c5810902310b260118131046a0c0a0b9c2c9025104662ad804702e604621b7c1e1008d0c3e19f830e86830304052410785ae07fa07fc03b0ab5004e083801301fd0cee1b782788663058c1a0833a861b0c34198456d872a0c4a2b5c03503610db61b683890691076e1848046830b055c0c2415d8572076a03ec15d00f915a604880468acf03bc094438b87160a42186c3890619159611181fc844f089c076432d838a1532193c32707260cb22b1c0d705cb00b42b141cd839a0b92008c011014d157e01680ef0abd0c6e19f831a8ac704dc02d456187120cc21b5c39506d5157e09b80fc8abb006c02a455b80360122195c389065509de16b8133017609dc29a805686df0de41b743878a6a09da0e5c033039606ba1bcc379070d0b9616482e48ab311a405884dc86c30d840de430b87220c2a1c0c3950701155e05b84bc8aab07d4071809a8aa70cdc02a4345872a0d122a8c34f06fd153e29b83108a9b0684011805303520cde18d833f06990cd61a983910641046608c8163066e0cd2163c2b5058e0baa197c313072a0cba0b0c15502c1067e0778124833b067c0b3819c8a9703440e582088a8f01bc052417782ee047a1a3c5470a92096e1c1812187220d1a086c10d04b5047608e816902410aa615482bc8a930684117801f03550c0e02a831506060d1c0d54547845e09d22a2c3170a870e241b64541834208d401281aa8a7f007408b804886670de419940558096015229ec03b00910e66026805e869f0e4c1a7433787320cda29dc03d00bd14e6188831d87260c7229bc393064d14d61c383790631) (ReplayFast.packedGroup 6 0xe061b583810725096e012825a828703540a14327827e170a186c0ad064e037400180eb061a0df223ec0d50bc5118610580a906bd0c86190852e8757006c2b985e086430c8428e435381560cfc18883aa8643131423e806709ce019424d84610bf60c841a985f6898b13142738575093513162b281d50c1614440e58527042e0d54189821101b60d441b5860f0386155405880bb098a02fc281460f806606ba305c60b0a4e1594306c3cd06a1182e29d8343069e15961b3849a876f030c172417183aa0eda007c1a30076003c2fb409582d205c404a441983ce11b2081c0350205028e09e80a2832701bc0c943fd81ba088c0e281f30aca156c1fe8368865f0cbc2e8400b809a0c7417f800b0b310db60d18418800302c406e8329062215bc0008003065507fe0d5836d03fd1826017823e8acf04d42b3428f8a1a142c14785108c0f02ec0b04605804201520f4c4b90a12038c24641e783d2079a090c023024201622c0c0230b0206b2301c0c7041116961fb80b70b4a0dc400085e7863615ba2f1c13b0c01177616e820a836708b40d945918152163e015858e8287050c2c845db8046068402581f305fe0c440294569872e007c01c856906990326064802c8bb303742d845d580ae0c6418b83790a860e4e1c982788b9f13dc09684ea8b7f092c15940538162014a2a8c03901ba0cac001830683a30a6c150815502b6074403f410382da059408f815902aa092c0814181826e04a60ac81570251031603781810189097e05c825e87af0a240df412182420c521d7c1d50bee0ba41cfc3550626083a1c7c01d022e0392155c1a303de0a762d785f684c70e3c2a8827484bf0b5c101421585d208740ea821484a302bc0b0c021073d048609081ac810f021c0b0401582be0052113c25f07ae0f4c13183ae802b00c400a41a98556074414e825082e706641134015835606a411681c3002904960b981248b7302dc1964569861e15a22dac1f501c6176a15bc0e10b610ab601182ac85070adc14185e08b57174c2cfc34f0621022e136822f0512022a12dc23504b506f60de8543040115fe166820a84e709b41448272860f00e4183408180720c4418a831d061601741cc8081008d15de1a883668a9f08b40d6438786420d4c1b3418b8046071405d8336823302ec1c340818102062c0a38118879b15b41a2857e86df008c103820b038602a419b407982be01e217ec5d300760dba0efc1df0b3d066e0cd82fc84d7008c13540df81560f3405580de888b17642a042138b56084a221c2d7016607fa05fc0bf0b9d096e0d5825b04f1108e06d85fe883309b417f430184da0c02207c0ad03e616d2206c111030d063e0c782b887ff17741a441058256170a00ac07f002a04121fec0030a6e179a049c15502b2040a03dc15502b20a6c14f824f020501b6013809300da01ea062c0c5014d061e0778135030d0eb609a83ac83fb07cc05681fc82fb0de413c4011827605f4064801100b501e603780c500f10fbe02783ee848b091415140ed833203b219bc059066e06a21fbc0b70b050fbe0fa82fe813302641fb43e184a606e2092c1290aee04921d6c03102be0eb21c8c253051a0ba41f0438782660e1a195c0ad06550c9e05683268653013c1c842ef826216e213bc01f0ad106fe025827681ff009407f41a5834a06fa0a7c1350bc5027e01781ae8133026409e85ed013d026604c8422813f027c21440998832026401181a1009a054c0a8803d05d60bbc2df8311064202a402a82b700ba04b40a280db0a8e0f8c1fe40a1810e039a04cc023034201340a9814f02a202641ff80af0886038c0fa80a106520bbc01c806907dd0ffe2e88311067e01340d085bf007a111204cc153029e0ffc20680dd0ba2153c04c440d83420134301840e87ff02ac057840c81830304105420d859a0832140c2e30501027e29d83430a6e027c1ff853b069a0c6c2e880bb015201bc053817d083108460f78210814705f42ea80a2813f02c40a9814f013d180e01e85bf82a6054401185bf0ba1173e03785ce830f00c40c3457f871615fc2e8419f828a067a300c02f00b517fe06385468bfb07142aa410986860d3418e830f021117ee01c85988b3700e42cd8568848f091c2b545f9834617d22fbc03b06c908fe11f81b08b7b00ec188834f06c90766026803d0b7907060e081d88beb07bc17f45f384da0a2413a4197832e0ae22e3c0230b8e0cdc2d945f185c2082a1c6c01b00720e3402445ef85be09fa2f6c2e304fd0c16090830486f70c941bd41dd83de07722f5c0b700ad173e0be80a2828303142e7402d805a050229ec02b0276016a0a0c14100b50e0e01e838e860f0c1c023422b8456095a072c03b0a7a0e0c1c7409b800e026a039c07301ca02920c3c15f01f9033e067819b030d09262a280568477092411d82a2870f0b5c13683868bd305f409345ad8272159a2bac367007a16b41ab41b7807607542ba81b68bcf07cc056809a8bcb02e410d81ef020d0c0e01c83028bc703bc0be8128837300ec0dc457f81520dda1eac1a906da07ea1e8c1ff0afe0dc21e7c0b106590f362a78052878f178c02b43b1867e0c420d9c02f03650eb6077810481ef03dc0d543ab815617420edc03903b50e8e0718388873f04b402c4261849a00d40d9425f84c20ec412f83ac873b00e4183804883b7)) (q (ReplayFast.packedGroup 6 0x24427584b5003e0afa167c0dd097d0b2e225815d08ad0b16276857509e105760ae8382857f037418342bb84b21194139c4710aea11d20fbc12f046a09b40d0804d007a0e4c2a0825b06960d0c16982cf06f20c741a782ff06c617840e982550b260ce403180dd03ed09660ff84dd00ce11cc0ffc1ff08d2120406b84b109b60a0c26f4215842a108c25841ff80ce07fa125c26d0afe096a0ffc46500d2111c23a84710bee0a0c1ab81ff064a16a2124c22f0491090e1468242849315241a583790afe09ca105c0d7097d07b60e281ec8197032c105424585aa0d7208fc591023d06f602e826f016a138a038c07f075a01c4122410182ca0e2206cc25902a102ce05c80b3096100d601a83e3049604e407780d9020104ce09981bc837704cc124400b83de002a0bec2d7046a16cc222834b037605f20dec1bf037609220b3c1a1038a06f2027c2d7034607cc02782ff06a20da40b342b985ba0dba15bc5790705064e2ff84c280db031c03640e7803e166a067c289023103360558399098d022604485fe80f3033403c85fe81430b8406740798326028403c40898062031c0c9808880db151c0c9806d01cd098e0e2857b06cd029606180a4849302ec1248106840307bc10b82d703f5063e10f83ca82cf09642d0820082ab0ba410e82f107ba063c163816702a9065e0ce8199077503b607680b5065d004e009855c832b0b441314127832a065c09342b587460dec2da42b1827209fa157c17b0935059e15c82b502ce0a5415f411b8272046a0d6c0510359098e05d83d0842311c4131851282ab055410883df05f60efa108c2f905ee0bcc1de412180460cda076c0e1016a03b207cc02704bd01f6010812101f2070c03e41df83be08420bcc14502f10a8e14f8484854313bc14fc12d00b9058605d81610a8a1552076c22101d905960708164850700f4141407b84f601ec1034283870e1612137c13300b9098e05d805c84bf01bc00b425983e6110a127c13904f908ee09e85e8811302240734237838a1242113c141096905e60bc8126823703bc08d41ff8bfe119a0ccc32103320172062c12f05ae02e41c040838392031404140a5814a18020e8c2d7005e027c0d881c3045a0cec12f415383de0d8415b415188fa017209bc2af056206d2027c04f0b6d041e05d8106824705440a982ea81c7038c058859481af035c2e180a580de00ac052819301ce048c0444003807a0cac0018596810f04dc04380e6838f068c0f78236836702ac16585d8835b06b40558556835b156425841ab862217220c4c59f0ab90606097805c82ff1484144852482f706442d64171854601fc02e40d381a617c20b7c0230355017e00d805e8103006c040416d815a0ff20b5c1a30601059607184b082bf173c237415d866a17620adc311063a0d3c1414159807a0aea0abc33506e501d60ad8075047500a601481ae826b07141ea40cf82be04d4067415587b20f6c17a83ba80f7070c03d414d827a17b209bc16b02ce039a092c58704fd047e13f827d059a08b40ff40f784da03da08dc12504fd042e061858e81b3042c08d811e80ff05fc2b3407180e200c406c815f038e01fa094c0d505c9046e0b3814a82270b5c1cb81c507fd040e019823e81fb09b4144826281f704c42ae40f785120bba079c0390a7d029e01180b103e6156a04bc1c30365024e10e83ae810b09b4155407b845a06b2009c5390711003e00783e900f610242128013083a055c0ad806507ea0fe40118597007a100404b80a7063e02a42b8407b801e01a41f4400f801e104c0ab807b0b5a10fa02ac3b100a901ee00784130062004c20e8425001e104c022826f00f6097404283f5003e0f940a683f900be0f34215841d065a02a40e8407b82da059408f807a810b003c0c084128027003c2098247010a040c0b2816d023e004c095843f01260fa421d813707ea110413682890b7502160078413048e10ec14f829b02da0594159812901f603f2007c085063e109400783f9007a025c0348408810b15b4094812b0c0a02141fa40978b3210ca042c065001f109421980f7083a05bc150815d07d200740b680f102ca046c1f2814d02ae05542fb817103aa0d541cd83b9074e0c4c089811501e6003c0e5842b042e07bc108820f0312025c04282c502c60cf40bd40f782de0a840ae83e9003a05b407881650236055421985f702e207541a883a7068a03da07ec2590582089a009c29f053605640aa80fd002600d4127408b8046022a049c22d02da059421d8231045e104c20e82b3023e00d404941ad8046154c0d6405b80b601aa1e7c44708ee045c2354399816a02bc259437182660b5c2ea42a98bce0dc202ec4e700b9067e074806a80bb017427b848b00660aa411f84ff09f213f422980390a0611b400d85f706a20d5c2b6830f064a015429f83990256067c27442a988a6122c01c850308da006c27e84f90bee0d441ab856d064a01541cc812b033e106202ec50308da0aa427d851109ae122c1e784b7055213ec2298039072e0d0c18e805d01b61532288c50308da0aa42dc84fa8a0713e4245806709ae15d427e42a989ce122c27c82a909f9139e03484d7091613f42ba84f8898b038418342bb80460aec2cc42a988a617dc1ab83250b620e8c06d85ff096d0a9e15e82a9054e09ea24dc10b02950e4e1b385790a81) (ReplayFast.packedGroup 6 0x116c28f852901a20922021c06701d2012428680e9004a012403480730086115401c801b0a1207bc10b80e30376023402e4043808603a4012804900d2028405e85090a0e034c074802500920c840a7821d056a12e205ec3f108c60fcc03840a180e6010c12e80e9004a03c4024806904de11542ae841f08360202039c0e9009211ba021c0e9004a0124034804300e611bc22a803900361424071808d829e12e2039c46f00e607bc10b811480e709b429983d709f9010e07480490232141c0218073051e0554190407381d20284012404381d2012428381190222010c2ce80c1039a1712021c11901d2096402480690222141c074804900de02f4012803104de0d040608073011a0b6c077825f008605a416081e3011e076c22a411981d201242844111822207d425c41118a1607642824107809a09b416b8166819f090412740b181020424038c07104720eb204ec0e9032d02160d1829c810704bc0be40538536041a024c0130092091c0418247009a152c034809d00a6148428b8531010a14a2029c01b00a6146428980b1019e03960a7805c80a7006c1c180e506a204442b68187021214ac29181ef042e014a084c26f0ab9027622f845708b6116404e845c8163115c28c85130976006c144811901620174206838c820f0a4c14c8295039e0982079c2c7040d012600982470092020e2df803480930aec238847904da00f402681c708e9004e0098025008e03cc024810300260094024804709ba041c041844f09be138c026826d0556136a041c2b30052137c27181c302c20134136800f00ba102c26d80830bf206b41b48554820f1344083810309a9041e269826d042e07bc2028407009a133c0b5836d05560dd41b4844d03ba041c159802902ca020c265405f83420134136805e809300940098047009203ce07984dd0042136426f826309b503ce26884d3099a008c13184ce809303cc084804909b50426159822b09c200a40e081f681f70e0c1e2835103aa15b430384fc81e7134427984d303de085c079844d00a6133a079c4d309e60acc01484cf045604ea051c08300b90126227838f09c1011e2348025802603cc051825d004a03ec0348109008e0084133804904c60cb4071811d042101260e2802108b61454134804902460a7a023c4550a12141401c802101c6085c0ea85f702ae011a084c4eb08a210542088109072d04760a084ba81f7141c277851f00d2116428982c90a46064c2e58283053e051411d84bc804b0aec23a846b08de00941318470814701a408e80a301f613ba08ec11d057611d41e7847708d611bc0e2821704660ed40d483b2822f14a41c1851481f7141c290830308b103ce0798013025a003c0348117029203ec0818267042e07bc010804d02c6038c0238519097606ec05fc14100b9011e10b81ef009a0aac02381b704da017406d80bf0985058e22b845f06da06aa07dc4590a2617dc1a8856d006603ec11f85228293147c22d85150042011c02e80490247050425f411789de13c4228841703de085c01c801b01c612d401981b1035e08fc04184f5022b06ec02e40f3802604b408a80690147099c079812303de085c0a4802102c6115c28b811701c60e741c684bb01b602a4051821082c7085c0ea8157070617dc22e415783de0d441aa856d0626181c107805d05ce0ba419082df03350526279845109da014e07a805307060a1c0ab412388b61454278838f0a5103ce133812303de0524079851901ee145a079c04d06ce071c1ab826d061e14c4079845e829313cc27a81d909d9048e27881230a510456277806908b20454289412d825a040c0a3c2bb08ea01a4223804d08f209b41558470825b0aec034811d079e11d410b83a8824703dc2954115871e148204ec1ef03b1014e1c181d5073d01260d1804d03e602c402983ab06220c7417f828506e5011e010804d0c0e0c4401e81a302460c5c2a1831506160d3c18e812d01760dcc2e981b900920bf40238147029204dc0e981d703ca095408a83c70406058c0f8824480c70c7429b806302f2027207ac04d034616bc1c1405f860a16ca009c2bf002607fc02f84c901ea137c26d836706a20d542b68345062605bc116814d05da01741908251042903d616484e280bf072c26c4013839609740ff80d1055a03d402f81890bba0c840f0814d0a2a0a7c10e82b50026108c25d41e1832604ac2f6829e832709a42ae81db03c216aa0c4c0390a0a0534284829f03120d9202fc4eb0132105427683cd00bd03d60ff82ad01a2072c12e81e703d2092c28c80f5071214ac06d8283032507a60ff850d01f60c4418e81e90711079e27581a1007213d420a841104da02042ae81e7028212d42e684f0855b01a416a8451039601a422a845708b605341b3829f055a0d4216ac06901a2072c228845508be092e098824a857f0afc27081cb0992136407f8343069e0e0c26d42d3871e136a15fc1ff03960afc16982d50a1614a428b860d06cd0b5600d811706060e740f4c0db0bfe07a2169c4f309d613b43068382857f072c15f806908ba1154119816f06860b461a7838308ad0afe034845083ef136c2c684de827707042c640d784b20aec07481cb01ae0194168813b003a07dc105c0e90972039c10541f781220afa09dc06505a2170c22a83eb07ce04ec09f805d08be07dc22b42d188a2))) (q (q (ReplayFast.packedGroup 6 0x684008806508b6169c22c4009801214ac2ba8518801300240fc82bb000209b40358027004a00ac05480ab016a017401c8015046a04c42e485c70632070c1bc820d04f100e60128079097e15d425d402b801207e415d800100d600942e88311069e00e40e1806d00560d4c1b384ba8057008c25f8597005500e6000800903f20d7c15d402b8a2a0d4c25d401589e20d4c01784b48013002423c826d08ea002e00582ba801301ac01380030a46147c000821f06a612f400480b5017d00261a984bd00de038401185d10b2a0c6418b8009006e0ccc2b0825f01d603bc0a0808f09de09bc11a807c800716e4000c0110002000c00a8065005608fc008845d0022042c16540038002000c0088039007b019422c403980a201ca001c0010022000c00ac06508a9000e0328003048e004422e83b70595000e03282230022117c228826d0006112c05680dd06520da406c400384da00441f6822300560094061805b0256000c22e8289046209d4168837e800700ac00781b1013e0744051400180020124008800100060aec00a84550a0e00942758021004e1424017814d0972057c0668054802b072c28f85750a25000e13980010092000c27580210ade142418b856106220d6405b822301c2077c2d24003806608fc00a82b30052070c2d280390052070c2d284bf0006145201cc033047e08ac27885290a2a07040a080fa802b0044228845d004215bc16883108003004401280010576005401c850d0a0e007c25c803d0a160574282403d8842003c038826f0366141201cc0390396148a01cc247001e009401c803d03960acc014842f0a4206b4116823d01160e5403f826e807b091c00882cb08b900e6123803101de053c12f826f00ba00dc05a805706220c741a78599022d005600a84550a1a13ac28380270b920c4401784b901560cfc284402f828217fc2ce806f018e060c04340158396148c27785c906220c7428f8599007a144a000c00108f209b423a800b808611c2000c011001600bc00a80010986000c28c400180a6091c007826d0002112c20184c1056600a4144823d039206fc0b8402f8446002c017850d029e09bc02e85050bd6056c099402f816e088c008802f08be00a40e185a50a5500be123826d005e0acc22e8289029e06fc02e402f845a0dc4072400b801600bc00ac50d002a12e2017c033035e070c2d2852b097e005613680008017088c00a850d09d609b42e483110016142200ac0b7006606c40d781c30b4a005200cc37100b90056116800f09e214ac21b80f706e2028c29440118032005400880250136014412c839706860c74085810109bd0066008803904ee0c241a2856d0122039c2b48015005e0aec0858018805f076c2e8816f025602d4116805d0502147a00ac01500220684012804d09c609b404d80510102096200fc0ef01110056008803904ee0c241a2856d003e024418380dd01b6039c2b48025002a00642ff851e803300442b4801f01220c1c06e81a7041612f200ac01f057617442ae80a9025606f429580150a82089a008c0250022136404d8011004a00640178589099100be017823f05a6138200cc0250022138c00c84c904da026c0468259007201341db812900ba12c4059804f09b500660128011013600bc00c808d04b209b423e805d03020b5c13c83850a8606bc0e1820109bd006611681b08023011400c808d0022141c039c56301ad00460088045803202342374011803200440488223061a12e4064804480230064048808d012e141c111830d09720044022c05d01720c8c284401980e600643048045006a01cc00c8609011a025c05080910aa2050c02e80b90646042c25f401980e6023402280770032007411f803508d501de048808d098a11d2039c09b00e601dc0e582e501520c8c28f40778122154402280250252017405c83230a56091c17280c309820a241d0809502ee01dc2af40738136023404b807281431484277838f0a2501ce048807309de0074262851e80e70244012855100e60294261407380e60b1204dc04500d70094035409783f2035a039c07302a10236022802500a201aa045c0570a6a17ca040c39706860c7417f81f3096216a42e0407385ae02e4111801d06fa0c241b580c5012e080a031c24d0ad5011e29b809b00c5010e0d1804d02a5009602380e900a200940248042808f010c0238049806216b41f180ef03220abc0a58187021e097c08d404781d2019c023404380ce01cc02180e9004a01240a3852b042e07141af80a70176130c0a7850080e70124074804304b214ac29183cd0aee1462024c0e9004a010c0d0804d04da01a40248073004602042fa826306860e5c22b4081838a09b413485db04de053c25f4073808603a40128069009209b40d0804d08ea17d41a18397088d0126021804900e60974074825904da03c40d080a100721734046842d085212f4040808a811b010c00780d1011a02c42138070816309bc1bb82688143010c024807301d2096422c80d108ae02361b38351068a0ddc1c5407381d2096412e80f1001e116c28f8435086210dc05840498092010c074825904da068403980390b9a02340bf8521097a0d1c0a7826e811b03c40688249087a10e404084c10117053c08440738092010c074825904da068422e822f011605bc137834307de053c22540498086) (ReplayFast.packedGroup 6 0x5a003c009000e000c0058055006e005a004c0070066000c0058055002a017c027801104a60a341e9810d04ae08ac14b82bd04c9001e00481cb0056001c021400980be000c0058055007a003400480290b7e005c0e1801d00d2003c013805300360122007c03304a60f22006c22b056600260008016800f000c00580550072001c00a803c800f0c84146825d02a9000e00680170396000c003805480070034001803d001e01b4019803900d6008c025803b0bee07542be8351038615b41a2860302de018400482710ab9003e00b800d801a01540328000801b0004009800d0b7202dc074806d007a016c2e483170a8600fc01481c300e5003611185b9016e01b401e800100c6003c01482b3039208b400680188037008403840038006013a009c06900ad00460058055004a0132000c039009e07bc000826d00a20154035804b010a00ca000c04f00da00e4033800100be004c09e82a7024e09f4115801107220c82008c243005d0006033803900d6014402a8001002200ac00d8045017600b2008c05100aa019c000804500da00e40358031006a13cc2de860680030174028806b009e015400880bb0036000402c804106210046023806d00c60042023c32100d6014402a8039009e01bc0f78093008d01be10c81ef00360652033c06d020601ac028805500da00e40f7801b042e00f41cb8135069a0b3418d812480a3002c003c04f000e01b201fc051033d00b60f7802c806f16e402b402d842e175a012c02d006e05bc07f822d049e009201bc02f005a0d0c1a7858b006d0016002853a803b085c01c400b809e0c9c00b801d00be002c02d806700ae018c0a1801106420a34112809c803b002c067805a801704fc033800b007a015c032806b003a00e401f85c3002d00fe10d81ef023d002e304805f006601941c7806a800f01d401f800704da01bc01e8223001601740c081d080df01d401f8007001607e402e80b900de020a03ac07700ca01ac03a803f000e00f4207806080ef01940358075007e001c02d80c9007a017405c8223022501d6005806500d6016c01f8007048e017402f80390bca0da4020c34f07c200ca01fc06700ad001e00b80070ac6016a003c007002e072c01e4007802e068413685410686041412d82cd019601841f78038800b07540e2821703de0d0c1a4834f06b20d6c2a18365036a077410781eb03da07ec0028007007e01040c682c3054a05d42fc81a5066208a4148407380ae160c01c407185520fda000c001054501be000823680db000424b406b80021122031c00107f50186000847e80bf000424a405b8002121202bc00109010156000846480a70004254404f80021262026c001095d01260008482808f000424e40458002127a021c001094500f6000848c807300042494037800212aa019c001091d00c600084a4805f0004253402d800212b2015c0010941009e0008486804b0004244401f83f2000a00ac2dd0049000e0008017003e000c0e5848c8007000403484810002009c07484930412081c03284650006125c16e82e3064203cc0ce81990029000e00080a90ba20c44011849304da000c063847e804f00040e1806508ca009c230800105ba0b8424b805d04de02d409040278002124c190828b05d2088424b802505c60814163805d016a0e92012c27f025601ea00fc001092601a40c78480802f0004248401585d208841e04013827a17ba008c3e30b5a04e4158817b04fa0b7c16c8185006201d41f180ef02f6005c087814a801b01fc031400983ea0212001c0df001a0fba000c003039600cc0d781c1000214b4292851b03aa085c1e140038012019c00140098012000400880130a1d004600480110c1a000428d83670a59004e01180010a361494131852c8007000c00084e480230004287400b81aa14f2004c00108f5000e000851b0aea14b2000c00100060964028801300920094000800304b20144009800909c6136426e81a10046136c00584e1056e09aa005c4e304da102c007801f00e212c4137805d015e016418883ef09bd00260e584dc800700040088025089e0194012800108d2004c008844f03f2013402484e304da000c25881ad03e6002426c81a1038a008c08382ff00ba0d0c2a783ac80130094000804909c609b412384e101ea136a001c0ef029e03e4137805d006e136c0c584d90566091c11680fd09c1000600080090006004409f85c30079000600081c5044600540048003002204fc2c780a90016019422540158012042c001c003057600540a0800900020534016401580060aec035800900560124000800900ba009c012802d002a0a7c01782b9064100be05a85d1062e158407682cf02e500b625e83530a3d00ae004804900060aec0358001004e009401782a10a3e0564289400b81ba07cc0fe804706d1000e00081c504460024005802b0006119c05680dd03e607f41b4813d008d00ae00081c504460024015816d08cd002e0a0800900020714111805d017200ac005847501c217f42d180608017088c000847501c207bc00585fd050e084a015c05d0172177c2c08317045a150c10182cd04f5002600880090056019422f402b80120144015803901520004008806508b611640f781c50172017c02e802d08a100ae028802b007307e4039402b8002004401581c5007900ae026800104da)) (q (ReplayFast.packedGroup 1 0x4da000c01f0001001e0018007020600f2000c06b0006001c0818001007a005c01980030016015401d80390c1a0d92003c009000201a400340098012) (ReplayFast.packedGroup 0 0x4f0002005c01980390006002c02a8007013214ec0028343069e))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11829 : (runProg 5 (evenMask 217) (s11829,get4 s11829 0) p11829).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4557 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [24, 58] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [58] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6475 := (m.poolC false [23, 46] [58] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6479 := (m.poolC false [23, 51] [58] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6581 := (m.poolC false [34, 46] [24] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  intro h8 h24 h36 h38 h44 h72 h74 h85 h88 h102 h103 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u97 := (R u103 (R u101 Z1894 101) 103)
  have u109 := (R u103 (R u101 Z1895 101) 103)
  have u117 := (R u103 (R u101 Z1896 101) 103)
  have u69 := (R u103 (R u101 Z1897 101) 103)
  have u39 := (R u103 Z1958 103)
  have u99 := (R u104 (R u103 (R u101 Z1985 101) 103) 104)
  have u111 := (R u104 (R u103 (R u101 Z1986 101) 103) 104)
  have u119 := (R u104 (R u103 (R u101 Z1987 101) 103) 104)
  have u71 := (R u104 (R u103 (R u101 Z1988 101) 103) 104)
  have u100 := (R u104 (R u103 (R u72 Z2044 72) 103) 104)
  have u112 := (R u104 (R u103 (R u72 Z2046 72) 103) 104)
  have u120 := (R u104 (R u103 (R u72 Z2047 72) 103) 104)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s11829 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z2354 u38 38),(R (R Z6246 u24 24) u88 88),(R u1 Z3 1)⟩,⟨(R u27 Z518 27),(R (R Z2804 u102 102) u117 117),(R (R (R Z7070 u24 24) u71 71) u88 88),(R u27 Z518 27)⟩,⟨Z932,Z3321,(R (R Z7640 u24 24) u88 88),Z932⟩,⟨Z1483,Z3811,Z1483,Z1483⟩⟩,⟨⟨(R u1 Z41 1),Z2445,(R (R Z6456 u24 24) u88 88),(R u1 Z41 1)⟩,⟨Z644,(R u121 Z2944 121),(R Z7133 u71 71),Z644⟩,⟨(R Z1041 u88 88),Z3385,(R (R Z7674 u24 24) u88 88),(R Z1041 u88 88)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R (R Z5017 u36 36) u100 100) u120 120),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩⟩,⟨⟨(R u1 Z104 1),Z2580,(R (R (R Z6486 u24 24) u88 88) u119 119),(R u1 Z104 1)⟩,⟨Z701,(R Z3102 u108 108),(R (R Z7339 u24 24) u88 88),Z701⟩,⟨Z1138,Z3620,Z1138,Z1138⟩,⟨(R u121 Z2093 121),(R Z5737 u112 112),(R u121 Z2093 121),(R u121 Z2093 121)⟩⟩,⟨⟨(R (R Z324 u8 8) u39 39),Z2654,(R (R Z6828 u24 24) u88 88),(R (R Z324 u8 8) u39 39)⟩,⟨Z733,Z3200,(R (R Z7430 u24 24) u88 88),Z733⟩,⟨Z1355,Z3670,Z1355,Z1355⟩,⟨(R u44 Z2227 44),(R Z5865 u120 120),(R u44 Z2227 44),(R u44 Z2227 44)⟩⟩⟩,⟨⟨⟨(R u1 Z10 1),(R (R (R Z2377 u102 102) u109 109) u112 112),(R (R Z6302 u24 24) u88 88),(R u1 Z10 1)⟩,⟨(R u91 Z550 91),Z2860,(R Z7094 u71 71),(R u91 Z550 91)⟩,⟨(R u27 Z941 27),Z3352,(R (R (R Z7647 u24 24) u88 88) u111 111),(R u27 Z941 27)⟩,⟨(R u27 Z1565 27),Z3823,(R u27 Z1565 27),(R u27 Z1565 27)⟩⟩,⟨⟨(R u65 Z65 65),(R u57 Z2499 57),(R (R Z6469 u24 24) u88 88),(R u65 Z65 65)⟩,⟨Z671,(R u121 Z2974 121),(R (R (R Z7165 u71 71) u111 111) u119 119),Z671⟩,⟨(R (R u85 (R Z1093 u69 69) 85) u117 117),Z3445,(R (R (R Z7678 u24 24) u88 88) u111 111),(R (R u85 (R Z1093 u69 69) 85) u117 117)⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R (R Z5375 u36 36) u100 100) u112 112),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩⟩,⟨⟨(R (R Z164 u8 8) u36 36),Z2585,(R (R (R Z6736 u24 24) u71 71) u88 88),(R (R Z164 u8 8) u36 36)⟩,⟨Z705,(R u121 Z3138 121),(R (R Z7399 u24 24) u88 88),Z705⟩,⟨Z1168,Z3637,Z1168,Z1168⟩,⟨(R u74 Z2152 74),(R (R (R Z5769 u36 36) u100 100) u112 112),(R u74 Z2152 74),(R u74 Z2152 74)⟩⟩,⟨⟨(R u104 (R u72 Z397 72) 104),Z2662,(R (R Z6934 u24 24) u88 88),(R u104 (R u72 Z397 72) 104)⟩,⟨Z777,Z3219,(R (R Z7501 u24 24) u88 88),Z777⟩,⟨(R u91 Z1380 91),Z3742,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u44 Z2242 44),(R (R Z5982 u24 24) u88 88),(R u44 Z2242 44),(R u44 Z2242 44)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R Z2404 u39 39),(R (R Z6353 u24 24) u88 88),(R u65 Z21 65)⟩,⟨(R u44 Z583 44),(R u57 Z2929 57),(R (R (R Z7112 u24 24) u71 71) u88 88),(R u44 Z583 44)⟩,⟨Z989,Z3372,(R (R Z7651 u24 24) u88 88),Z989⟩,⟨(R u91 Z1590 91),Z3854,(R u91 Z1590 91),(R u91 Z1590 91)⟩⟩,⟨⟨(R u74 (R u65 Z69 65) 74),Z2554,(R (R (R Z6473 u24 24) u88 88) u111 111),(R u74 (R u65 Z69 65) 74)⟩,⟨Z680,(R u57 (R u27 Z3015 27) 57),(R (R Z7295 u24 24) u88 88),Z680⟩,⟨Z1114,Z3472,(R (R Z7682 u24 24) u88 88),Z1114⟩,⟨(R (R (R Z1761 u97 97) u100 100) u102 102),(R (R Z5379 u36 36) u100 100),(R (R (R Z1761 u97 97) u100 100) u102 102),(R (R (R Z1761 u97 97) u100 100) u102 102)⟩⟩,⟨⟨Z247,Z2591,(R (R Z6794 u24 24) u88 88),Z247⟩,⟨(R u74 Z710 74),Z3174,Z7405,(R u74 Z710 74)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z3644,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R Z2164 u108 108),(R (R Z5776 u36 36) u100 100),(R Z2164 u108 108),(R Z2164 u108 108)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z2760,(R (R (R Z6973 u24 24) u88 88) u99 99),(R u74 (R u65 Z441 65) 74)⟩,⟨Z883,Z3264,(R (R (R Z7507 u24 24) u88 88) u111 111),Z883⟩,⟨(R u91 Z1390 91),Z3749,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u37 Z2284 37),Z5990,(R u37 Z2284 37),(R u37 Z2284 37)⟩⟩⟩,⟨⟨⟨Z35,Z2438,(R (R Z6449 u24 24) u88 88),Z35⟩,⟨Z639,(R u121 Z2933 121),(R (R (R (R Z7116 u24 24) u71 71) u88 88) u119 119),Z639⟩,⟨(R Z1011 u24 24),Z3378,(R (R (R Z7657 u24 24) u88 88) u99 99),(R Z1011 u24 24)⟩,⟨Z1622,Z3881,Z1622,Z1622⟩⟩,⟨⟨(R u1 Z89 1),Z2571,(R (R Z6477 u24 24) u88 88),(R u1 Z89 1)⟩,⟨Z687,(R u121 (R u91 Z3041 91) 121),(R (R Z7333 u24 24) u88 88),Z687⟩,⟨(R u85 Z1128 85),Z3574,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R (R Z1788 u36 36) u39 39),(R (R Z5664 u36 36) u100 100),(R (R Z1788 u36 36) u39 39),(R (R Z1788 u36 36) u39 39)⟩⟩,⟨⟨(R Z272 u38 38),(R Z2644 u99 99),(R (R Z6823 u24 24) u88 88),(R Z272 u38 38)⟩,⟨(R u74 Z716 74),Z3186,(R (R Z7424 u24 24) u88 88),(R u74 Z716 74)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z3661,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R (R (R Z2217 u99 99) u108 108) u111 111),(R (R Z5847 u112 112) u120 120),(R (R (R Z2217 u99 99) u108 108) u111 111),(R (R (R Z2217 u99 99) u108 108) u111 111)⟩⟩,⟨⟨(R u74 Z506 74),(R Z2778 u38 38),(R (R Z6979 u24 24) u88 88),(R u74 Z506 74)⟩,⟨Z908,Z3279,(R (R (R Z7634 u24 24) u88 88) u99 99),Z908⟩,⟨Z1447,Z3756,Z1447,Z1447⟩,⟨Z2329,(R (R (R Z6122 u24 24) u71 71) u88 88),Z2329,Z2329⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R Z2355 u38 38),(R (R Z6248 u24 24) u88 88),(R u1 Z5 1)⟩,⟨(R u27 Z522 27),Z2813,(R (R Z7080 u71 71) u119 119),(R u27 Z522 27)⟩,⟨Z933,Z3322,(R (R Z7642 u24 24) u88 88),Z933⟩,⟨(R u85 Z1487 85),Z3813,(R u85 Z1487 85),(R u85 Z1487 85)⟩⟩,⟨⟨(R u1 Z42 1),(R u44 Z2448 44),(R (R (R Z6457 u24 24) u88 88) u99 99),(R u1 Z42 1)⟩,⟨(R Z665 u69 69),(R u121 Z2945 121),(R (R Z7135 u71 71) u119 119),(R Z665 u69 69)⟩,⟨(R u85 Z1073 85),Z3386,(R (R Z7675 u24 24) u88 88),(R u85 Z1073 85)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z5018 u36 36) u100 100),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩⟩,⟨⟨(R (R Z139 u71 71) u99 99),Z2581,(R Z6513 u111 111),(R (R Z139 u71 71) u99 99)⟩,⟨(R u74 Z702 74),(R u57 Z3106 57),(R (R Z7340 u24 24) u88 88),(R u74 Z702 74)⟩,⟨Z1141,Z3632,Z1141,Z1141⟩,⟨Z2117,(R (R (R Z5761 u36 36) u100 100) u112 112),Z2117,Z2117⟩⟩,⟨⟨(R Z326 u39 39),Z2656,Z6842,(R Z326 u39 39)⟩,⟨Z739,Z3204,(R (R Z7431 u24 24) u88 88),Z739⟩,⟨(R u27 Z1377 27),Z3697,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u44 Z2229 44),(R Z5870 u120 120),(R u44 Z2229 44),(R u44 Z2229 44)⟩⟩⟩,⟨⟨⟨(R u1 Z11 1),(R (R (R Z2379 u102 102) u109 109) u112 112),(R (R Z6304 u24 24) u88 88),(R u1 Z11 1)⟩,⟨(R u91 Z555 91),Z2861,(R (R (R Z7107 u24 24) u71 71) u88 88),(R u91 Z555 91)⟩,⟨(R u91 Z967 91),Z3353,(R (R Z7648 u24 24) u88 88),(R u91 Z967 91)⟩,⟨(R u27 Z1570 27),Z3835,(R u27 Z1570 27),(R u27 Z1570 27)⟩⟩,⟨⟨(R u74 (R u65 Z66 65) 74),(R u121 Z2516 121),(R (R Z6470 u24 24) u88 88),(R u74 (R u65 Z66 65) 74)⟩,⟨Z673,(R u121 Z2980 121),(R (R Z7166 u71 71) u111 111),Z673⟩,⟨Z1095,Z3446,(R (R (R Z7679 u24 24) u88 88) u111 111),Z1095⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5376 u36 36) u100 100),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z2586,(R (R Z6767 u24 24) u88 88),(R u37 (R u1 Z201 1) 37)⟩,⟨Z706,(R u121 Z3144 121),Z7400,Z706⟩,⟨(R (R (R Z1199 u71 71) u88 88) u119 119),Z3639,(R (R (R Z1199 u71 71) u88 88) u119 119),(R (R (R Z1199 u71 71) u88 88) u119 119)⟩,⟨(R u74 Z2161 74),(R (R (R (R Z5770 u36 36) u100 100) u112 112) u120 120),(R u74 Z2161 74),(R u74 Z2161 74)⟩⟩,⟨⟨(R (R u72 (R Z400 u71 71) 72) u88 88),Z2665,(R (R Z6947 u24 24) u88 88),(R (R u72 (R Z400 u71 71) 72) u88 88)⟩,⟨(R Z799 u8 8),(R (R Z3258 u111 111) u119 119),(R (R Z7502 u24 24) u88 88),(R Z799 u8 8)⟩,⟨(R u91 Z1381 91),Z3743,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u44 (R Z2244 u36 36) 44),(R (R Z5983 u24 24) u88 88),(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z2406 u39 39),(R (R Z6354 u24 24) u88 88),(R u65 Z22 65)⟩,⟨(R u74 Z593 74),(R u121 Z2930 121),(R (R (R (R Z7113 u24 24) u71 71) u88 88) u111 111),(R u74 Z593 74)⟩,⟨Z992,Z3373,(R (R (R Z7654 u24 24) u88 88) u99 99),Z992⟩,⟨(R u91 Z1591 91),Z3866,(R u91 Z1591 91),(R u91 Z1591 91)⟩⟩,⟨⟨(R u74 (R u65 Z70 65) 74),Z2557,(R (R (R Z6474 u24 24) u88 88) u111 111),(R u74 (R u65 Z70 65) 74)⟩,⟨Z681,(R u121 (R u91 Z3029 91) 121),Z7297,Z681⟩,⟨Z1115,Z3495,(R Z7759 u111 111),Z1115⟩,⟨(R (R Z1763 u97 97) u102 102),(R Z5383 u112 112),(R (R Z1763 u97 97) u102 102),(R (R Z1763 u97 97) u102 102)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z2600,(R (R Z6818 u24 24) u88 88),(R (R Z269 u8 8) u38 38)⟩,⟨Z713,Z3176,(R Z7406 u111 111),Z713⟩,⟨(R u57 (R u27 Z1270 27) 57),Z3645,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u44 Z2172 44),(R (R (R Z5779 u36 36) u100 100) u120 120),(R u44 Z2172 44),(R u44 Z2172 44)⟩⟩,⟨⟨(R u65 Z443 65),(R Z2774 u38 38),(R (R Z6976 u24 24) u88 88),(R u65 Z443 65)⟩,⟨Z885,Z3275,(R (R Z7508 u24 24) u88 88),Z885⟩,⟨(R u27 Z1402 27),Z3750,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u37 Z2285 37),Z5992,(R u37 Z2285 37),(R u37 Z2285 37)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z2439,(R (R Z6453 u24 24) u88 88),(R u1 Z36 1)⟩,⟨Z640,(R u121 Z2934 121),(R (R (R Z7117 u24 24) u71 71) u88 88),Z640⟩,⟨(R Z1036 u88 88),Z3380,(R (R (R (R Z7658 u24 24) u88 88) u99 99) u119 119),(R Z1036 u88 88)⟩,⟨Z1648,(R (R Z4557 u36 36) u100 100),Z1648,Z1648⟩⟩,⟨⟨(R u1 Z92 1),Z2574,(R (R Z6478 u24 24) u88 88),(R u1 Z92 1)⟩,⟨Z691,(R u44 Z3069 44),(R (R (R Z7334 u24 24) u88 88) u99 99),Z691⟩,⟨(R u85 Z1129 85),Z3579,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u37 Z1885 37),(R (R Z5734 u112 112) u120 120),(R u37 Z1885 37),(R u37 Z1885 37)⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),(R (R Z2645 u99 99) u119 119),(R (R (R Z6824 u24 24) u88 88) u111 111),(R (R Z298 u69 69) u102 102)⟩,⟨Z724,Z3196,(R (R (R Z7425 u24 24) u88 88) u99 99),Z724⟩,⟨(R u121 (R u91 Z1296 91) 121),Z3663,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R (R Z2220 u99 99) u108 108),(R (R Z5848 u112 112) u120 120),(R (R Z2220 u99 99) u108 108),(R (R Z2220 u99 99) u108 108)⟩⟩,⟨⟨(R u74 Z507 74),(R (R (R Z2800 u102 102) u117 117) u120 120),(R (R (R Z6980 u24 24) u88 88) u119 119),(R u74 Z507 74)⟩,⟨Z922,Z3282,(R (R Z7637 u24 24) u88 88),Z922⟩,⟨(R Z1473 u21 21),Z3757,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨(R Z2350 u38 38),(R (R (R Z6124 u24 24) u71 71) u88 88),(R Z2350 u38 38),(R Z2350 u38 38)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z2374,Z6294,(R u1 Z8 1)⟩,⟨(R u27 Z524 27),Z2819,(R (R (R Z7083 u24 24) u71 71) u88 88),(R u27 Z524 27)⟩,⟨Z934,Z3327,(R (R (R Z7643 u24 24) u88 88) u99 99),Z934⟩,⟨Z1496,Z3814,Z1496,Z1496⟩⟩,⟨⟨(R u1 Z45 1),Z2451,(R (R (R Z6458 u24 24) u88 88) u99 99),(R u1 Z45 1)⟩,⟨(R (R Z666 u69 69) u109 109),(R u57 Z2947 57),(R (R Z7141 u71 71) u99 99),(R (R Z666 u69 69) u109 109)⟩,⟨(R (R u85 (R Z1091 u69 69) 85) u117 117),Z3390,(R (R (R Z7676 u24 24) u88 88) u119 119),(R (R u85 (R Z1091 u69 69) 85) u117 117)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z5177 u112 112),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩⟩,⟨⟨Z141,Z2582,(R (R Z6581 u99 99) u111 111),Z141⟩,⟨(R u74 Z703 74),(R u57 Z3118 57),(R (R Z7342 u24 24) u88 88),(R u74 Z703 74)⟩,⟨Z1148,Z3633,Z1148,Z1148⟩,⟨(R u44 Z2128 44),(R (R Z5763 u36 36) u100 100),(R u44 Z2128 44),(R u44 Z2128 44)⟩⟩,⟨⟨(R u104 (R u72 Z392 72) 104),Z2658,(R (R (R Z6889 u24 24) u71 71) u88 88),(R u104 (R u72 Z392 72) 104)⟩,⟨Z751,Z3206,(R (R (R Z7432 u24 24) u88 88) u119 119),Z751⟩,⟨(R u91 Z1378 91),Z3729,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u44 Z2230 44),(R (R Z5907 u24 24) u88 88),(R u44 Z2230 44),(R u44 Z2230 44)⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),(R (R Z2380 u102 102) u109 109),Z6305,(R u1 Z16 1)⟩,⟨(R u91 Z557 91),Z2864,(R (R (R Z7108 u24 24) u71 71) u88 88),(R u91 Z557 91)⟩,⟨(R u91 Z971 91),Z3355,(R (R Z7649 u24 24) u88 88),(R u91 Z971 91)⟩,⟨(R u27 Z1572 27),Z3840,(R u27 Z1572 27),(R u27 Z1572 27)⟩⟩,⟨⟨(R u65 Z67 65),Z2541,(R (R Z6471 u24 24) u88 88),(R u65 Z67 65)⟩,⟨Z675,(R u121 Z2982 121),(R Z7169 u71 71),Z675⟩,⟨Z1112,Z3469,(R (R (R (R Z7680 u24 24) u88 88) u111 111) u119 119),Z1112⟩,⟨(R Z1737 u38 38),(R (R Z5377 u36 36) u100 100),(R Z1737 u38 38),(R Z1737 u38 38)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z2587,Z6779,(R u37 (R u1 Z207 1) 37)⟩,⟨Z707,Z3158,Z7401,Z707⟩,⟨Z1254,Z3641,Z1254,Z1254⟩,⟨(R u74 Z2162 74),(R (R (R Z5771 u36 36) u100 100) u112 112),(R u74 Z2162 74),(R u74 Z2162 74)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R u37 Z2703 37),(R (R Z6971 u24 24) u88 88),(R u74 (R u65 Z434 65) 74)⟩,⟨(R Z801 u8 8),(R (R Z3262 u111 111) u119 119),(R (R (R Z7503 u24 24) u88 88) u99 99),(R Z801 u8 8)⟩,⟨(R u91 Z1384 91),Z3746,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u44 (R Z2245 u36 36) 44),(R (R Z5984 u24 24) u88 88),(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z2407 u39 39),(R (R Z6355 u24 24) u88 88),(R u65 Z31 65)⟩,⟨(R Z616 u108 108),(R u121 Z2931 121),(R (R (R Z7114 u24 24) u71 71) u88 88),(R Z616 u108 108)⟩,⟨Z1003,Z3375,(R (R (R (R Z7655 u24 24) u88 88) u99 99) u111 111),Z1003⟩,⟨(R u91 Z1592 91),Z3868,(R u91 Z1592 91),(R u91 Z1592 91)⟩⟩,⟨⟨(R u65 Z71 65),Z2560,(R (R (R Z6475 u24 24) u88 88) u111 111),(R u65 Z71 65)⟩,⟨Z685,(R u121 (R u91 Z3038 91) 121),(R (R Z7308 u24 24) u88 88),Z685⟩,⟨(R u85 Z1126 85),Z3508,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R (R Z1786 u36 36) u39 39),(R Z5397 u112 112),(R (R Z1786 u36 36) u39 39),(R (R Z1786 u36 36) u39 39)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z2606,(R (R Z6819 u24 24) u88 88),(R (R Z270 u8 8) u38 38)⟩,⟨(R u74 Z714 74),Z3177,Z7408,(R u74 Z714 74)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z3647,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u44 Z2175 44),(R (R Z5780 u36 36) u100 100),(R u44 Z2175 44),(R u44 Z2175 44)⟩⟩,⟨⟨(R u65 Z450 65),(R Z2776 u38 38),(R (R (R Z6977 u24 24) u88 88) u111 111),(R u65 Z450 65)⟩,⟨Z896,Z3277,(R (R Z7509 u24 24) u88 88),Z896⟩,⟨(R u27 Z1404 27),Z3752,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u37 Z2291 37),(R (R Z6054 u24 24) u88 88),(R u37 Z2291 37),(R u37 Z2291 37)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u44 Z2441 44),(R (R Z6454 u24 24) u88 88),(R u1 Z38 1)⟩,⟨Z642,(R u121 Z2942 121),(R (R Z7119 u71 71) u99 99),Z642⟩,⟨(R Z1038 u88 88),Z3382,(R (R (R Z7659 u24 24) u88 88) u99 99),(R Z1038 u88 88)⟩,⟨(R Z1656 u88 88),(R (R Z5013 u36 36) u100 100),(R Z1656 u88 88),(R Z1656 u88 88)⟩⟩,⟨⟨(R u1 Z101 1),Z2577,(R (R Z6479 u24 24) u88 88),(R u1 Z101 1)⟩,⟨(R u74 Z698 74),(R Z3099 u108 108),(R (R Z7337 u24 24) u88 88),(R u74 Z698 74)⟩,⟨(R u85 Z1130 85),Z3591,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R (R (R u37 Z1888 37) u38 38) u39 39),(R Z5735 u112 112),(R (R (R u37 Z1888 37) u38 38) u39 39),(R (R (R u37 Z1888 37) u38 38) u39 39)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z2647,(R (R Z6825 u24 24) u88 88),(R (R Z322 u8 8) u39 39)⟩,⟨Z726,Z3198,(R (R Z7428 u24 24) u88 88),Z726⟩,⟨Z1307,Z3665,Z1307,Z1307⟩,⟨(R (R (R Z2221 u99 99) u108 108) u111 111),(R (R Z5849 u112 112) u120 120),(R (R (R Z2221 u99 99) u108 108) u111 111),(R (R (R Z2221 u99 99) u108 108) u111 111)⟩⟩,⟨⟨(R u74 Z509 74),(R (R (R Z2802 u102 102) u117 117) u120 120),(R (R Z6981 u24 24) u88 88),(R u74 Z509 74)⟩,⟨Z930,(R (R Z3314 u112 112) u120 120),(R (R (R Z7638 u24 24) u88 88) u111 111),Z930⟩,⟨(R u85 Z1481 85),Z3763,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R Z2351 u38 38),Z6237,(R Z2351 u38 38),(R Z2351 u38 38)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z2376 u102 102) u109 109) u112 112),Z6296,(R u1 Z9 1)⟩,⟨(R u91 Z544 91),Z2821,(R (R Z7093 u71 71) u119 119),(R u91 Z544 91)⟩,⟨Z935,Z3351,(R (R Z7646 u24 24) u88 88),Z935⟩,⟨Z1552,Z3816,Z1552,Z1552⟩⟩,⟨⟨(R u74 (R u65 Z63 65) 74),(R u44 Z2454 44),(R (R (R Z6460 u24 24) u88 88) u99 99),(R u74 (R u65 Z63 65) 74)⟩,⟨(R (R Z669 u69 69) u109 109),(R u121 Z2973 121),(R (R Z7144 u71 71) u99 99),(R (R Z669 u69 69) u109 109)⟩,⟨(R (R u85 (R Z1092 u69 69) 85) u117 117),Z3441,(R (R Z7677 u24 24) u88 88),(R (R u85 (R Z1092 u69 69) 85) u117 117)⟩,⟨Z1712,(R (R Z5374 u36 36) u100 100),Z1712,Z1712⟩⟩,⟨⟨(R (R Z163 u8 8) u36 36),Z2583,(R (R Z6719 u24 24) u88 88),(R (R Z163 u8 8) u36 36)⟩,⟨(R u74 Z704 74),(R u121 Z3132 121),Z7343,(R u74 Z704 74)⟩,⟨Z1167,Z3635,Z1167,Z1167⟩,⟨(R u74 Z2150 74),(R (R Z5765 u36 36) u100 100),(R u74 Z2150 74),(R u74 Z2150 74)⟩⟩,⟨⟨(R u104 (R u72 Z394 72) 104),Z2660,(R (R Z6920 u24 24) u88 88),(R u104 (R u72 Z394 72) 104)⟩,⟨(R (R Z775 u71 71) u111 111),Z3211,(R (R Z7433 u24 24) u88 88),(R (R Z775 u71 71) u111 111)⟩,⟨(R u91 Z1379 91),Z3739,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u44 Z2233 44),(R (R Z5981 u24 24) u88 88),(R u44 Z2233 44),(R u44 Z2233 44)⟩⟩⟩,⟨⟨⟨(R u1 Z18 1),(R Z2403 u39 39),(R Z6313 u99 99),(R u1 Z18 1)⟩,⟨Z565,Z2870,(R (R (R (R Z7109 u24 24) u71 71) u88 88) u99 99),Z565⟩,⟨(R u91 Z979 91),Z3359,(R (R (R Z7650 u24 24) u88 88) u119 119),(R u91 Z979 91)⟩,⟨(R u91 Z1586 91),Z3841,(R u91 Z1586 91),(R u91 Z1586 91)⟩⟩,⟨⟨(R u65 Z68 65),Z2553,(R (R Z6472 u24 24) u88 88),(R u65 Z68 65)⟩,⟨Z679,(R u57 (R u27 Z3014 27) 57),(R (R Z7172 u71 71) u119 119),Z679⟩,⟨Z1113,Z3470,(R (R (R Z7681 u24 24) u88 88) u111 111),Z1113⟩,⟨(R (R (R Z1760 u97 97) u100 100) u102 102),(R (R (R Z5378 u36 36) u100 100) u120 120),(R (R (R Z1760 u97 97) u100 100) u102 102),(R (R (R Z1760 u97 97) u100 100) u102 102)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z2588,(R (R Z6781 u24 24) u88 88),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u74 Z709 74),Z3167,(R Z7402 u99 99),(R u74 Z709 74)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z3642,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u74 Z2163 74),(R (R (R Z5775 u36 36) u100 100) u120 120),(R u74 Z2163 74),(R u74 Z2163 74)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z2753,(R (R Z6972 u24 24) u88 88),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u85 (R u65 Z862 65) 85),(R (R Z3263 u111 111) u119 119),(R (R Z7506 u24 24) u88 88),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u91 Z1385 91),Z3747,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u37 Z2278 37),Z5985,(R u37 Z2278 37),(R u37 Z2278 37)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R u44 Z2436 44),(R (R Z6356 u24 24) u88 88),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z630,(R u121 Z2932 121),(R (R (R Z7115 u24 24) u71 71) u88 88),Z630⟩,⟨Z1005,Z3376,(R (R (R Z7656 u24 24) u88 88) u99 99),Z1005⟩,⟨(R u91 Z1597 91),Z3875,(R u91 Z1597 91),(R u91 Z1597 91)⟩⟩,⟨⟨Z88,Z2570,(R (R (R Z6476 u24 24) u88 88) u111 111),Z88⟩,⟨Z686,(R u121 (R u91 Z3040 91) 121),(R (R Z7332 u24 24) u88 88),Z686⟩,⟨(R u85 Z1127 85),Z3572,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R (R Z1787 u36 36) u39 39),(R (R Z5609 u36 36) u100 100),(R (R Z1787 u36 36) u39 39),(R (R Z1787 u36 36) u39 39)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),(R (R Z2641 u99 99) u119 119),(R (R (R Z6820 u24 24) u88 88) u99 99),(R (R Z271 u8 8) u38 38)⟩,⟨(R u74 Z715 74),Z3178,(R (R Z7423 u24 24) u88 88),(R u74 Z715 74)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z3651,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u44 Z2179 44),(R (R (R Z5783 u36 36) u100 100) u120 120),(R u44 Z2179 44),(R u44 Z2179 44)⟩⟩,⟨⟨(R u74 Z497 74),(R Z2777 u38 38),(R (R Z6978 u24 24) u88 88),(R u74 Z497 74)⟩,⟨Z898,Z3278,(R (R Z7633 u24 24) u88 88),Z898⟩,⟨(R u91 Z1428 91),Z3754,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2299,(R (R (R Z6121 u24 24) u71 71) u88 88),Z2299,Z2299⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u44 Z2442 44),(R (R Z6455 u24 24) u88 88),(R u1 Z39 1)⟩,⟨Z643,(R u121 Z2943 121),(R Z7124 u71 71),Z643⟩,⟨(R Z1040 u88 88),Z3384,(R (R (R Z7673 u24 24) u88 88) u111 111),(R Z1040 u88 88)⟩,⟨(R Z1658 u88 88),(R (R (R Z5014 u36 36) u100 100) u112 112),(R Z1658 u88 88),(R Z1658 u88 88)⟩⟩,⟨⟨(R u1 Z103 1),Z2579,(R (R Z6482 u24 24) u88 88),(R u1 Z103 1)⟩,⟨Z700,Z3100,(R (R (R Z7338 u24 24) u88 88) u111 111),Z700⟩,⟨(R u85 Z1131 85),Z3613,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨Z2086,(R Z5736 u112 112),Z2086,Z2086⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z2652,(R (R Z6826 u24 24) u88 88),(R (R Z323 u8 8) u39 39)⟩,⟨Z728,Z3199,(R (R (R Z7429 u24 24) u88 88) u111 111),Z728⟩,⟨(R u74 Z1350 74),Z3666,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u44 Z2224 44),(R Z5850 u112 112),(R u44 Z2224 44),(R u44 Z2224 44)⟩⟩,⟨⟨(R u74 Z510 74),(R (R (R Z2803 u102 102) u117 117) u120 120),(R (R (R Z7056 u24 24) u71 71) u88 88),(R u74 Z510 74)⟩,⟨Z931,Z3317,(R (R Z7639 u24 24) u88 88),Z931⟩,⟨(R u85 Z1482 85),Z3810,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨(R Z2353 u38 38),(R (R Z6245 u24 24) u88 88),(R Z2353 u38 38),(R Z2353 u38 38)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11829 ok11829)
