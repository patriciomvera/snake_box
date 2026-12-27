import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1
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
private def s37439 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 141304359002305) (lf 720660608143589402) (lf 155655)) (node (lf 450388552724029474) (lf 900815593186639896) (lf 450388552724029474) (lf 450388552724029474)) (node (lf 4362592287) (lf 1135023667215827008) (lf 4362592287) (lf 4362592287)) (node (lf 128108608413863) (lf 140754065293422) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 2877899257575230226438) (lf 3391859) (lf 846764698258341920) (lf 2877899257575230226438)) (node (lf 33538393350181) (lf 9371756723147742019612) (lf 33538393350181) (lf 33538393350181)) (node (lf 15570903176) (lf 846751500763291656) (lf 15570903176) (lf 15570903176)) (node (lf 139104127639781) (lf 8117414143935113560072) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 101165808427144) (lf 1116999921246863400) (lf 1153011673151160356) (lf 101165808427144)) (node (lf 132504104607919) (lf 9297933724652820332584) (lf 132504104607919) (lf 132504104607919)) (node (lf 8120967255) (lf 806241100657721370) (lf 8120967255) (lf 8120967255)) (node (lf 2023603) (lf 720652913575460876) (lf 2023603) (lf 2023603))) (node (node (lf 88521357615247) (lf 139651400097918) (lf 9445795924111591833670) (lf 88521357615247)) (node (lf 12953526425) (lf 9298023798844391161900) (lf 12953526425) (lf 12953526425)) (node (lf 9371954918371161129118) (lf 1044933531652653104) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 114852675792889672658288700) (lf 7305631307199385174030) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 11074084997) (lf 141303419248833) (lf 792718204194914330) (lf 11074084997)) (node (lf 1368103) (lf 1008916277895102488) (lf 1368103) (lf 1368103)) (node (lf 17114325167) (lf 1144031966519083094) (lf 17114325167) (lf 17114325167)) (node (lf 66528037642281) (lf 5903597689503081414664) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 87970460827784) (lf 3539327) (lf 8707854082677108604960) (lf 87970460827784)) (node (lf 15906218149) (lf 1008922875233304604) (lf 15906218149) (lf 15906218149)) (node (lf 1053962173398220994) (lf 806232303625043980) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 69826572574823) (lf 1062924286098538504) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 2214830107) (lf 1144021519279570988) (lf 1153018270220681264) (lf 2214830107)) (node (lf 417811) (lf 8264979106917989695528) (lf 417811) (lf 417811)) (node (lf 14832853147) (lf 792721498770374688) (lf 14832853147) (lf 14832853147)) (node (lf 16712114405) (lf 8560081960708442816524) (lf 16712114405) (lf 16712114405))) (node (node (lf 1318945) (lf 1026943873429831776) (lf 140746079191120) (lf 1318945)) (node (lf 35738222026805) (lf 9150666019036560490540) (lf 35738222026805) (lf 35738222026805)) (node (lf 70925010313297) (lf 108863664291910) (lf 70925010313297) (lf 70925010313297)) (node (lf 139104664527069) (lf 9445471634152094990350) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 13356032135) (lf 3440943) (lf 8560280126788628873242) (lf 13356032135)) (node (lf 89464347826477860678582308) (lf 8412426952121298173980) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 106115557171377) (lf 1117024663211278448) (lf 106115557171377) (lf 106115557171377)) (node (lf 136904835899561) (lf 8191047997842755108872) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 3489857554) (lf 878294296783290396) (lf 8191147092427720228900) (lf 3489857554)) (node (lf 61026184060943) (lf 9298275991627431346204) (lf 61026184060943) (lf 61026184060943)) (node (lf 14966972615) (lf 76973196337164) (lf 14966972615) (lf 14966972615)) (node (lf 62129856716849) (lf 9445795890026731372552) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 4093878285) (lf 1035935128759353396) (lf 8560181066288524214332) (lf 4093878285)) (node (lf 516135) (lf 1135017068535447592) (lf 516135) (lf 516135)) (node (lf 123709890978005) (lf 98417029005344) (lf 123709890978005) (lf 123709890978005)) (node (lf 2023639) (lf 9445624755439914237964) (lf 2023639) (lf 2023639))) (node (node (lf 123705863954589) (lf 1135039060579942512) (lf 1153049056546504808) (lf 123705863954589)) (node (lf 33538661785629) (lf 8264979113515059462196) (lf 33538661785629) (lf 33538661785629)) (node (lf 6913040483) (lf 135804584968272) (lf 6913040483) (lf 6913040483)) (node (lf 141304358756543) (lf 846754802653691918) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 106507) (lf 3375425) (lf 738678307201253408) (lf 106507)) (node (lf 128104984289417) (lf 6862963500321660567580) (lf 128104984289417) (lf 128104984289417)) (node (lf 1630403) (lf 9372063014101892137072) (lf 1630403) (lf 1630403)) (node (lf 1925347) (lf 7305649318299359805448) (lf 1925347) (lf 1925347))) (node (node (lf 14429642887) (lf 1080971123556745246) (lf 999889283538616356) (lf 14429642887)) (node (lf 62126769446959) (lf 8265006123018195828766) (lf 62126769446959) (lf 62126769446959)) (node (lf 8043744303020015894674) (lf 78070694699022) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 141303419347121) (lf 6936669403027247153164) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 990879889489084556) (lf 963877535526600768) (lf 990900775847329862) (lf 990879889489084556)) (node (lf 9076653869361316282518) (lf 954858790057263148) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 53332690034719) (lf 1153057305299779620) (lf 53332690034719) (lf 53332690034719)) (node (lf 8523833403) (lf 8707908114877520871436) (lf 8523833403) (lf 8523833403))) (node (node (lf 1335331) (lf 8855139800492854706200) (lf 1335331) (lf 1335331)) (node (lf 139101174472885) (lf 9372026952319524274228) (lf 139101174472885) (lf 139101174472885)) (node (lf 130307497681061) (lf 120958292443228) (lf 130307497681061) (lf 130307497681061)) (node (lf 70927023611969) (lf 8560280120191559106574) (lf 70927023611969) (lf 70927023611969))))) (node (node (node (node (lf 1106053) (lf 141304358904033) (lf 720660610156855322) (lf 1106053)) (node (lf 99517413531813) (lf 954862087250018328) (lf 99517413531813) (lf 99517413531813)) (node (lf 8523341883) (lf 9371954901322555981888) (lf 8523341883) (lf 8523341883)) (node (lf 1108013067185733798) (lf 6051162634893771505672) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 13892968591) (lf 3449251) (lf 8560181050895361425440) (lf 13892968591)) (node (lf 59927477755949) (lf 900825489059872796) (lf 59927477755949) (lf 59927477755949)) (node (lf 876635) (lf 135798813491208) (lf 876635) (lf 876635)) (node (lf 139104396091565) (lf 846751504118808584) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 3320549056651515281418) (lf 878297596391964716) (lf 8707709976285125509168) (lf 3320549056651515281418)) (node (lf 12953460909) (lf 7084333443002902364200) (lf 12953460909) (lf 12953460909)) (node (lf 6443155480) (lf 891797393312735258) (lf 6443155480) (lf 6443155480)) (node (lf 1859795) (lf 7305649320498383061004) (lf 1859795) (lf 1859795))) (node (node (lf 122606352326799) (lf 126458065870950) (lf 1062970465587003472) (lf 122606352326799)) (node (lf 16711622809) (lf 1035937877001551916) (lf 16711622809) (lf 16711622809)) (node (lf 53332690051153) (lf 135801498091568) (lf 53332690051153) (lf 53332690051153)) (node (lf 141304224768237) (lf 8560009904213916385294) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 1006706695) (lf 9482770506746634698944) (lf 8191201130125690634266) (lf 1006706695)) (node (lf 11745435815) (lf 1080980469002928152) (lf 11745435815) (lf 11745435815)) (node (lf 70922862567473) (lf 1035953272043389028) (lf 70922862567473) (lf 70922862567473)) (node (lf 136904835916005) (lf 639585919246123016) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 96767761809544) (lf 878300893584719896) (lf 8707863089876363362336) (lf 96767761809544)) (node (lf 103915728511141) (lf 8486511165991677591580) (lf 103915728511141) (lf 103915728511141)) (node (lf 129757137707148) (lf 1112485874379390988) (lf 129757137707148) (lf 129757137707148)) (node (lf 4132570630350539702318) (lf 8560280116893024223240) (lf 4132570630350539702318) (lf 4132570630350539702318))) (node (node (lf 1946378253) (lf 1026927929101942830) (lf 990888682427482160) (lf 1946378253)) (node (lf 1466515) (lf 900825489865179176) (lf 1466515) (lf 1466515)) (node (lf 14698569883) (lf 1112497970349654048) (lf 14698569883) (lf 14698569883)) (node (lf 16980549845) (lf 846753701128798220) (lf 16980549845) (lf 16980549845))) (node (node (lf 35736342749209) (lf 1135030264486920288) (lf 9445732885811436437596) (lf 35736342749209)) (node (lf 33539064504365) (lf 8486313017503677579310) (lf 33539064504365) (lf 33539064504365)) (node (lf 6510223393) (lf 1112510067527876678) (lf 6510223393) (lf 6510223393)) (node (lf 9445872513900345131228) (lf 8117360104038119899150) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 2684428294) (lf 3391797) (lf 8560289133987883630618) (lf 2684428294)) (node (lf 97318121824421) (lf 6420223628153316507676) (lf 97318121824421) (lf 97318121824421)) (node (lf 141300197728433) (lf 9150666047623862812768) (lf 141300197728433) (lf 141300197728433)) (node (lf 132506789159081) (lf 9445426594857286320136) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 2080579607) (lf 116561320050716) (lf 9445525689442251440164) (lf 2080579607)) (node (lf 12819243183) (lf 8264898036627138740254) (lf 12819243183) (lf 12819243183)) (node (lf 62128917192783) (lf 1153057303689166860) (lf 62128917192783) (lf 62128917192783)) (node (lf 70926084186193) (lf 6493893502061884063756) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 85837127663781805736280076) (lf 1144021519816441908) (lf 1062952873400860732) (lf 85837127663781805736280076)) (node (lf 1515687) (lf 9298167911833444024360) (lf 1515687) (lf 1515687)) (node (lf 139103322218709) (lf 891802890870874148) (lf 139103322218709) (lf 139103322218709)) (node (lf 113643749955258445950943288) (lf 1062926485121794060) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 123708011454623) (lf 1144052856904466556) (lf 123708011454623) (lf 123708011454623)) (node (lf 2361457992901419434012) (lf 8265006135112823734324) (lf 2361457992901419434012) (lf 2361457992901419434012)) (node (lf 15369789603) (lf 129754385449040) (lf 15369789603) (lf 15369789603)) (node (lf 1153061708849987774) (lf 8191246159524894654478) (lf 1153061708849987774) (lf 1153061708849987774)))) (node (node (node (lf 1879154698) (lf 3547567) (lf 8117360113933724549152) (lf 1879154698)) (node (lf 8560081976655523119240) (lf 9371720694350722990108) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 56080865017927) (lf 135802302988339) (lf 56080865017927) (lf 56080865017927)) (node (lf 68726792478765) (lf 8707601867903835865096) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 2214797321) (lf 878296496611885096) (lf 1153011673150914596) (lf 2214797321)) (node (lf 62126769446953) (lf 8855446048566051340318) (lf 62126769446953) (lf 62126769446953)) (node (lf 16376307922) (lf 990890333842407438) (lf 16376307922) (lf 16376307922)) (node (lf 140753663525040) (lf 8559982881516640485388) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 1302559) (lf 1080971125838446656) (lf 108859033780294) (lf 1302559)) (node (lf 8120639541) (lf 8264952087519248678956) (lf 8120639541) (lf 8120639541)) (node (lf 69825364451359) (lf 891811144321777712) (lf 69825364451359) (lf 69825364451359)) (node (lf 17114816747) (lf 1152998479011627020) (lf 17114816747) (lf 17114816747))) (node (node (lf 1351843) (lf 6862900447727854010392) (lf 1351843) (lf 1351843)) (node (lf 103915996946589) (lf 9298023806540972556346) (lf 103915996946589) (lf 103915996946589)) (node (lf 134706081079461) (lf 122053173428275) (lf 134706081079461) (lf 134706081079461)) (node (lf 70926889525345) (lf 8560289127390813863950) (lf 70926889525345) (lf 70926889525345))))) (node (node (node (node (lf 1204359) (lf 141304224751841) (lf 8117306067439661121562) (lf 1204359)) (node (lf 125906229502117) (lf 9371756720948718764056) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953575611) (lf 9298276011418640646208) (lf 12953575611) (lf 12953575611)) (node (lf 66527500755045) (lf 630578719991365640) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 11879440525) (lf 3391869) (lf 990879885126402080) (lf 11879440525)) (node (lf 59926403915789) (lf 8855301932278463594524) (lf 59926403915789) (lf 59926403915789)) (node (lf 1794253) (lf 1062947927477813256) (lf 1794253) (lf 1794253)) (node (lf 139104127393965) (lf 8191246156226359771144) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 102814874558611) (lf 109964250415148) (lf 8117459201921619902512) (lf 102814874558611)) (node (lf 132504104607913) (lf 6862999535715749363752) (lf 132504104607913) (lf 132504104607913)) (node (lf 6376104027) (lf 990876586591281178) (lf 6376104027) (lf 6376104027)) (node (lf 2007157) (lf 8560027917512914272268) (lf 2007157) (lf 2007157))) (node (node (lf 122606218076303) (lf 139652205404286) (lf 1062971565098647632) (lf 122606218076303)) (node (lf 94905178124558541550665754) (lf 1008922876307046444) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8657838175) (lf 990895284127760444) (lf 8657838175) (lf 8657838175)) (node (lf 139105067180221) (lf 6493992582353198022670) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 9597689991) (lf 3383707) (lf 891797395997245466) (lf 9597689991)) (node (lf 8486285992611741450374) (lf 9371954879332323426328) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 96718788228421268288241712) (lf 1117019164847833190) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 132506789404841) (lf 639585921259388936) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 10403111059) (lf 963877532842246168) (lf 1044923081863004192) (lf 10403111059)) (node (lf 130304812916909) (lf 9371954881531346681884) (lf 130304812916909) (lf 130304812916909)) (node (lf 7449747535) (lf 98415686582284) (lf 7449747535) (lf 7449747535)) (node (lf 70926084202605) (lf 8560289124092278980616) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 51129237069837) (lf 1135014320159031342) (lf 999895881682239536) (lf 51129237069837)) (node (lf 93091568025198314593337380) (lf 9298023796645367906344) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 53332555816989) (lf 990879885126164512) (lf 53332555816989) (lf 53332555816989)) (node (lf 16443416757) (lf 8707709956493916209164) (lf 16443416757) (lf 16443416757))) (node (node (lf 53330676293657) (lf 1117018065000661092) (lf 1153042459476738140) (lf 53330676293657)) (node (lf 68723570860077) (lf 963880283097710638) (lf 68723570860077) (lf 68723570860077)) (node (lf 123710025212065) (lf 1153030368271532102) (lf 123710025212065) (lf 123710025212065)) (node (lf 9335178535360133824700) (lf 792711607125147662) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 110512261111943) (lf 3424567) (lf 6493992592248802672672) (lf 110512261111943)) (node (lf 128104447402121) (lf 900812294920142876) (lf 128104447402121) (lf 128104447402121)) (node (lf 141300197695649) (lf 9372063005305799114848) (lf 141300197695649) (lf 141300197695649)) (node (lf 8855486620552901755048) (lf 7305631303900850290696) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 10268893331) (lf 1080971123422527516) (lf 8560136017098110894116) (lf 10268893331)) (node (lf 12819226767) (lf 7084324430306089467934) (lf 12819226767) (lf 12819226767)) (node (lf 61579094270030) (lf 1112477078420455438) (lf 61579094270030) (lf 61579094270030)) (node (lf 70926084153393) (lf 8190993956846249820172) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 103914386186381) (lf 1008913531397734458) (lf 8560280145480326545468) (lf 103914386186381)) (node (lf 1466535) (lf 9150611973642008690728) (lf 1466535) (lf 1466535)) (node (lf 139103053717661) (lf 90167940087844) (lf 139103053717661) (lf 139103053717661)) (node (lf 1153058410315284712) (lf 8560280119092047478796) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 12953329821) (lf 6641530511643681980440) (lf 12953329821) (lf 12953329821)) (node (lf 106115557187741) (lf 116561655791668) (lf 106115557187741) (lf 106115557187741)) (node (lf 1876069) (lf 16576790608) (lf 1876069) (lf 1876069)) (node (lf 70927023841393) (lf 9445624756539425865742) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 11610988677) (lf 3457381) (lf 792721502729797664) (lf 11610988677)) (node (lf 12550774947) (lf 8855220867485170778140) (lf 12550774947) (lf 12550774947)) (node (lf 7896134315035445444742) (lf 693629112828510216) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 68726792429613) (lf 792708306576998408) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 2214797321) (lf 878307491728326696) (lf 990882085357715492) (lf 2214797321)) (node (lf 504438345926295592) (lf 6420241649148895789096) (lf 504438345926295592) (lf 504438345926295592)) (node (lf 6376054855) (lf 1062947927880466446) (lf 6376054855) (lf 6376054855)) (node (lf 1007715) (lf 6493974566855176880140) (lf 1007715) (lf 1007715))) (node (node (lf 52229017165847) (lf 14228717763) (lf 990900777055387718) (lf 52229017165847)) (node (lf 3825541145) (lf 9371756731943835041836) (lf 3825541145) (lf 3825541145)) (node (lf 140202833862871) (lf 990888681219186736) (lf 140202833862871) (lf 140202833862871)) (node (lf 9372081034554964132026) (lf 6936669404126758780942) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 1351717) (lf 9297870665461944008728) (lf 1351717) (lf 1351717)) (node (lf 7084401006900703232156) (lf 9150593969139103825978) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1099008066820260004) (lf 127550731649075) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 70926621089857) (lf 1044913186258354190) (lf 70926621089857) (lf 70926621089857))))) (node (node (node (node (lf 1597587) (lf 141304224555201) (lf 8117360110635189665818) (lf 1597587)) (node (lf 8412490009117514285188) (lf 9150422813661565763608) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12819325103) (lf 131955624050800) (lf 12819325103) (lf 12819325103)) (node (lf 66527500754985) (lf 8707493781512778776584) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 10805682313) (lf 3383707) (lf 87968312852512) (lf 10805682313)) (node (lf 11879686285) (lf 1008916278163537948) (lf 11879686285) (lf 11879686285)) (node (lf 1925327) (lf 1153019920025387016) (lf 1925327) (lf 1925327)) (node (lf 9298240007368015970476) (lf 9445624753240890982408) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 981886983952629915) (lf 1035935128222482476) (lf 999895880608383024) (lf 981886983952629915)) (node (lf 1466419) (lf 9150395800859894513704) (lf 1466419) (lf 1466419)) (node (lf 6376087579) (lf 84669777731610) (lf 6376087579) (lf 6376087579)) (node (lf 8389566565) (lf 7305703363693911605260) (lf 8389566565) (lf 8389566565))) (node (node (lf 8191075032088930599054) (lf 1080981571400237142) (lf 127550731649104) (lf 8191075032088930599054)) (node (lf 12819325083) (lf 9371954890327439704108) (lf 12819325083) (lf 12819325083)) (node (lf 70925010329633) (lf 1062952878165819452) (lf 70925010329633) (lf 70925010329633)) (node (lf 141304224719037) (lf 8191093037137563779086) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 10134610055) (lf 3375401) (lf 1062934181703188506) (lf 10134610055)) (node (lf 57727649128485) (lf 6198817663272125448220) (lf 57727649128485) (lf 57727649128485)) (node (lf 106115691421857) (lf 1144050658216755320) (lf 106115691421857) (lf 106115691421857)) (node (lf 136905372803301) (lf 6936669400828223897608) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1946361875) (lf 1080971123154092056) (lf 1153009474127904800) (lf 1946361875)) (node (lf 130303739076749) (lf 9298194926834138529820) (lf 130303739076749) (lf 130303739076749)) (node (lf 5302181903) (lf 1112510063635562508) (lf 5302181903) (lf 5302181903)) (node (lf 62129856913489) (lf 8707908112678497615880) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 6241394717) (lf 116561320247348) (lf 1062946276465541168) (lf 6241394717)) (node (lf 9002857885867424759972) (lf 1026930677478359080) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 52782799994908) (lf 1112516662047604768) (lf 52782799994908) (lf 52782799994908)) (node (lf 974935) (lf 8117459182130410602508) (lf 974935) (lf 974935))) (node (node (lf 432380750814494744) (lf 1117019164512288870) (lf 1062971565232980062) (lf 432380750814494744)) (node (lf 68723839311925) (lf 9371954891426951331886) (lf 68723839311925) (lf 68723839311925)) (node (lf 123709958095008) (lf 120954265763920) (lf 123709958095008) (lf 123709958095008)) (node (lf 115457138711704186634747966) (lf 8117414147233648443406) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 13490135177) (lf 3440955) (lf 8117306070738196004896) (lf 13490135177)) (node (lf 101716168319113) (lf 9150341751067296202780) (lf 101716168319113) (lf 101716168319113)) (node (lf 9445602264933595545760) (lf 9150666049822886068324) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7449976939) (lf 8560009900915381501960) (lf 7449976939) (lf 7449976939))) (node (node (lf 10671546515) (lf 878300893987373086) (lf 8707755005684329529380) (lf 10671546515)) (node (lf 35737416622125) (lf 9371720695450234617886) (lf 35737416622125) (lf 35737416622125)) (node (lf 14295916691) (lf 1112485874513608718) (lf 14295916691) (lf 14295916691)) (node (lf 111225898279995991999184944) (lf 9445372553860781031436) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 121506840682637) (lf 1135014320964337722) (lf 999902478752006204) (lf 121506840682637)) (node (lf 2023615) (lf 9372026945722454507560) (lf 2023615) (lf 2023615)) (node (lf 9298167940976811278492) (lf 1062947929356861476) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 1153058410315186360) (lf 8560289126291302236172) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 15100813465) (lf 954848893110288408) (lf 15100813465) (lf 15100813465)) (node (lf 103916399599773) (lf 1144030865665278004) (lf 103916399599773) (lf 103916399599773)) (node (lf 7315693605) (lf 1044956066809086003) (lf 7315693605) (lf 7315693605)) (node (lf 70927023808609) (lf 1062927584633421838) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 207182076540174342) (lf 3539303) (lf 8117414157129253093408) (lf 207182076540174342)) (node (lf 128655344124076) (lf 8264952078723155656732) (lf 128655344124076) (lf 128655344124076)) (node (lf 128106595147913) (lf 738665109102297096) (lf 128106595147913) (lf 128106595147913)) (node (lf 558506284292014124) (lf 792708308590264328) (lf 558506284292014124) (lf 558506284292014124))) (node (node (lf 87971199107208) (lf 1008913530189774888) (lf 8707908128071660404772) (lf 87971199107208)) (node (lf 106114751783081) (lf 900814494748737576) (lf 106114751783081) (lf 106114751783081)) (node (lf 1108007568553951430) (lf 1153057303823384590) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2007267) (lf 8117288045344570212364) (lf 2007267) (lf 2007267))) (node (node (lf 52228882915343) (lf 126457260564582) (lf 9445732873716808532038) (lf 52228882915343)) (node (lf 12416622761) (lf 9297996777246626889772) (lf 12416622761) (lf 12416622761)) (node (lf 122610245099679) (lf 999895880608145456) (lf 122610245099679) (lf 122610245099679)) (node (lf 70926889361469) (lf 693632415322816526) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 55528357437477) (lf 954855490180153368) (lf 55528357437477) (lf 55528357437477)) (node (lf 9298010295745849426076) (lf 116561655889984) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 61029942616103) (lf 129749754937395) (lf 61029942616103) (lf 61029942616103)) (node (lf 4759827490548327645248) (lf 1152999578523254798) (lf 4759827490548327645248) (lf 4759827490548327645248)))))) (node (node (node (node (node (lf 286727) (lf 141304358969585) (lf 8117288053041151606810) (lf 286727)) (node (lf 450388552992464930) (lf 6862999526919656341528) (lf 450388552992464930) (lf 450388552992464930)) (node (lf 8523358271) (lf 8855446067257749012544) (lf 8523358271) (lf 8523358271)) (node (lf 1108013067185963206) (lf 5239505895649074839560) (lf 1108013067185963206) (lf 1108013067185963206))) (node (node (lf 11745222791) (lf 3375481) (lf 9445579730438756728864) (lf 11745222791)) (node (lf 26941055082509) (lf 7084387479601361141788) (lf 26941055082509) (lf 26941055082509)) (node (lf 745551) (lf 846775145363636232) (lf 745551) (lf 745551)) (node (lf 139104127639725) (lf 8191201120230085984264) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1269787) (lf 1134999473395925003) (lf 846773492338098224) (lf 1269787)) (node (lf 16174686383) (lf 9371720700947792756776) (lf 16174686383) (lf 16174686383)) (node (lf 6510272537) (lf 1112485875318915098) (lf 6510272537) (lf 6510272537)) (node (lf 2056419) (lf 9445453618654073847820) (lf 2056419) (lf 2056419))) (node (node (lf 105014166282395) (lf 117661972848726) (lf 1153030364848832582) (lf 105014166282395)) (node (lf 16711688377) (lf 9371810775139363586092) (lf 16711688377) (lf 16711688377)) (node (lf 9371950412022486253726) (lf 1062947930162167856) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 114852675792889672121417788) (lf 720654011073822734) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 11074117765) (lf 9482770506747171700960) (lf 9445525683944693301274) (lf 11074117765)) (node (lf 3154452519) (lf 1026930676404617240) (lf 3154452519) (lf 3154452519)) (node (lf 17114325151) (lf 1080987069293920352) (lf 17114325151) (lf 17114325151)) (node (lf 504460889471877160) (lf 6051171642093026263048) (lf 504460889471877160) (lf 504460889471877160))) (node (node (lf 96766553849992) (lf 878287699444989976) (lf 990879886334459936) (lf 96766553849992)) (node (lf 12684992653) (lf 1080980469271363612) (lf 12684992653) (lf 12684992653)) (node (lf 15906611405) (lf 1112477078286237708) (lf 15906611405) (lf 15906611405)) (node (lf 62129856897071) (lf 74774173319176) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 18143888236557) (lf 878300895061114926) (lf 8191345257408394657840) (lf 18143888236557)) (node (lf 1482931) (lf 9150422822457658785832) (lf 1482931) (lf 1482931)) (node (lf 14967070931) (lf 806241101060374560) (lf 14967070931) (lf 14967070931)) (node (lf 16712114389) (lf 8707655913298387664908) (lf 16712114389) (lf 16712114389))) (node (node (lf 18144022470681) (lf 1035951072684589152) (lf 8560289170271767347292) (lf 18144022470681)) (node (lf 35738222026797) (lf 9372026947921477763116) (lf 35738222026797) (lf 35738222026797)) (node (lf 53332555735073) (lf 108859637760070) (lf 53332555735073) (lf 53332555735073)) (node (lf 139104664527037) (lf 6936768483318561112078) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1122313) (lf 3457327) (lf 8707854079378573721626) (lf 1122313)) (node (lf 89464347826474012186542088) (lf 8855148809891132719132) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 106115557171361) (lf 1135039061720793200) (lf 106115557171361) (lf 106115557171361)) (node (lf 128108474212521) (lf 8559982879317617229832) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 3489890322) (lf 878300893853155356) (lf 8560081973902582349860) (lf 3489890322)) (node (lf 11142112670088899641358) (lf 9372062967922403770396) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 13893165199) (lf 98415686828044) (lf 13893165199) (lf 13893165199)) (node (lf 70926084186217) (lf 1152996279988371464) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 6241361933) (lf 1080971125033140276) (lf 891816087694917692) (lf 6241361933)) (node (lf 93696104730989123072213014) (lf 8486511172588747358248) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 139103322218715) (lf 806241101328810020) (lf 139103322218715) (lf 139103322218715)) (node (lf 2039929) (lf 990868890010124300) (lf 2039929) (lf 2039929))) (node (node (lf 123705863954585) (lf 1144046259834699888) (lf 1153051255569760364) (lf 123705863954585)) (node (lf 68723570810925) (lf 9150422829054728552500) (lf 68723570810925) (lf 68723570810925)) (node (lf 477437642305986594) (lf 127550328799283) (lf 477437642305986594) (lf 477437642305986594)) (node (lf 1153061709118619870) (lf 9445579720543152078862) (lf 1153061709118619870) (lf 1153061709118619870)))) (node (node (node (lf 122891) (lf 3408193) (lf 6936768493214165762080) (lf 122891)) (node (lf 128105521160329) (lf 7084324429206577840156) (lf 128105521160329) (lf 128105521160329)) (node (lf 1728707) (lf 9372081028500401651824) (lf 1728707) (lf 1728707)) (node (lf 2056427) (lf 738665111048454152) (lf 2056427) (lf 2056427))) (node (node (lf 7895918115861830975622) (lf 1116999920575774750) (lf 1044925280483409956) (lf 7895918115861830975622)) (node (lf 35737416605737) (lf 1080973872335814686) (lf 35737416605737) (lf 35737416605737)) (node (lf 134155184283858) (lf 98415820800014) (lf 134155184283858) (lf 134155184283858)) (node (lf 141303419314353) (lf 693631313797922828) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 990895282853224602) (lf 1008913531800387648) (lf 999907975236288582) (lf 990895282853224602)) (node (lf 1515577) (lf 8264925065921484406828) (lf 1515577) (lf 1515577)) (node (lf 69825498701911) (lf 846773490995847216) (lf 69825498701911) (lf 69825498701911)) (node (lf 17114833147) (lf 1044912086746726412) (lf 17114833147) (lf 17114833147))) (node (node (lf 2617548835) (lf 9150287705672744402968) (lf 2617548835) (lf 2617548835)) (node (lf 106115557073053) (lf 9298276004821570879540) (lf 106115557073053) (lf 106115557073053)) (node (lf 134706081112293) (lf 1153042459476590643) (lf 134706081112293) (lf 134706081112293)) (node (lf 70926889590897) (lf 8707854072781503954958) (lf 70926889590897) (lf 70926889590897))))) (node (node (node (node (lf 1204357) (lf 141304358904001) (lf 9445453626350655242266) (lf 1204357)) (node (lf 125905692598437) (lf 8486313005409049673752) (lf 125905692598437) (lf 125905692598437)) (node (lf 4228243487) (lf 9150666030031676768320) (lf 4228243487) (lf 4228243487)) (node (lf 1108012517094375590) (lf 6493884492663606050824) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 927837191354310790) (lf 3473785) (lf 8707755003485306273824) (lf 927837191354310790)) (node (lf 59926672416781) (lf 954868684588318748) (lf 59926672416781) (lf 59926672416781)) (node (lf 58280156708874) (lf 990866690986631176) (lf 58280156708874) (lf 58280156708874)) (node (lf 132507057627309) (lf 9445579717244617195528) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 3320675157441081655306) (lf 878300894926897196) (lf 846773494351364144) (lf 3320675157441081655306)) (node (lf 132504104607917) (lf 900815594260381736) (lf 132504104607917) (lf 132504104607917)) (node (lf 8053768216) (lf 84667764465690) (lf 8053768216) (lf 8053768216)) (node (lf 1859763) (lf 738667310071709708) (lf 1859763) (lf 1859763))) (node (node (lf 122608365609119) (lf 131955624009840) (lf 120953661784144) (lf 122608365609119)) (node (lf 9150449853405299277976) (lf 1080973873275338796) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 70925010329693) (lf 1153019922709741616) (lf 70925010329693) (lf 70925010329693)) (node (lf 141304224768221) (lf 8707583856803861233678) (lf 141304224768221) (lf 141304224768221)))) (node (node (node (lf 4764803079) (lf 9482770504547611443392) (lf 8560136011600552755226) (lf 4764803079)) (node (lf 15503532199) (lf 1144030863786229784) (lf 15503532199) (lf 15503532199)) (node (lf 70922862567457) (lf 1080989268317175908) (lf 70922862567457) (lf 70922862567457)) (node (lf 128108608659657) (lf 8117206978352254140424) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1204243) (lf 878307490654584856) (lf 999887085589217312) (lf 1204243)) (node (lf 97318390243469) (lf 8855446047466539712540) (lf 97318390243469) (lf 97318390243469)) (node (lf 1695823) (lf 846775145632071692) (lf 1695823) (lf 1695823)) (node (lf 4649083970763082022958) (lf 8707854069482969071624) (lf 4649083970763082022958) (lf 4649083970763082022958))) (node (node (lf 4093878299) (lf 1035935128356700206) (lf 9445723854422925869104) (lf 4093878299)) (node (lf 1482805) (lf 954868685393625128) (lf 1482805) (lf 1482805)) (node (lf 16846119067) (lf 87966299349024) (lf 16846119067) (lf 16846119067)) (node (lf 16980549813) (lf 8117414146134136815628) (lf 16980549813) (lf 16980549813))) (node (node (lf 53328528793625) (lf 1144037463741677664) (lf 1044956067211837532) (lf 53328528793625)) (node (lf 33539064504349) (lf 8265006131814288850990) (lf 33539064504349) (lf 33539064504349)) (node (lf 8657838113) (lf 1044943973187911750) (lf 8657838113) (lf 8657838113)) (node (lf 9445872513900345131196) (lf 8191147080333092323342) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 2684551177) (lf 3424565) (lf 999883787054333978) (lf 2684551177)) (node (lf 92919941079177) (lf 6641584557038233780252) (lf 92919941079177) (lf 92919941079177)) (node (lf 141300197728417) (lf 9298240000213807661152) (lf 141300197728417) (lf 141300197728417)) (node (lf 136904835670185) (lf 6051252706886319079432) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 5838675991) (lf 963877533110681628) (lf 7305757420083579682852) (lf 5838675991)) (node (lf 11879702671) (lf 8412471989217083588638) (lf 11879702671) (lf 11879702671)) (node (lf 61579094270030) (lf 693632411363393550) (lf 61579094270030) (lf 61579094270030)) (node (lf 70926084186161) (lf 7305550241306580729868) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 88521223397517) (lf 878307492936286266) (lf 103361475641404) (lf 88521223397517)) (node (lf 1515671) (lf 9371954888128416448552) (lf 1515671) (lf 1515671)) (node (lf 123709890928797) (lf 891811143516471332) (lf 123709890928797) (lf 123709890928797)) (node (lf 141303956283625) (lf 76973196574732) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10805813401) (lf 5829873772398985314328) (lf 10805813401) (lf 10805813401)) (node (lf 4575080794194715181084) (lf 8855301945472603127860) (lf 4575080794194715181084) (lf 4575080794194715181084)) (node (lf 15772475619) (lf 135805524607056) (lf 15772475619) (lf 15772475619)) (node (lf 1148555360443547838) (lf 8560181040999756775438) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 2952896522) (lf 3408215) (lf 8191147090228696973344) (lf 2952896522)) (node (lf 8560118005452542083208) (lf 6641611578635998052380) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 47284235067398) (lf 135802974158899) (lf 47284235067398) (lf 47284235067398)) (node (lf 68727060930661) (lf 738665113061720072) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 270361) (lf 878297596123529256) (lf 8191345250811324891172) (lf 270361)) (node (lf 4132358929828213522472) (lf 9150593953745941037086) (lf 4132358929828213522472) (lf 4132358929828213522472)) (node (lf 134155184283858) (lf 1112510063769780238) (lf 134155184283858) (lf 134155184283858)) (node (lf 140753663492272) (lf 693631315811188748) (lf 140753663492272) (lf 140753663492272))) (node (node (lf 18144022454287) (lf 1116999922857476160) (lf 1153030364848586822) (lf 18144022454287)) (node (lf 4362543145) (lf 8412526040109193527340) (lf 4362543145) (lf 4362543145)) (node (lf 69825364418591) (lf 96762392371248) (lf 69825364418591) (lf 69825364418591)) (node (lf 17114816731) (lf 5903651735997144842254) (lf 17114816731) (lf 17114816731))) (node (node (lf 15235063971) (lf 8264852997332330070040) (lf 15235063971) (lf 15235063971)) (node (lf 139100905971885) (lf 1080973874214862906) (lf 139100905971885) (lf 139100905971885)) (node (lf 1099008067021611234) (lf 1153057309192093790) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 70926889525313) (lf 8707863079980758712334) (lf 70926889525313) (lf 70926889525313))))) (node (node (node (node (lf 1335431) (lf 141304224751809) (lf 8560027925209495666714) (lf 1335431)) (node (lf 125906229436549) (lf 7084387477402337886232) (lf 125906229436549) (lf 125906229436549)) (node (lf 12953575599) (lf 9372062987713613070400) (lf 12953575599) (lf 12953575599)) (node (lf 57731273498665) (lf 8117197971152999383048) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 10805698697) (lf 3416479) (lf 999887084515360800) (lf 10805698697)) (node (lf 59927477723149) (lf 9298023790048298139676) (lf 59927477723149) (lf 59927477723149)) (node (lf 1925325) (lf 1112518859460280328) (lf 1925325) (lf 1925325)) (node (lf 9298240007368016167116) (lf 8560181037701221892104) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 120409073901723) (lf 116561320181804) (lf 8191246178216592326704) (lf 120409073901723)) (node (lf 16174686377) (lf 7084360464600666636328) (lf 16174686377) (lf 16174686377)) (node (lf 6241869907) (lf 990890334647713818) (lf 6241869907) (lf 6241869907)) (node (lf 8389599349) (lf 8707601870102859120652) (lf 8389599349) (lf 8389599349))) (node (node (lf 122606218043535) (lf 1008923977362178134) (lf 122053173428304) (lf 122606218043535)) (node (lf 12819341499) (lf 8855446056262632734764) (lf 12819341499) (lf 12819341499)) (node (lf 6510338081) (lf 1112510066856788028) (lf 6510338081) (lf 6510338081)) (node (lf 139105067049149) (lf 6936714440123032567822) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 10134560903) (lf 3490077) (lf 990876586591518746) (lf 10134560903)) (node (lf 1384489) (lf 9298194924635115274264) (lf 1384489) (lf 1384489)) (node (lf 96718788228421268288241696) (lf 1117024662405972080) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 136904835915977) (lf 9445372551661757775880) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 14161207443) (lf 1008913529116033048) (lf 9445777888822361391136) (lf 14161207443)) (node (lf 130304007577741) (lf 9150611967044938924060) (lf 130304007577741) (lf 130304007577741)) (node (lf 5436465167) (lf 76973800554508) (lf 5436465167) (lf 5436465167)) (node (lf 62129856946257) (lf 8707863076682223829000) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 51131384569883) (lf 878304193998700596) (lf 9445732861622180626480) (lf 51131384569883)) (node (lf 103916265447589) (lf 9371810772940340330536) (lf 103916265447589) (lf 103916265447589)) (node (lf 68725718605853) (lf 990890335050367008) (lf 68725718605853) (lf 68725718605853)) (node (lf 991351) (lf 846753703142064140) (lf 991351) (lf 991351))) (node (node (lf 288248520107065368) (lf 1135032463510175844) (lf 8707908159957497610334) (lf 288248520107065368)) (node (lf 68723570860061) (lf 1080973873409556526) (lf 68723570860061) (lf 68723570860061)) (node (lf 141302345490593) (lf 1153057307581481030) (lf 141302345490593) (lf 141302345490593)) (node (lf 9445872510601273245884) (lf 9445525677347623534606) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 11342520453) (lf 3522871) (lf 6936714450018637217824) (lf 11342520453)) (node (lf 101716705222821) (lf 8264898035527627112476) (lf 101716705222821) (lf 101716705222821)) (node (lf 141300197630113) (lf 9372081019704308629600) (lf 141300197630113) (lf 141300197630113)) (node (lf 9150666052579047833768) (lf 720650712538939400) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 10671562903) (lf 1116999920441557020) (lf 8707709969688055742500) (lf 10671562903)) (node (lf 855780697969049742) (lf 8264916051025648255006) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 61579094270030) (lf 806234502782550030) (lf 61579094270030) (lf 61579094270030)) (node (lf 62129454063665) (lf 8559928838321111941132) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 121506572230797) (lf 1035935129162006586) (lf 8707854098070271393852) (lf 121506572230797)) (node (lf 1466519) (lf 8855473075661373751336) (lf 1466519) (lf 1466519)) (node (lf 9298167940976811344076) (lf 135800692539428) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 9445854497302812360888) (lf 8707854071681992327180) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 15100813469) (lf 6862891440528599253016) (lf 15100813469) (lf 15100813469)) (node (lf 139101174472891) (lf 1035937877538422836) (lf 139101174472891) (lf 139101174472891)) (node (lf 7315726437) (lf 140749501890640) (lf 7315726437) (lf 7315726437)) (node (lf 70927023841377) (lf 990869989521752078) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 11611119757) (lf 3539301) (lf 9445525687243228184608) (lf 11611119757)) (node (lf 15772115119) (lf 6862999529118679597084) (lf 15772115119) (lf 15772115119)) (node (lf 8486430125394151096454) (lf 806229004821676040) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 558507933760831588) (lf 8117360100739585015816) (lf 558507933760831588) (lf 558507933760831588))) (node (node (lf 88520954929289) (lf 109964250382376) (lf 8560289139485441769508) (lf 88520954929289)) (node (lf 504438345926279208) (lf 6641602578033813061672) (lf 504438345926279208) (lf 504438345926279208)) (node (lf 103367511432038389123694614) (lf 1112518859862933518) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 111830139851395718072385586) (lf 6936696424625011425292) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 52229017165839) (lf 117661167542358) (lf 9445723866517553774662) (lf 52229017165839)) (node (lf 8120639529) (lf 7084387488397454164012) (lf 8120639529) (lf 8120639529)) (node (lf 123710025162911) (lf 990890336124108848) (lf 123710025162911) (lf 123710025162911)) (node (lf 2072701) (lf 693632413309550606) (lf 2072701) (lf 2072701))) (node (node (lf 24741763391523) (lf 6641584554839210524696) (lf 24741763391523) (lf 24741763391523)) (node (lf 9298023808194401697964) (lf 9298167921729048674362) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 1099008067021611172) (lf 135805256188008) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 70926620958785) (lf 9445777878926756741134) (lf 70926620958785) (lf 70926620958785))))) (node (node (node (node (lf 1597603) (lf 141303956250849) (lf 8191147086930162090010) (lf 1597603)) (node (lf 8412526037914533249156) (lf 9297996766251510611992) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12819325087) (lf 136353670561912) (lf 12819325087) (lf 12819325087)) (node (lf 66528037642341) (lf 630578722004631560) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 11879424137) (lf 3408255) (lf 1153009474127659040) (lf 11879424137)) (node (lf 15906250925) (lf 1080973872201596956) (lf 15906250925) (lf 15906250925)) (node (lf 1794243) (lf 1153057303420731400) (lf 1794243) (lf 1794243)) (node (lf 9298226494919463764140) (lf 990866690986868744) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 981886983818403986) (lf 1080971124496269356) (lf 1044931877553176624) (lf 981886983818403986)) (node (lf 434227) (lf 9297969753449839362088) (lf 434227) (lf 434227)) (node (lf 14967087323) (lf 738678303241830432) (lf 14967087323) (lf 14967087323)) (node (lf 8389566517) (lf 792710505600253964) (lf 8389566517) (lf 8389566517))) (node (node (lf 8191210140627843104918) (lf 1117010368419266646) (lf 1153049056546455632) (lf 8191210140627843104918)) (node (lf 16845856923) (lf 8486529189186280128556) (lf 16845856923) (lf 16845856923)) (node (lf 6510321745) (lf 103361475477555) (lf 6510321745) (lf 6510321745)) (node (lf 141304224653533) (lf 8560027918612425900046) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 11208351879) (lf 3408169) (lf 84669777969178) (lf 11208351879)) (node (lf 57728185999397) (lf 6641539521041959993372) (lf 57728185999397) (lf 57728185999397)) (node (lf 106115691323553) (lf 1080987070099226720) (lf 106115691323553) (lf 106115691323553)) (node (lf 132506789388489) (lf 7305604282303086018568) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 3557007385) (lf 1116999920173121560) (lf 7305703376888051138596) (lf 3557007385)) (node (lf 130304812884109) (lf 9150666010240467468316) (lf 130304812884109) (lf 130304812884109)) (node (lf 7449862223) (lf 999897532962947084) (lf 7449862223) (lf 7449862223)) (node (lf 62129856913457) (lf 1044909887723470856) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 33537319477261) (lf 963877534721294388) (lf 9445795912016963928112) (lf 33537319477261)) (node (lf 1098981675520925874) (lf 1035937876733116456) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 558499136593936412) (lf 1062947929088426016) (lf 558499136593936412) (lf 558499136593936412)) (node (lf 2040055) (lf 8560181039900245147660) (lf 2040055) (lf 2040055))) (node (node (lf 432380750814478360) (lf 1135033563021803622) (lf 1153043558988365918) (lf 432380750814478360)) (node (lf 35738221912093) (lf 9372026949020989390894) (lf 35738221912093) (lf 35738221912093)) (node (lf 1153045214564941984) (lf 135804450734160) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 115457138711704186634616894) (lf 8191201123528620867598) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 13490266249) (lf 3473723) (lf 8191093047033168429088) (lf 13490266249)) (node (lf 128105521160357) (lf 9297915703657241051164) (lf 128105521160357) (lf 128105521160357)) (node (lf 9445602264933595480224) (lf 9372026978707803340900) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 15906726115) (lf 8707583853505326350344) (lf 15906726115) (lf 15906726115))) (node (node (lf 14429642899) (lf 878307491057238046) (lf 891802893555384356) (lf 14429642899)) (node (lf 62125695688749) (lf 8412526032412612132894) (lf 62125695688749) (lf 62125695688749)) (node (lf 14698602707) (lf 846754799298174990) (lf 14698602707) (lf 14698602707)) (node (lf 111225898279995991730552880) (lf 5903651734897633214476) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 121508719763613) (lf 1144021520219095098) (lf 1044938475025793084) (lf 121508719763613)) (node (lf 1368215) (lf 9298275998224501112872) (lf 1368215) (lf 1368215)) (node (lf 9298154428528259072156) (lf 90167335870500) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 2056315) (lf 8707863078881247084556) (lf 2056315) (lf 2056315))) (node (node (lf 123708011454617) (lf 7895909108658213191704) (lf 123708011454617) (lf 123708011454617)) (node (lf 139100906021021) (lf 9298167918430513791028) (lf 139100906021021) (lf 139100906021021)) (node (lf 107598678076773038304280612) (lf 1044956067815817308) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 70927023808577) (lf 78072708202510) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 351297264616030214) (lf 3375473) (lf 8191201133424225517600) (lf 351297264616030214)) (node (lf 128655344107682) (lf 8486313007608072929308) (lf 128655344107682) (lf 128655344107682)) (node (lf 15570903238) (lf 806234502379896840) (lf 15570903238) (lf 15570903238)) (node (lf 558507933760782380) (lf 9445525674049088651272) (lf 558507933760782380) (lf 558507933760782380))) (node (node (lf 101165808427158) (lf 1026927928699289640) (lf 1044925280886259748) (lf 101165808427158)) (node (lf 11879702697) (lf 8264916056523206393896) (lf 11879702697) (lf 11879702697)) (node (lf 1108007568553951382) (lf 720660606197432346) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2007251) (lf 8191075021639542636556) (lf 2007251) (lf 2007251))) (node (node (lf 86441664369572614550798358) (lf 131954818703472) (lf 1044943972583931974) (lf 86441664369572614550798358)) (node (lf 12416622745) (lf 9371783753541599313964) (lf 12416622745) (lf 12416622745)) (node (lf 140202699579599) (lf 999897535378866224) (lf 140202699579599) (lf 140202699579599)) (node (lf 68726792364093) (lf 6051252710184853962766) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 55528894308389) (lf 900814493674995736) (lf 55528894308389) (lf 55528894308389)) (node (lf 9298023808193998979228) (lf 1008916280579457088) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 108203214782563847118798886) (lf 129754385465452) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 141304359002361) (lf 6051252716781923729434) (lf 141304359002361) (lf 141304359002361)))))) (node (node (node (node (node (lf 286739) (lf 141304358969569) (lf 8560009910810986151962) (lf 286739)) (node (lf 450388552992489509) (lf 7084360455804573614104) (lf 450388552992489509) (lf 450388552992489509)) (node (lf 4228341807) (lf 9150593972437638709312) (lf 4228341807) (lf 4228341807)) (node (lf 1108013067185963174) (lf 5682227753418909384712) (lf 1108013067185963174) (lf 1108013067185963174))) (node (node (lf 11745353871) (lf 3408249) (lf 891800692518862880) (lf 11745353871)) (node (lf 59926672416805) (lf 8264979100320919928860) (lf 59926672416805) (lf 59926672416805)) (node (lf 876623) (lf 74772159815688) (lf 876623) (lf 876623)) (node (lf 139104396091621) (lf 8560136001704948105224) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 32437673631771) (lf 1135014319756378152) (lf 8117414165925346115632) (lf 32437673631771)) (node (lf 106114751766697) (lf 6641611585233067819048) (lf 106114751766697) (lf 106114751766697)) (node (lf 8120885273) (lf 846761396367941658) (lf 8120885273) (lf 8120885273)) (node (lf 2056403) (lf 6493992581253686394892) (lf 2056403) (lf 2056403))) (node (node (lf 122606352326811) (lf 123159530987616) (lf 999920069864292432) (lf 122606352326811)) (node (lf 12416524441) (lf 116561655726124) (lf 12416524441) (lf 12416524441)) (node (lf 1843297) (lf 96764405637168) (lf 1843297) (lf 1843297)) (node (lf 114852565098911132447113276) (lf 8117288046444081840142) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 90169349832837) (lf 9482770506747171700928) (lf 846761397710192666) (lf 90169349832837)) (node (lf 6912548903) (lf 1080973871933161496) (lf 6912548903) (lf 6912548903)) (node (lf 1581121) (lf 1117015866312949856) (lf 1581121) (lf 1581121)) (node (lf 540493534982864936) (lf 6493893499862860808200) (lf 540493534982864936) (lf 540493534982864936))) (node (node (lf 96767761825932) (lf 878294296514854936) (lf 9445723845626832846880) (lf 96767761825932)) (node (lf 15906349229) (lf 1135023664799907868) (lf 15906349229) (lf 15906349229)) (node (lf 14832738445) (lf 806234502648332300) (lf 14832738445) (lf 14832738445)) (node (lf 69826572574767) (lf 1152996279988125704) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 33537319477275) (lf 878307492130979886) (lf 8560280138883256778800) (lf 33537319477275)) (node (lf 1532083) (lf 9297996775047603634216) (lf 1532083) (lf 1532083)) (node (lf 16846151899) (lf 846764694902824992) (lf 16846151899) (lf 16846151899)) (node (lf 16712114357) (lf 792710507613519884) (lf 16712114357) (lf 16712114357))) (node (node (lf 35736342749213) (lf 1080987068958376032) (lf 8707863122861712195676) (lf 35736342749213)) (node (lf 35738222026781) (lf 9372062976718496792620) (lf 35738222026781) (lf 35738222026781)) (node (lf 70925010313249) (lf 990900775847247923) (lf 70925010313249) (lf 70925010313249)) (node (lf 139104664395965) (lf 7305703364793423233038) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 21991843241990) (lf 3522863) (lf 990876587799576602) (lf 21991843241990)) (node (lf 89464347826477860678582280) (lf 9150296715071022415900) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 141300197728441) (lf 9150621006130030886998) (lf 141300197728441) (lf 141300197728441)) (node (lf 136905372803273) (lf 8707556831907562078216) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 3489890328) (lf 878307490923020316) (lf 8707655926492527198244) (lf 3489890328)) (node (lf 11142328850567662002214) (lf 9372080982320913285148) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 14966972559) (lf 135799082172428) (lf 14966972559) (lf 14966972559)) (node (lf 62129722695761) (lf 5903597691702104670220) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 6241624093) (lf 1116999922052169780) (lf 990895278289190972) (lf 6241624093)) (node (lf 1515699) (lf 8855446054063609479208) (lf 1515699) (lf 1515699)) (node (lf 123709890977949) (lf 846766893926080548) (lf 123709890977949) (lf 123709890977949)) (node (lf 8658034793) (lf 999876089399083020) (lf 8658034793) (lf 8658034793))) (node (node (lf 12953329823) (lf 1135043458626453624) (lf 12953329823) (lf 12953329823)) (node (lf 68723570810909) (lf 9297996781644673400884) (lf 68723570810909) (lf 68723570810909)) (node (lf 15504023779) (lf 127555362160720) (lf 15504023779) (lf 15504023779)) (node (lf 1153061709118619838) (lf 891790796914212878) (lf 1153061709118619838) (lf 1153061709118619838)))) (node (node (node (lf 221195) (lf 3440961) (lf 7305703374689027883040) (lf 221195)) (node (lf 6789194545579406164104) (lf 954857689471877148) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1859779) (lf 9372081032898448162936) (lf 1859779) (lf 1859779)) (node (lf 1941613) (lf 8191093033839028895752) (lf 1941613) (lf 1941613))) (node (node (lf 1253401) (lf 1135014319085289502) (lf 1062939679261327396) (lf 1253401)) (node (lf 62125695672361) (lf 8265105202209998159902) (lf 62125695672361) (lf 62125695672361)) (node (lf 14765695186) (lf 135799216144398) (lf 14765695186) (lf 14765695186)) (node (lf 140753663525096) (lf 8117261023746805940236) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 990895282651873420) (lf 1026927930309902400) (lf 1044943972181082182) (lf 990895282651873420)) (node (lf 4362543157) (lf 6862999537914772619308) (lf 4362543157) (lf 4362543157)) (node (lf 53332690001951) (lf 846775148047990832) (lf 53332690001951) (lf 53332690001951)) (node (lf 16980599019) (lf 9445777877827245113356) (lf 16980599019) (lf 16980599019))) (node (node (lf 6644080675) (lf 6346391613663047041048) (lf 6644080675) (lf 6644080675)) (node (lf 139101174472877) (lf 8265006138411358617658) (lf 139101174472877) (lf 139101174472877)) (node (lf 130307766132901) (lf 1153057309057876060) (lf 130307766132901) (lf 130307766132901)) (node (lf 70926889590881) (lf 990869990729809934) (lf 70926889590881) (lf 70926889590881))))) (node (node (node (node (lf 1335429) (lf 141304358772929) (lf 6936714446720102334490) (lf 1335429)) (node (lf 125906229469349) (lf 9150395792063801491480) (lf 125906229469349) (lf 125906229469349)) (node (lf 8523341871) (lf 9298239982621621616704) (lf 8523341871) (lf 8523341871)) (node (lf 1908841) (lf 6936606350433440595976) (lf 1908841) (lf 1908841))) (node (node (lf 9597722761) (lf 3539321) (lf 891800694532128800) (lf 9597722761)) (node (lf 33538124849165) (lf 8265006121918684200988) (lf 33538124849165) (lf 33538124849165)) (node (lf 1695949) (lf 990890333439754248) (lf 1695949) (lf 1695949)) (node (lf 139104127590605) (lf 891787498379329544) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 3320675158540593283082) (lf 878304193461829676) (lf 9445579739234849751088) (lf 3320675158540593283082)) (node (lf 16174686381) (lf 8264925063722461151272) (lf 16174686381) (lf 16174686381)) (node (lf 8053850136) (lf 98416626106394) (lf 8053850136) (lf 8053850136)) (node (lf 1728691) (lf 8117306059743079727116) (lf 1728691) (lf 1728691))) (node (node (lf 87421577519247) (lf 136353670520952) (lf 1153042459476590672) (lf 87421577519247)) (node (lf 1531963) (lf 1117002670294368300) (lf 1531963) (lf 1531963)) (node (lf 53332690051105) (lf 891816085010481203) (lf 53332690051105) (lf 53332690051105)) (node (lf 141304224768189) (lf 720654013087088654) (lf 141304224768189) (lf 141304224768189)))) (node (node (node (lf 1543626759) (lf 9482761497348356702400) (lf 846761399723458586) (lf 1543626759)) (node (lf 15503515811) (lf 8486511163792654336024) (lf 15503515811) (lf 15503515811)) (node (lf 70922862469153) (lf 1117018065336205412) (lf 70922862469153) (lf 70922862469153)) (node (lf 136905372803303) (lf 8190993954647226564616) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 188435) (lf 109964250251288) (lf 9445732852826087604256) (lf 188435)) (node (lf 130304007577765) (lf 9150593952646429409308) (lf 130304007577765) (lf 130304007577765)) (node (lf 5436465223) (lf 891811141905858572) (lf 5436465223) (lf 5436465223)) (node (lf 1974385) (lf 990866692194926600) (lf 1974385) (lf 1974385))) (node (node (lf 6241361947) (lf 1080971124630487086) (lf 8560289146082511536176) (lf 6241361947)) (node (lf 4094074917) (lf 8265006128515753967656) (lf 4094074917) (lf 4094074917)) (node (lf 1810525) (lf 98417028759584) (lf 1810525) (lf 1810525)) (node (lf 16443547861) (lf 8191201122429109239820) (lf 16443547861) (lf 16443547861))) (node (node (lf 53330676293663) (lf 1035953271707844708) (lf 9445777921807710224476) (lf 53330676293663)) (node (lf 68723570860085) (lf 8855301942174068244526) (lf 68723570860085) (lf 68723570860085)) (node (lf 70925010214945) (lf 1112516664597741638) (lf 70925010214945) (lf 70925010214945)) (node (lf 9445872513900345000124) (lf 8560081961807954444302) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 10268778631) (lf 3473717) (lf 1044919783328120858) (lf 10268778631)) (node (lf 128104447402149) (lf 6862945485923151052828) (lf 128104447402149) (lf 128104447402149)) (node (lf 106115288670369) (lf 9372026976508780085344) (lf 106115288670369) (lf 106115288670369)) (node (lf 9150666052579048063176) (lf 6493974564656153624584) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 2080563207) (lf 1008913529384468508) (lf 846766895268331556) (lf 2080563207)) (node (lf 97318524477583) (lf 9297915704756752678942) (lf 97318524477583) (lf 97318524477583)) (node (lf 6443114574) (lf 720654009127665678) (lf 6443114574) (lf 6443114574)) (node (lf 62129722499121) (lf 639588118269378572) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 103914654638235) (lf 109964250529850) (lf 1153024867290447932) (lf 103914654638235)) (node (lf 2023609) (lf 8486529186987256873000) (lf 2023609) (lf 2023609)) (node (lf 139103322218701) (lf 90165322604580) (lf 139103322218701) (lf 139103322218701)) (node (lf 141303956283577) (lf 1152998479011381260) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 106113677893785) (lf 6198808653873847435288) (lf 106113677893785) (lf 106113677893785)) (node (lf 106115557187765) (lf 9298023803242437673012) (lf 106115557187765) (lf 106115557187765)) (node (lf 15504007331) (lf 7382630451) (lf 15504007331) (lf 15504007331)) (node (lf 2105473) (lf 8707754993589701623822) (lf 2105473) (lf 2105473)))) (node (node (node (lf 24191134965770) (lf 3514795) (lf 8560081971703559094304) (lf 24191134965770)) (node (lf 8560118009301034107016) (lf 7084333436405832597532) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 56080328089606) (lf 16576544819) (lf 56080328089606) (lf 56080328089606)) (node (lf 62129722662957) (lf 9445471630853560107016) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 204809) (lf 878300894658461736) (lf 8560280132286187012132) (lf 204809)) (node (lf 504430099387744296) (lf 9371954882630858309662) (lf 504430099387744296) (lf 504430099387744296)) (node (lf 16376365269) (lf 999877188910473230) (lf 16376365269) (lf 16376365269)) (node (lf 1153054011597586608) (lf 9445426597056309575692) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 52229017165851) (lf 1135014321366990912) (lf 8191345269503022563398) (lf 52229017165851)) (node (lf 4362543129) (lf 8855247897879028072492) (lf 4362543129) (lf 4362543129)) (node (lf 4649011904371877396558) (lf 98418102501424) (lf 4649011904371877396558) (lf 4649011904371877396558)) (node (lf 17114816699) (lf 6051225688587089690638) (lf 17114816699) (lf 17114816699))) (node (node (lf 1368227) (lf 8855148807692109463576) (lf 1368227) (lf 1368227)) (node (lf 139100905971869) (lf 8486511182484352008250) (lf 139100905971869) (lf 139100905971869)) (node (lf 1062977070778040484) (lf 1062977062656868403) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 70926889394241) (lf 999877189984567310) (lf 70926889394241) (lf 70926889394241))))) (node (node (node (node (lf 1597575) (lf 141304224686305) (lf 6936768489915630878746) (lf 1597575)) (node (lf 6641602578041397330052) (lf 8264979098121896673304) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12953575583) (lf 9372081002112122585152) (lf 12953575583) (lf 12953575583)) (node (lf 66528037642343) (lf 8190984947447971807240) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 11879440521) (lf 3539325) (lf 1044923081460154400) (lf 11879440521)) (node (lf 11879686309) (lf 9371810766343270563868) (lf 11879686309) (lf 11879686309)) (node (lf 1695939) (lf 74774173081608) (lf 1695939) (lf 1695939)) (node (lf 9298240007368016167084) (lf 8707754990291166740488) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 837756402579759250) (lf 1008913530458210348) (lf 891809490625151024) (lf 837756402579759250)) (node (lf 16174817457) (lf 8264952085320225423400) (lf 16174817457) (lf 16174817457)) (node (lf 8255152219) (lf 999883785980239898) (lf 8255152219) (lf 8255152219)) (node (lf 8121131109) (lf 738667312084975628) (lf 8121131109) (lf 8121131109))) (node (node (lf 122608365592719) (lf 1026938375871692886) (lf 1153043558988234832) (lf 122608365592719)) (node (lf 12685107355) (lf 9150593961442522431532) (lf 12685107355) (lf 12685107355)) (node (lf 70925010329681) (lf 999902477677985843) (lf 70925010329681) (lf 70925010329681)) (node (lf 141304224719085) (lf 738668409583337486) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 11208302727) (lf 3440927) (lf 999883785980477466) (lf 11208302727)) (node (lf 57727649128487) (lf 9372026936926361485336) (lf 57727649128487) (lf 57727649128487)) (node (lf 96718788228421268019740704) (lf 1135039060915486832) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 136904835915945) (lf 5903651732698609958920) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 14161240211) (lf 1026927927625547800) (lf 1062937480372518944) (lf 14161240211)) (node (lf 103915460010125) (lf 8855473069064303984668) (lf 103915460010125) (lf 103915460010125)) (node (lf 6375989319) (lf 135799081926668) (lf 6375989319) (lf 6375989319)) (node (lf 62129856946225) (lf 999873891449683976) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 2214830093) (lf 878307492533633076) (lf 8707908134668730171440) (lf 2214830093)) (node (lf 134702859460773) (lf 116561655693352) (lf 134702859460773) (lf 134702859460773)) (node (lf 68725987057693) (lf 999887084515123232) (lf 68725987057693) (lf 68725987057693)) (node (lf 1040503) (lf 9445579719443640451084) (lf 1040503) (lf 1040503))) (node (node (lf 432363708182921240) (lf 1144039662764933220) (lf 1044957166723465310) (lf 432363708182921240)) (node (lf 35738221977645) (lf 1117002670428586030) (lf 35738221977645) (lf 35738221977645)) (node (lf 141302345474209) (lf 120952453726259) (lf 141302345474209) (lf 141302345474209)) (node (lf 2089087) (lf 7305757407988951777294) (lf 2089087) (lf 2089087)))) (node (node (node (lf 13490004101) (lf 3359035) (lf 7305649331493499338784) (lf 13490004101)) (node (lf 97318121808009) (lf 8486258964412544385052) (lf 97318121808009) (lf 97318121808009)) (node (lf 7121298999747529801888) (lf 8855473108646722584676) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 9150666052578913616040) (lf 8117288043145546956808) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 10268893319) (lf 1135014318951071772) (lf 891802891542118436) (lf 10268893319)) (node (lf 1450033) (lf 8412490003615593103390) (lf 1450033) (lf 1450033)) (node (lf 7516979281) (lf 792711603165724686) (lf 7516979281) (lf 7516979281)) (node (lf 70926083956785) (lf 8707502790911056789516) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 121508719730843) (lf 1080971125435793466) (lf 990895279497248828) (lf 121508719730843)) (node (lf 1564839) (lf 9150620980841263448104) (lf 1564839) (lf 1564839)) (node (lf 8265136760400524181660) (lf 990882084149420068) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 1153058410315284664) (lf 990868891218182156) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 123708011454621) (lf 7084252369413516525592) (lf 123708011454621) (lf 123708011454621)) (node (lf 103916399665309) (lf 1080973873812209716) (lf 103916399665309) (lf 103916399665309)) (node (lf 59930430971941) (lf 140754065293392) (lf 59930430971941) (lf 59930430971941)) (node (lf 70927023841345) (lf 999877188910710798) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 918828892453707908) (lf 3359079) (lf 7305757417884556427296) (lf 918828892453707908)) (node (lf 102266259734690) (lf 7084360458003596869660) (lf 102266259734690) (lf 102266259734690)) (node (lf 8486466154191170060422) (lf 693629117391912968) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 504463088763568172) (lf 8560081958509419560968) (lf 504463088763568172) (lf 504463088763568172))) (node (node (lf 101715631349897) (lf 116561320149032) (lf 8707863092075386617892) (lf 101715631349897)) (node (lf 11879702701) (lf 6862963506918730334248) (lf 11879702701) (lf 11879702701)) (node (lf 122609976631495) (lf 78072707964942) (lf 122609976631495) (lf 122609976631495)) (node (lf 2023669) (lf 7305631306099873546252) (lf 2023669) (lf 2023669))) (node (node (lf 52231030448159) (lf 123158725681248) (lf 8707863110767084290118) (lf 52231030448159)) (node (lf 8120639513) (lf 8264979109117012951084) (lf 8120639513) (lf 8120639513)) (node (lf 123710025097375) (lf 990888683031461936) (lf 123710025097375) (lf 123710025097375)) (node (lf 70926889492573) (lf 8117261024846317568014) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 29140078338083) (lf 6862945483724127797272) (lf 29140078338083) (lf 29140078338083)) (node (lf 9298023808194401697948) (lf 9371954898024021098554) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1892455) (lf 1153049059969204328) (lf 1892455) (lf 1892455)) (node (lf 70926084087873) (lf 1062927584767868942) (lf 70926084087873) (lf 70926084087873))))) (node (node (node (node (lf 873787397950718084) (lf 141303956250817) (lf 8560081968405024210970) (lf 873787397950718084)) (node (lf 8412526040113556504708) (lf 9298023787849274884120) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 17114325179) (lf 139652205445246) (lf 17114325179) (lf 17114325179)) (node (lf 62129454227497) (lf 9445363544462503018504) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 11879587981) (lf 3441023) (lf 8191345248612301635616) (lf 11879587981)) (node (lf 12684992677) (lf 1117002669220626460) (lf 12684992677) (lf 12684992677)) (node (lf 1925315) (lf 806222408020246540) (lf 1925315) (lf 1925315)) (node (lf 9298240007367613317292) (lf 999873890375827464) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 981886983952621714) (lf 1116999921515298860) (lf 1062946276331094064) (lf 981886983952621714)) (node (lf 483379) (lf 9371756729744811786280) (lf 483379) (lf 483379)) (node (lf 14832853203) (lf 806234503990509600) (lf 14832853203) (lf 14832853203)) (node (lf 7852564533) (lf 8117360102938608271372) (lf 7852564533) (lf 7852564533))) (node (node (lf 8191210140627843104910) (lf 1135024766928781398) (lf 129749754937424) (lf 8191210140627843104910)) (node (lf 9224227824150620029082) (lf 8855464070661142249516) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8657838173) (lf 103366106398780) (lf 8657838173) (lf 8657838173)) (node (lf 141304224653501) (lf 8707601871202370748430) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 13355835527) (lf 3424553) (lf 1153006175592775706) (lf 13355835527)) (node (lf 57727112224777) (lf 7084261378811794538524) (lf 57727112224777) (lf 57727112224777)) (node (lf 141300197744817) (lf 1117015867118256224) (lf 141300197744817) (lf 141300197744817)) (node (lf 132506789388457) (lf 693629114774667272) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 28589181566994) (lf 1135014318682636312) (lf 792723699739787300) (lf 28589181566994)) (node (lf 8707709976289488437388) (lf 9298239962830412316700) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6375989263) (lf 1044933529236733964) (lf 6375989263) (lf 6375989263)) (node (lf 70926084202577) (lf 9445777875628221857800) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 51129505521677) (lf 1008913530995081268) (lf 1153018270220927024) (lf 51129505521677)) (node (lf 1098979476296319140) (lf 1080973873006903336) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 68175962783772) (lf 1112518861070893088) (lf 68175962783772) (lf 68175962783772)) (node (lf 2089207) (lf 8707754992490189996044) (lf 2089207) (lf 2089207))) (node (node (lf 10805829789) (lf 1144040762276560998) (lf 1062977062791118952) (lf 10805829789)) (node (lf 68723839311917) (lf 9372062977818008420398) (lf 68723839311917) (lf 68723839311917)) (node (lf 140752589668512) (lf 122052099571763) (lf 140752589668512) (lf 140752589668512)) (node (lf 115457138711701987074490430) (lf 8560136005003482988558) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 110512261243017) (lf 3506491) (lf 8560027928508030550048) (lf 110512261243017)) (node (lf 128104447385737) (lf 9371702679952213475356) (lf 128104447385737) (lf 128104447385737)) (node (lf 9445602264933327044768) (lf 9150666050922397696102) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 16846266603) (lf 720650714552205320) (lf 16846266603) (lf 16846266603))) (node (node (lf 10671546503) (lf 109964250300446) (lf 9445624768634053771300) (lf 10671546503)) (node (lf 35737416622121) (lf 8486313008707584557086) (lf 35737416622121) (lf 35737416622121)) (node (lf 14430134419) (lf 846775145766289422) (lf 14430134419) (lf 14430134419)) (node (lf 141303419347177) (lf 6051225687487578062860) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 121508719730829) (lf 109964250579008) (lf 1062952873535307836) (lf 121508719730829)) (node (lf 2023591) (lf 9372062974519473537064) (lf 2023591) (lf 2023591)) (node (lf 9298167940976408625308) (lf 98417297440804) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 8523849851) (lf 999876090472939532) (lf 8523849851) (lf 8523849851))) (node (node (lf 15101075617) (lf 8264843990133075312664) (lf 15101075617) (lf 15101075617)) (node (lf 106115557138605) (lf 9371954894725486215220) (lf 106115557138605) (lf 106115557138605)) (node (lf 130307766132963) (lf 1112516666074136668) (lf 130307766132963) (lf 130307766132963)) (node (lf 70927023743073) (lf 1152999578523009038) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 351306060709052422) (lf 3457393) (lf 8560136014899087638560) (lf 351306060709052422)) (node (lf 128655344124066) (lf 8855247889082935050268) (lf 128655344124066) (lf 128655344124066)) (node (lf 13490503816) (lf 806241099449761800) (lf 13490503816) (lf 13490503816)) (node (lf 132507057873125) (lf 7305757404690416893960) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 101165338640520) (lf 1035935127954047016) (lf 9445777891021384646692) (lf 101165338640520)) (node (lf 132503030849705) (lf 8412490009113151242280) (lf 132503030849705) (lf 132503030849705)) (node (lf 1108003719927611542) (lf 806232304564568090) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2007219) (lf 8560009903114404757516) (lf 2007219) (lf 2007219))) (node (node (lf 86441664369572614550765582) (lf 136352865214584) (lf 9445777909713082318918) (lf 86441664369572614550765582)) (node (lf 16711622837) (lf 8265006130714777223212) (lf 16711622837) (lf 16711622837)) (node (lf 9371954918371161194702) (lf 1112511165563125808) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 114852675792889672658419804) (lf 6493974567954688507918) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 55528894341157) (lf 954857689203441688) (lf 55528894341157) (lf 55528894341157)) (node (lf 4362592315) (lf 1080973874617516096) (lf 4362592315) (lf 4362592315)) (node (lf 108203214755541699262988326) (lf 135805524623468) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 141304359002353) (lf 6493974574551758274586) (lf 141304359002353) (lf 141304359002353)))))) (node (node (node (node (node (lf 18692905713670) (lf 141304358969537) (lf 8707583863400931000346) (lf 18692905713670)) (node (lf 125905424130211) (lf 900818891721572376) (lf 125905424130211) (lf 125905424130211)) (node (lf 4228341791) (lf 9298167925027583557696) (lf 4228341791) (lf 4228341791)) (node (lf 9076843046387410583718) (lf 5903588682303826657288) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 13892837519) (lf 3424633) (lf 8117459193125526880288) (lf 13892837519)) (node (lf 33538393350157) (lf 9150422815860589019164) (lf 33538393350157) (lf 33538393350157)) (node (lf 647179) (lf 98415418146824) (lf 647179) (lf 647179)) (node (lf 132507057823917) (lf 8707709954294892953608) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 50031738724379) (lf 1144021519011135528) (lf 8191201142220318539824) (lf 50031738724379)) (node (lf 11879686313) (lf 6862972514117985091624) (lf 11879686313) (lf 11879686313)) (node (lf 8120967193) (lf 846775146571595802) (lf 8120967193) (lf 8120967193)) (node (lf 2056371) (lf 6936714439023520940044) (lf 2056371) (lf 2056371))) (node (node (lf 122606352326807) (lf 125358554243172) (lf 1044956066809086032) (lf 122606352326807)) (node (lf 16711622825) (lf 963880282963492908) (lf 16711622825) (lf 16711622825)) (node (lf 6510338141) (lf 98418102747184) (lf 6510338141) (lf 6510338141)) (node (lf 114852675792886373586534460) (lf 8191075022739054264334) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 1105927) (lf 9482770506747171569856) (lf 8117414153830718210074) (lf 1105927)) (node (lf 6912598055) (lf 1008922874964869144) (lf 6912598055) (lf 6912598055)) (node (lf 35738221944865) (lf 1135030264822464608) (lf 35738221944865) (lf 35738221944865)) (node (lf 132506789404901) (lf 6936615357632695353352) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 96767761825928) (lf 878296495538143256) (lf 8560289137286418513952) (lf 96767761825928)) (node (lf 15906218125) (lf 8265105201110486532124) (lf 15906218125) (lf 15906218125)) (node (lf 15906480269) (lf 806241099718197260) (lf 15906480269) (lf 15906480269)) (node (lf 69826438291503) (lf 8191345235418162102280) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 51129505521691) (lf 109964250431534) (lf 8707854091473201627184) (lf 51129505521691)) (node (lf 1466531) (lf 9371783751342576058408) (lf 1466531) (lf 1466531)) (node (lf 14967070875) (lf 846775146974248992) (lf 14967070875) (lf 14967070875)) (node (lf 16980549861) (lf 9445525676248111906828) (lf 16980549861) (lf 16980549861))) (node (node (lf 53328528793629) (lf 1117015865977405536) (lf 999920070938050652) (lf 53328528793629)) (node (lf 68723839311931) (lf 9372080991117006307372) (lf 68723839311931) (lf 68723839311931)) (node (lf 8657838161) (lf 990900781685899334) (lf 8657838161) (lf 8657838161)) (node (lf 139104127525053) (lf 792711605111881742) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 1610686470) (lf 3375413) (lf 9445723842328297963546) (lf 1610686470)) (node (lf 89464347826477860678565896) (lf 9371657643955939688476) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 106115557105825) (lf 9150621011627589025888) (lf 106115557105825) (lf 106115557105825)) (node (lf 136905372803241) (lf 693629116787933192) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1237015) (lf 109964250284060) (lf 792723701753053220) (lf 1237015)) (node (lf 11879702695) (lf 900812295054360606) (lf 11879702695) (lf 11879702695)) (node (lf 122059683840142) (lf 1153019920293822476) (lf 122059683840142) (lf 122059683840142)) (node (lf 62129722695729) (lf 6051171644292049518604) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 51131384569869) (lf 1135014320561684532) (lf 999902477678149692) (lf 51131384569869)) (node (lf 1564857) (lf 9150593959243499175976) (lf 1564857) (lf 1564857)) (node (lf 139103053766813) (lf 846775147242684452) (lf 139103053766813) (lf 139103053766813)) (node (lf 8121032761) (lf 1044912086343876620) (lf 8121032761) (lf 8121032761))) (node (node (lf 15100813471) (lf 1144050657881211000) (lf 15100813471) (lf 15100813471)) (node (lf 68723570745373) (lf 900825490670485556) (lf 68723570745373) (lf 68723570745373)) (node (lf 15772459235) (lf 135805256138832) (lf 15772459235) (lf 15772459235)) (node (lf 9445881521099733975230) (lf 8117459183229922230286) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1155085) (lf 3522881) (lf 792721500716531744) (lf 1155085)) (node (lf 8560118009301034123428) (lf 8855211860285916020764) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1630279) (lf 135800021213210) (lf 1630279) (lf 1630279)) (node (lf 62129722712109) (lf 8560027915313891016712) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 204823) (lf 1144021518340046878) (lf 90167336108068) (lf 204823)) (node (lf 62126769446957) (lf 8486511167091189219358) (lf 62126769446957) (lf 62126769446957)) (node (lf 134155184283858) (lf 990869989521514510) (lf 134155184283858) (lf 134155184283858)) (node (lf 132506990739632) (lf 8191048000041778364428) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 990895282853224588) (lf 1035935129564659776) (lf 1062958370958999622) (lf 990895282853224588)) (node (lf 3825639465) (lf 7084360466799689891884) (lf 3825639465) (lf 3825639465)) (node (lf 69825498701855) (lf 891809487940640816) (lf 69825498701855) (lf 69825498701855)) (node (lf 16980598971) (lf 1062926485256241164) (lf 16980598971) (lf 16980598971))) (node (node (lf 11208532131) (lf 6641539518842936737816) (lf 11208532131) (lf 11208532131)) (node (lf 139101174472861) (lf 8855301948771138011194) (lf 139101174472861) (lf 139101174472861)) (node (lf 134705812644005) (lf 1062971565098647603) (lf 134705812644005) (lf 134705812644005)) (node (lf 70926889590849) (lf 9445723835731228196878) (lf 70926889590849) (lf 70926889590849))))) (node (node (node (node (lf 1597573) (lf 141304224751857) (lf 738675006653104154) (lf 1597573)) (node (lf 125905424130181) (lf 9297969744653746339864) (lf 125905424130181) (lf 125905424130181)) (node (lf 8523341855) (lf 9372026958916594040896) (lf 8523341855) (lf 8523341855)) (node (lf 62129454243941) (lf 7305541231908302716936) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 10805698701) (lf 3375485) (lf 9445624766435030515744) (lf 10805698701)) (node (lf 59927477723173) (lf 8412580074508629049372) (lf 59927477723173) (lf 59927477723173)) (node (lf 1679555) (lf 1112510063367127048) (lf 1679555) (lf 1679555)) (node (lf 139104127590573) (lf 8117459179931387346952) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 102815008792731) (lf 878307491996762156) (lf 891809488611885104) (lf 102815008792731)) (node (lf 12953460905) (lf 9297942731852075089960) (lf 12953460905) (lf 12953460905)) (node (lf 1794139) (lf 135800021450778) (lf 1794139) (lf 1794139)) (node (lf 9224480056518695862450) (lf 8191093036038052151308) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 105014032031887) (lf 138552693776508) (lf 1044957166320730192) (lf 105014032031887)) (node (lf 11585104751533025091634) (lf 1144024268058640428) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 6510338129) (lf 990895278289027123) (lf 6510338129) (lf 6510338129)) (node (lf 139105067180253) (lf 9445453619753585475598) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 4764852231) (lf 3547567) (lf 891797393983979546) (lf 4764852231)) (node (lf 15503581351) (lf 9150593950447406153752) (lf 15503581351) (lf 15503581351)) (node (lf 96716463925156082222497824) (lf 1080990367828803686) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 132506789404873) (lf 8707502788712033533960) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 221203) (lf 116561320017944) (lf 8707908125872637149216) (lf 221203)) (node (lf 103915728511117) (lf 9298167905236374257692) (lf 103915728511117) (lf 103915728511117)) (node (lf 6376005711) (lf 76971183071244) (lf 6376005711) (lf 6376005711)) (node (lf 62129856946281) (lf 9445723832432693313544) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 33537051025421) (lf 1116999921649516590) (lf 8707863098672456384560) (lf 33537051025421)) (node (lf 7852171301) (lf 9150449844055423057960) (lf 7852171301) (lf 7852171301)) (node (lf 68725987057755) (lf 135800424103968) (lf 68725987057755) (lf 68725987057755)) (node (lf 16443547829) (lf 8560136003903971360780) (lf 16443547829) (lf 16443547829))) (node (node (lf 35736342732825) (lf 1080989267981631588) (lf 1062970465721352284) (lf 35736342732825)) (node (lf 33539064438813) (lf 116561655742510) (lf 33539064438813) (lf 33539064438813)) (node (lf 141302345490653) (lf 135802974486598) (lf 141302345490653) (lf 141302345490653)) (node (lf 9445872513899808129212) (lf 8707655914397899292686) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 13490004103) (lf 3359031) (lf 1062934181837635610) (lf 13490004103)) (node (lf 128104984289447) (lf 7084306414808068325404) (lf 128104984289447) (lf 128104984289447)) (node (lf 141300197695665) (lf 9298276029010826690656) (lf 141300197695665) (lf 141300197695665)) (node (lf 9150666052579048063144) (lf 6936696422425988169736) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 5838725143) (lf 1026927927893983260) (lf 8117414159328276348964) (lf 5838725143)) (node (lf 11745419407) (lf 6641602572536254922782) (lf 11745419407) (lf 11745419407)) (node (lf 7516856398) (lf 806232303759261710) (lf 7516856398) (lf 7516856398)) (node (lf 70926084153425) (lf 8117206980551277395980) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 121506840682651) (lf 963877535123947578) (lf 8191345264005464424508) (lf 121506840682651)) (node (lf 1564851) (lf 8855464068462118993960) (lf 1564851) (lf 1564851)) (node (lf 139103322218653) (lf 98417297195044) (lf 139103322218653) (lf 139103322218653)) (node (lf 141303956185273) (lf 8191345237617185357836) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 123705863938201) (lf 6346382606463792283672) (lf 123705863938201) (lf 123705863938201)) (node (lf 106115557187757) (lf 9371810779537410097204) (lf 106115557187757) (lf 106115557187757)) (node (lf 8634112179769926238370) (lf 12013387856) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 70927023841401) (lf 891790798927478798) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 24191134965770) (lf 3391845) (lf 8707655924293503942688) (lf 24191134965770)) (node (lf 12550791341) (lf 954858788983521308) (lf 12550791341) (lf 12550791341)) (node (lf 8486466157489772093634) (lf 806221308240166920) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 68727060930605) (lf 6936768480020026228744) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 466969) (lf 878304193193394216) (lf 8707854084876131860516) (lf 466969)) (node (lf 504438345926295596) (lf 9372026940224896368670) (lf 504438345926295596) (lf 504438345926295596)) (node (lf 1761367) (lf 1044913185855266830) (lf 1761367) (lf 1761367)) (node (lf 1007733) (lf 6051252709085342334988) (lf 1007733) (lf 1007733))) (node (node (lf 18144022421519) (lf 1144021520621748288) (lf 8707854103567829532742) (lf 18144022421519)) (node (lf 8120705081) (lf 9297969755648862617644) (lf 8120705081) (lf 8120705081)) (node (lf 4649011904371877330974) (lf 135801497845808) (lf 4649011904371877330974) (lf 4649011904371877330974)) (node (lf 16846119099) (lf 6493947546356924235790) (lf 16846119099) (lf 16846119099))) (node (node (lf 1859747) (lf 9150296712871999160344) (lf 1859747) (lf 1859747)) (node (lf 139100905906333) (lf 8855446063959214129210) (lf 139100905906333) (lf 139100905906333)) (node (lf 1099005867797004452) (lf 1062977063395098728) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 70926621089889) (lf 8707908115977032499214) (lf 70926621089889) (lf 70926621089889))))) (node (node (node (node (lf 1335443) (lf 141304224686273) (lf 792718202181648410) (lf 1335443)) (node (lf 8412526040113757855906) (lf 8486340027006813945880) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 17114341567) (lf 123159531028576) (lf 17114341567) (lf 17114341567)) (node (lf 62129454243881) (lf 8559919828922833928200) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 11879587983) (lf 3359103) (lf 1062937480238071840) (lf 11879587983)) (node (lf 12685025453) (lf 963880281889751068) (lf 12685025453) (lf 12685025453)) (node (lf 1794255) (lf 135798813736968) (lf 1794255) (lf 1794255)) (node (lf 8855504637150434525356) (lf 891787500392595464) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 981871590655615122) (lf 1026927928967725100) (lf 990888681219424304) (lf 981871590655615122)) (node (lf 8855301943827497320616) (lf 8486313014205142695976) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 6241869851) (lf 1044919782925033498) (lf 6241869851) (lf 6241869851)) (node (lf 8121131061) (lf 6936768482219049484300) (lf 8121131061) (lf 8121131061))) (node (node (lf 7010483411371519295630) (lf 1035945575126450262) (lf 1062977062656868432) (lf 7010483411371519295630)) (node (lf 16845873339) (lf 9298167914032467279916) (lf 16845873339) (lf 16845873339)) (node (lf 53332689952801) (lf 1044938474622779443) (lf 53332689952801) (lf 53332689952801)) (node (lf 141304224719069) (lf 8117306060842591354894) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 13355786375) (lf 3490079) (lf 1044919782925271066) (lf 13355786375)) (node (lf 26940786647049) (lf 9372062965723380514840) (lf 26940786647049) (lf 26940786647049)) (node (lf 106115691421873) (lf 1144046260170244208) (lf 106115691421873) (lf 106115691421873)) (node (lf 128108608430249) (lf 6493947543058389352456) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 945853788618670227) (lf 1035935126880305176) (lf 9445795903220870905888) (lf 945853788618670227)) (node (lf 130304812884133) (lf 9150620974244193681436) (lf 130304812884133) (lf 130304812884133)) (node (lf 7449731143) (lf 990890333708189708) (lf 7449731143) (lf 7449731143)) (node (lf 70926084202601) (lf 9445732839631948070920) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 4093911069) (lf 109964250480692) (lf 1044931877956026416) (lf 4093911069)) (node (lf 846777897163571364) (lf 1008916278968844328) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 68176164135002) (lf 1044923081459916832) (lf 68176164135002) (lf 68176164135002)) (node (lf 974951) (lf 891789697402585100) (lf 974951) (lf 974951))) (node (node (lf 432380750814494748) (lf 1080990367493259366) (lf 9445777922907221852254) (lf 432380750814494748)) (node (lf 35738221977629) (lf 8486511175887282241582) (lf 35738221977629) (lf 35738221977629)) (node (lf 140752589668572) (lf 120958292295760) (lf 140752589668572) (lf 140752589668572)) (node (lf 70927023726687) (lf 846754800640425998) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 11342651529) (lf 3391803) (lf 738678305187987488) (lf 11342651529)) (node (lf 128104984289445) (lf 8855193845887406506012) (lf 128104984289445) (lf 128104984289445)) (node (lf 9445602264933595545776) (lf 9150621013826612281444) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1925227) (lf 8191075019440519381000) (lf 1925227) (lf 1925227))) (node (node (lf 14429659287) (lf 1144021518205829148) (lf 8117459195324550135844) (lf 14429659287)) (node (lf 26941189365801) (lf 8855211861385427648542) (lf 26941189365801) (lf 26941189365801)) (node (lf 14430150867) (lf 806241099852414990) (lf 14430150867) (lf 14430150867)) (node (lf 111225898279995991999184976) (lf 639588120282644492) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 103914654638221) (lf 1116999922454822970) (lf 8707863105269526151228) (lf 103914654638221)) (node (lf 1564823) (lf 9150666016837537234984) (lf 1564823) (lf 1564823)) (node (lf 9298167940976811344028) (lf 999889283538378788) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 1121531563521933496) (lf 9445723834631716569100) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 12953329817) (lf 900805697581842456) (lf 12953329817) (lf 12953329817)) (node (lf 139100906021045) (lf 1080980470881976372) (lf 139100906021045) (lf 139100906021045)) (node (lf 7047258149) (lf 999920075568562268) (lf 7047258149) (lf 7047258149)) (node (lf 70927023808625) (lf 1044913185855504398) (lf 70927023808625) (lf 70927023808625)))) (node (node (node (lf 1171471) (lf 3408231) (lf 846764696245076000) (lf 1171471)) (node (lf 128654538801314) (lf 900818891990007836) (lf 128654538801314) (lf 128654538801314)) (node (lf 8486466157489704943750) (lf 806232303356608520) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 558507933760831532) (lf 8707655911099364409352) (lf 558507933760831532) (lf 558507933760831532))) (node (node (lf 828750302635278472) (lf 963877533915988008) (lf 999889284612472868) (lf 828750302635278472)) (node (lf 132503030849709) (lf 7084324435803647606824) (lf 132503030849709) (lf 132503030849709)) (node (lf 122609976533143) (lf 98415821045774) (lf 122609976533143) (lf 122609976533143)) (node (lf 2056437) (lf 720652911562194956) (lf 2056437) (lf 2056437))) (node (node (lf 34636696870927) (lf 125357748936804) (lf 999907976310145094) (lf 34636696870927)) (node (lf 12953526453) (lf 8855274919476792344620) (lf 12953526453) (lf 12953526453)) (node (lf 140202833862815) (lf 1112510066051481648) (lf 140202833862815) (lf 140202833862815)) (node (lf 70926889492541) (lf 8707556835206096961550) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 29140078370853) (lf 900812294651707416) (lf 29140078370853) (lf 29140078370853)) (node (lf 9298023808194401632412) (lf 9150620990736868098106) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 61029942616135) (lf 1153057309863182440) (lf 61029942616135) (lf 61029942616135)) (node (lf 4759827492747350900800) (lf 9445795893325266255886) (lf 4759827492747350900800) (lf 4759827492747350900800))))) (node (node (node (node (lf 9463472261) (lf 141303956119745) (lf 8707655920994969059354) (lf 9463472261)) (node (lf 8412526040113757855876) (lf 116561655562264) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 12819226783) (lf 1080981571735781462) (lf 12819226783) (lf 12819226783)) (node (lf 66527500738601) (lf 5682236760618164142088) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 11879587977) (lf 3473791) (lf 8560280130087163756576) (lf 11879587977)) (node (lf 11611185293) (lf 1144024266984898588) (lf 11611185293) (lf 11611185293)) (node (lf 1925339) (lf 806229005090111500) (lf 1925339) (lf 1925339)) (node (lf 62129856929839) (lf 1044909887320621064) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1286173) (lf 1135014320024813612) (lf 96764405874736) (lf 1286173)) (node (lf 417827) (lf 7084387486198430908456) (lf 417827) (lf 417827)) (node (lf 16846135515) (lf 1112479278651703328) (lf 16846135515) (lf 16846135515)) (node (lf 16980582645) (lf 8191147079233580695564) (lf 16980582645) (lf 16980582645))) (node (node (lf 8191210140627843072142) (lf 1144031966183538774) (lf 1153051255569743952) (lf 8191210140627843072142)) (node (lf 1548349) (lf 9150611975841031946284) (lf 1548349) (lf 1548349)) (node (lf 6510321697) (lf 108857020432435) (lf 6510321697) (lf 6510321697)) (node (lf 141304224522429) (lf 738668411596603406) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 13355901063) (lf 3457321) (lf 8191345245313766752282) (lf 13355901063)) (node (lf 57727649128457) (lf 8264852999531353325596) (lf 57727649128457) (lf 57727649128457)) (node (lf 141300197744801) (lf 1135030265627770976) (lf 141300197744801) (lf 141300197744801)) (node (lf 136904835899593) (lf 8117261021547782684680) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1879244818) (lf 1144021517937393688) (lf 8117360116132747804708) (lf 1879244818)) (node (lf 1433647) (lf 9372026939125384740892) (lf 1433647) (lf 1433647)) (node (lf 7449731087) (lf 1062947927746248716) (lf 7449731087) (lf 7449731087)) (node (lf 70926084202545) (lf 1062924286232985608) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 51131384602653) (lf 1026927929504596020) (lf 891816085681651772) (lf 51131384602653)) (node (lf 1098981675319574692) (lf 1117002670025932840) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 68176164134940) (lf 87968312614944) (lf 68176164134940) (lf 68176164134940)) (node (lf 2023655) (lf 891789699415851020) (lf 2023655) (lf 2023655))) (node (node (lf 106113677910173) (lf 1117024662070427760) (lf 9445795942803289505896) (lf 106113677910173)) (node (lf 68723839311901) (lf 7084387492795500675124) (lf 68723839311901) (lf 68723839311901)) (node (lf 140752589652128) (lf 122057803939920) (lf 140752589652128) (lf 140752589652128)) (node (lf 141304358985951) (lf 8707709957593427836942) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 7379454317793297612932) (lf 3522875) (lf 8707601881097975398432) (lf 7379454317793297612932)) (node (lf 128105521225897) (lf 6641602571436743295004) (lf 128105521225897) (lf 128105521225897)) (node (lf 9445602263833815416992) (lf 9298276037806919712880) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1941739) (lf 9445453616455050592264) (lf 1941739) (lf 1941739))) (node (node (lf 14429708439) (lf 1008913529518686238) (lf 990882084149657636) (lf 14429708439)) (node (lf 62125695688745) (lf 9150395795362336374814) (lf 62125695688745) (lf 62125695688745)) (node (lf 14698569875) (lf 1112492471583473678) (lf 14698569875) (lf 14698569875)) (node (lf 132507057856689) (lf 6493947545257412608012) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 846764701413228684) (lf 116561320345664) (lf 1153024867290693692) (lf 846764701413228684)) (node (lf 2023575) (lf 9372080988917983051816) (lf 2023575) (lf 2023575)) (node (lf 1826911) (lf 1153019921904435236) (lf 1826911) (lf 1826911)) (node (lf 8389615675) (lf 9445732841830971326476) (lf 8389615675) (lf 8389615675))) (node (node (lf 8265006124671624773784) (lf 8412417942723020161048) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 106115557138589) (lf 9150620987438333214772) (lf 106115557138589) (lf 106115557138589)) (node (lf 128108474425509) (lf 120953661784115) (lf 128108474425509) (lf 128108474425509)) (node (lf 70927023743041) (lf 8191345238716696985614) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 351306061715726346) (lf 3482023) (lf 8707709967489032486944) (lf 351306061715726346)) (node (lf 1417261) (lf 9150395794262824747036) (lf 1417261) (lf 1417261)) (node (lf 127556839325832) (lf 1112485874110955528) (lf 127556839325832) (lf 127556839325832)) (node (lf 139104396091627) (lf 846751502105542664) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 828750302635278472) (lf 1080971124227833896) (lf 1062939679395774500) (lf 828750302635278472)) (node (lf 12953460911) (lf 9150359772062875484200) (lf 12953460911) (lf 12953460911)) (node (lf 9076798001593970114710) (lf 738675004706947098) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023635) (lf 8707583855704349605900) (lf 2023635) (lf 2023635))) (node (node (lf 88521357615255) (lf 138551888470140) (lf 1062958371093446726) (lf 88521357615255)) (node (lf 12953526441) (lf 8855301941074556616748) (lf 12953526441) (lf 12953526441)) (node (lf 8265145767599913156766) (lf 1044931877552939056) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 114852675792889672658419772) (lf 6936696425724523053070) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 450384154677518370) (lf 8412490000317058220056) (lf 450384154677518370) (lf 450384154677518370)) (node (lf 4362592303) (lf 1080980471687282752) (lf 4362592303) (lf 4362592303)) (node (lf 128108608643271) (lf 140746079191091) (lf 128108608643271) (lf 128108608643271)) (node (lf 141304359002337) (lf 6936696432321592819738) (lf 141304359002337) (lf 141304359002337)))))))
set_option maxRecDepth 524288 in
private def p37439 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19da97bc06d096e12b497b919ca5870a1c961530f82a640d2984c4b7095a4262982c4b5095a3d149619092a5ef0a24242867700da12dc25c84ad1fb64c143b9806d25ee4c22986c4b5260d4c2e2e88674a5ef129425b84ad0a36156484c811f02a640ec05784b7095a023497b8ea2a60b4c140365309896a12b4983c4b723254c1625b84ad1e9612dc256828925864262981c59f0a7101b6036913f260312c48a152ff86ae115297ec0ed047e012a97dc0eb017d4be650283ad14254bc6076804aa5d307a410d52c788ca198425050318cc21c3a036d2c70ee601b4818916725e21ddc8b192e922d616bc252851b0ab2054c81780af02b2421408f808d1d1a4bde07480bea0634b1c81884b122fe12c43bd9170a06301b49638773094a40c40ac91632517146c9455031a2c612c425990311f9d49de3a09276a0634b1c3b9806d096240c43bb917ea06312c40468e970a3612948c1908d0b5e156408f815320624bd607492f3815e02fa978d1670ef64582969c427036d121e21f83610e9e20b2036c48725a612c479f814100d9458e8b192ef896212bc8bb52ed830a4b02975c0af01794ba67e284bf22d14b9e1c6827aa5cb149c08c52cd80464b32971c4650e1d4b8614f9232a5bf07a413a52dd884e0bba96dc1e904294b6659283a116354b5e1c08454a5ab162c29d5163a2c612ec8b452d380d63cda968c00b02354b1e963913f258e4b44242867722cd4b2601181e925914b461449166a59f149c08e406d80da121e14482871e7901b6243806ca587121c96152cd853e01d2965c5a909a94b1e25892c7090a19dc8bf52c9853e0852963d143051245fa962c5a709a94b0e09d806ca583149c08b52bf851219da95ec7410e7a160a95dc7410e7a15f295cc1950842022a95bc1e900394ad61a8870b0c094ace1ca81188f331e647c2819120051e660c481851ee91e363c687990e1d4ac6391922ea55f0a74956c1e904311146145806a887f10fc2288360a5570ca4193801ca553166c2d4909ca54f06242bf52a5899a4a8e2418538a5434a84951858f0b3646a2951d2a1231a161c8ca52a18b22169c2ce9184a53f002c94ec4a700e947f625191fca537018494cc13500d14a5e11291c4a52b168c26a52938932127c2bf529181b613ea427c73d083a213a3e3c73d0f8d4a3e3ae87350fa21a943dc528d86460dec19d528b8b62156292ec41708ad484e39d92128eb31cec1c186450eb1225e92e8896a3e31cec8f85289871247c2943c64724fd4a1620b880b08b90e4618e810507214a0e18e8390a503218444cc899112d49fe39d83870ea549f628c8179021149ee1ab845ca4f3074422d52138c96484a93bc4d709f9219e43388691129212e444884a90ab226442a52758c6249ce1158606a4e30d5c07b526f8bba1c3a922c73b070e4912936c73b0c821d4a935c6d50d961afc8ce52698e76491241ac31d080e04143998375019220d2933c73b070e1c7c3238752a4cb0dfc20b831108ad4796120834323ca20e290bc72b067920d60bd8343242e20d2931c1451dc9498639e87630f85497e19183e106ee1cac19d525d9132220a41fc87f107d48f62bb923ca4b72194443c889110d496639387ac867f0c8c19f5257907e21fc445525586460ddc19d52538d0e086a0cec849110906660cc83570339494618686eca49f04b476d524d8e561eb2417c82f10cd492e20b845ca4931cec392837d0ea517ce1a185f3085d21264498848909f1db43e348319062213c1a1524790ca20f6444883c90eb226443a4609845e1822922c71f0ea521f643f887ca4871cbc19e524190c210ba91fc73d08421f2291ec0e306c148ee192873d0eda1c3a19cc32306710cf6191833ca4731d7c1c7c31d071d48de3b187c4a46b197c919c1e904ed03f606b80fca463079c118522f89ae13a23d9c521022d0cde19183368f5f1ecc37b87aea45b293c58983ab163d48ae1b78369162548a63a080d709ae13ea911c73b2445489e39487b0a44b10d4906c3430be7479443045ed8e76483222fc73f045a173430241018bda1be42f940f982020d2c07c445b88be0d1c22d5223870e1c8c3ab5221981231343f88c50a43f0e1407f835b04d5317e6058c5f0faa3182227c72d0bd510f6227843d06c148762e98622a4370d5422b521987061d62420c3431082485e444885088e7118423952158e76484e1c387588df7174c3618c5889db484c1ab87c889cb139437d84ec908721fc42152138e7a13ec38287c284db08ac304426984d20d241365211870e1d5a907c3890eb148361c48756a41708bc2e28604a4131c843a85207850601aa902c6c72407174c33a520186ee11628ffc23d009147f632f84a0a3f70a9c34b51f98a461c3a8fbc2c123dd01ae030806aa3eb08dc8f9c02b009147c638f8754a3df018c03e51ed8bae07fa8f5c38108b947a635a8674a3cf0d0c42391e59132213a8f1c02f00f94776211876323b947860798360a3bf0cac1f851dd8e7a15dc3ff87c6a3b710743b6839ca3b3081c107801ca3af0e040e680faa3ab10040d68434a3a71cf462ec22f0c150b16351822705892d568e98c5d0c3a2d528e9c60f0c262d5a8e8c22b0c09473e30785c10bb547361b2831b03fa0ed419851cb81ae13ea8e4c25f049e0d82622c7370e7231128e3c365074210c28e2c5c10bf5) (ReplayFast.packedGroup 6 0x1a6a8a3c0972206451c9e4920721994f8e99c870f0cba12829e4c46109864f229f0c6970d361e6c37553df896e4dca9eec52b0736046a9edc4bd26d14f6614d8696a7af0df43aa53d5802e08629e9c4bf27a34e848f753cf86fa0cea9e6d3a123c54f268b193c900d54f2e1508218a79309fc32f923503d247f4168827b278f147c290931ca78b0afc9e1c65f053609da9e0c27f00d54efe294870e90ef21dc42b85daa77b128c34993bb8f424cae3c7933926561c3a8a3d13f228e452a9c8c1292721451e25b93830056451c23553b98f2a1c3a9dbc4a30f361a4a9dac7cb10514ece20e876d0f9549be2f1926ea763171430253af8ff61eb29d6c4d709f54ea636f85ee83eb4ea40fa80c2a757452c9c2c4bf27094ea60158006a74f08fc02453a5859648d29d1c51902114786288853881eb03d48f053978a224e5a9d0c2bf24694e7e20c931ca6bf1ca43d652978a3613048fe5163a2c63ca49af808f252d0e76057812d021103763b7839c81b30d8406c80dd00394e760b4807aa7371cb427546698cd214f29ccc02901da01129cbc5870a714e5601b801ca72702dc00e5391815e04229afd1631e524d7c9c7c08f1f6d4de60329378a6bf4d7c8a5538d8bb219d29c5c65926f14e2603193878cb2122a9afd1631e52026473f935f270b00a48fb5383a28a4e060a18068a6ff10cc4288862a6fb0afc9ae537b8cee122429d53798a2e122a9bbc14300dd4dd628b810b815e042a9b9c5f708d94dc61198048a6df0b1c1b0536d805201ea9b5c029008d4da601491eea6cf219c3c05365898600f40455163a2c601aa9b1c02f26994bbe16091e2a56f05e444892b5800201ea355c65905821aaa94bcfb7097e452a93ec02f08d5471e01b8461256d471608f8068a2c74524145935e912712b42674835834620d2448c06524f9222639b929690ff1cc427444ed8e7a13b23a4c737238917f639b85fc8bf71cdc2fd44f38e7213ca399c7330e911eee39a87ba8f7b1cd43de47b98e6a1ee2086c0650219042e032810a82130194084407f80c601fa198c31b066101e603180788103018c040407b80c601ea436c3fd238d01be030806e90d3458c25692ee90bf21a442f484590d221121a1c889068520ce436883290e321fc43846f391261bca437c8931121215e449886e90a3224c42b434390a20d0a8f1c4b900c6478a944c73b25111d6640e8758a51f103494752738e7e49ca93ac73f24e94a4626e9290a46f1cf491b526d870e49b2304c73f0c1149964059264a4570dcc915520f8e76483a904c73b2411486639d9218a4231cec908520b8e7e482a136c73f04d911de230847688df118423747c38e7a1f0a3e5c73d0f951f1639e87c489c3118c27047578e761d5a3a9c73b0ea51d4639d87508f931cf43e440b7865202da3aac73b0ea90cee191833a8c0f1cfc3034c5d8e7e3172305c73f0c15180e39f8602a39b1c748e651d18e7e4742302c73f0c0911d6230847488e3118423845cf88ca173a8e5c741239513e63a084f889ff1d0427f44fb8e8213ea380c7012569499e4079266a46b0a8491a4c458e6631129afd103012e4d7a9b0c061025201ba9afd103013e4d6a138c01704e2046a9aec29524654d6e7db8e7f26b300a499f5357852a08629aac5e726a94ce628f9338a56f008495b535587361c3a9a9c5c900394d4624684970aa948c61669230a69f0a5410b514789de13c48a392a7898a146c2d892a6a69b13c4235407d805e018c023804900f601f423580cb0816479611191e4a6970a4403553498ece09ea9a2c03326894d1e2d384ca80d301840345345806a0d829a1c6590d554796024804706e247929a0c14f0f654cfe0768046a67b1654268533b8ef614ea10fc25b06c1085e10f800d042d06360c68360a6731474387533780060112969c59325a54c3629081530f660464005801100ea09bc0455163a61a458a131c26306c14cd619680c290a70d0c4348852a6670dfc22a53318caa194c2e2860aa65f1d2c416532d8042097410f4fff9ffe3bcc77081271e553ffe7ff8123027a409a7ffd07902623ffa6c8cd911b260d82995c46309414ca601592c2a64f09f48edc32523b54c964b1896f0fb225aa81fc28900d53b9e81f8f4f02663b9a81fc12f028e40fa991c28700d54c861688360a637105498d819e873b0c9420d839ca63f4c7c09d8125027e3b9298fd31f028e04cc76d531f9df204bc801531d864a0e7298dc34b08a913f63a084fca6331dcc33b52c381e2011a036c06d096e12b48a5806d096e12e425692c31fb54c5e14f931383d209ea961d2c3011e4c4a97bc28925ed4c4e989806ca62b05040a28f42a62712b425b919d051201ac7a5530989ae1c3a961c06d096e12b4961914a910308fc8f946f391021bca961c06d096e12b48ce92c300da12dc2568289090a4bdc8c5530780260862982c01304294bde3bd8676906f21b441b52c380da4bdc96185852612109c9838137097212b47ec9305011a3a82983c06d261204dc03692f7260e0b5422d9309084e12dc2569312a60f01b498392f6a6234b348705307895a12d42d79306a60b03c40dd52c3a60a16bc2569311258612b425b93050b5e4c4421382d508b604dc989d1a10dd21ddc548854f18194c1625a84ad1e8a46441459304a5874b0c7a45311890a425c84d82890eee)) (q (ReplayFast.packedGroup 6 0x1332a7ac017043553ce25c927ca9e31b048e154ef82f24db2a76c14129d70a3403754e18a921ca43d454dd8aee531e21187c8a3d30c54052845b0b7e30c6252815d00e92dce27e91e909f50ebe1dd83c1075e2efa530ca6116ca297c1d08a6296cb29841d283ab16cd2cee6188b3f0c2a2cea530ca6116ca0edc5b9532f864a0c8ca704b79a9ba531a5b7c797265d21e60ad83f6908b21145c08b6f07422de2422c84516e60eb45b34845874e0ee45b240d5908a21e2068c0d501a20072a74c4af2921539e25991eea9cb12cc9b454e382b61e7c2ab54e182b6112c3cf83f4a9bf08e45a754dd8516434aa6dc6c5099d4ade25e92b6a9b3177499c54d78da6133aa6ac029005e383aa69c0db003953460f480210435533e398833ca1a7434c884828d2189434e143828321a5531ea638f3105023c4aa66c7970e5a155a03cc02900f1532e3918756984b14142818c2480e301c415e80210145020601784b9010153262c784d3895e134aa63c28b050a0a2478354438e2e510a55ac6191569531642a888e9863188430b8c30a98702bc99a54c1893e124403a94bf801a09eaa5ec12f00dd52ee28e84e8a973050403454b78c661d5aa5ad34500bd30b6a5a8c2d1856187c6194c2d8c3a188461654b5967a2cfc30d8b38a9671b4c44954b18cb212c424554af8d9a1342a56c14d291d52ae0b4857ea93f527c87154a38a22162429c549fa946527aa54c77b0a7d505609c9414a94f145c0939302a93f527ca4290eca94b528c871549fa1c6527ca51c4b121f55286149806aa93f128c87c90e3099e438c35990fa8abb00bc23645578aae12442ae549d8f6e15baa4dc527030a15faa4cd37501860eb429e54978ef614f21cec5170739525615394938cbe09ea8f2c02926d201ec02480470816032416b91e4a923163c266548f89261244a46c3952917046ca44c01704f5521e015846aa90b166c2665483826201a2a40c0e902424bca923c36b248d51fe1ca811aa8fb08943098242a8f7085410c86392491484637b87548d3b192c90846958d2a124c34e5479845e1812923c245248e10d2206c40d0f7151de2ea8674a8eb07541ef8458a8e71d743dc54718ffa108491b546f8faa51b620184328dff100421946f58dea1bfc2744c2998522cfc59d8611167130a6a36861f0c3230a2a36cc310c2630b2a35d20328d3121426754678d9a224aa32c4b3099d1f1e3b187c6a5ab144496a546389621ae42675461852a07a424f85210a3e48cc13d82c92639517e1558074a8bb108c3e5545b8b42516635e84caa5271264949857d08461f12a2bc83f1099508612094210bb5515624f8696a8a714842aa542190ae20ea9f9c52102354c0628b8538a2971cec32747658d3a1a5c3b293f2a29304a4034514788d6140c05f513f8f3616d42ac849f0d25440e07680bea19b12cc26650778b461332812c79b0aa53ede2568893005611b430b91f29e5312b49804e7fa28e41dc7948fb7227e3ca48128e7f003e3edc08f8075054e452404d9103259a433413f9421229550c62d78558a3d3130423951458a4e067a812cfb7228e41dc7949025227f129409c9144a04b50c489f84c308c23edc8a3907702724514090902528a6148479484a10cae008c86691fd2292452c04885d922060a148f45453a27e11848a390771f6e04848128139228a148479494310986128432b811f00ea024413f9103259a0a9c8669149229617648f4513fa27e50c479480912206514c8fa90cca8a73ca47db811f259951263979448a8a308dca27c1ff00060122a26c767263950a62929428a89700bc25c807aa893084419c5447858201faa1ec25d04353ede794943d011a3edca1e914720ee511c88192fb000247dc8a5544781363ca28fbc4bf23ed51163ba85a50a7d510e1b48732a88302bc97d543f850a5082a1ed14720ee39fca1dc0e9286f50dc05f54398ab2155439487650e1d50de0008046a74702bc9d154358eda50ce20e87c4a8633edc0149147258641daa17c86f0efd50b61cd8770a85700ac9ef54298cc61282a13c16b26d950960149408a8470a6403a54218bb2098aa0fc4a30d2d098e32c91e884a30944131541d8dc21a62a0dc51b23f9506625d848aa82f04f403453cb83d24f2a990c2cf2641064e0c9819506c150562c691e0a827000405f53a382da4e8a01dc45f08ed00e601c803b06c106360c7818ca823130ca07c46123f9503628b816b02113ca68a390771e5204d40348f28a81701041b05409897a05cc03d54078cbe0a6c36f8696a80b00bc25c816b00f54d5e0f49356a80708f48f9540181e24daa9ffc27704f608a420c82d2a7f7129c9fd53ab846e4e629c7c277001a01d28a3d14727564e3a9fec4a70572008c03a53fb854e01d29d5d147013a440c04c93ab1cfd4fe60578129017d4fde30084748b9f07bc2e753d78e4a4f5a9f8c4f108d1458e25e817900fd451e8a3809322c54fb62da855888d312dc2fb8468a2c73ca49f69103240e43348b18f29228e00849f853f58cba4fce32d870ea7c3128c9f053f180d609fc32f93efa46a07a413d841905a60d2411493e6a7db027c8a353eb8e5e0cfa9b9c4bf005e4dca448c0af025222429f4c1ef0bdd4f9e10a82190bd20cea9f2c6e127071e6c34c535b802e02ac10a832b0181451e7948e7f26b6451c9c153c98e56) (q (ReplayFast.packedGroup 6 0x47ca96559da2924a5c6c6cd151b194a5e0318321063e56726dec4b3295536562608461283534569c08dbd1a2a12cca7b8d3119f6133403484a30a42161408f81410ab21e9c6924d159b7a12cc9c0809f2922133403485850b4e047c0a08d151b2a3a2c6c7851b0f36128c2ac4d15a7023454b0984a32c2934566888d1509464a5ab0ac7a70a421562b09d3811ae2197c15295232c23481c6aa53618a42053c2ac52978f4e4a2a6ded3611ad64e046da84612c224a5c6de5611ac2222446855611ac260afcb0856138536197ca97960cac2312f403f81732c1f027c6955361a70236d42309361095613046de8c95058201fc8b181691a164accb06d4b91cfd4d869c08db5283647f46de852126c2458c6855361857e47f491a85211a9a342c1419360ac174a6c6985607a5363482b02c41305a5580e3d395fcac03197c3d3869aab3b00bc003555989461e9ca44c65f0d314f4e64a934780524f4a6ffc395291204526e6c69f23dd0f2614383c89ab71cbc2f54cc18042567264acdcd1ab636146608d3f00c60c8418f80070052027c64a4cc1aab24a6c6604df98b0a13326f8c5a109a1356eaac8cc12c0612cc6ad94d71be1356eb008df90cbe12ccb028d5b0bca1a5c35686dd268e37fab02c4a32c095806aac845119815566aac8dcd09665804b02d4851bbd580608f81591a7e03acb0055599b9a12ccb038d851ab658140148c95003e01d494e84a5013237e46ef8d3f0d9a5562b04c029000d581eb02802901363252b02c06306420c7c0034d5bac0a0a9c6fc829f1ab609fc2ec831f0636080ab02d3c11981580e9038d5a87930c7418d813b084e0f22b00c321063602f2affc02b008d11b6256846cabfb14840aa855aabf712c435c84caabef0614afb55f9852e0e4c1648274abef149c0a68116abeb197c1c98278a8a7197c91a84192a554536010825d03d2179410c4e8b9d1645328afc3890ea9420e2fb86229d17457c84194531e6a027c74555f389665212af8c4b129ed57be2d481b4abdb0b048b155eb803609daaf4c4c10941579e08f95d2abcb12b42664f359e6a45327e1c54309413cd699f80291f863cd4841809728a5572e25785890999507e32f941ea21b12bcae54f35a21a4a6c79a55e389424b8e23192e2a8830484a20515f8b52457c26653a382424e8aaf0c2b90d35577e24184ccabbb03a4aedc139286d457e258915eabb31c8c3a855d78962575635984cea69b00ac9a655d381da50daae7c65f04ed4436ae79083011e02747e18e7f221a574601484b323de012416f84ceab9f50047e180911cfe514e886950122bd044e252945281bb044c06e55cd84fe09daae5c597099957262599076ab8f12f403d54198a225062ae2c6c5112556a625994da833b56a40ce9442a69b12d49a655c38286050474055c18f92213c20b83f6ab7f1d7c3c055bd8e321d7c335877ea63f04a40968f529fff4c7c7ff55bb8e624a32adcc2270d461d22adbc3bd0ce21dfaadac7150c3e56ce1b98732ab171024ac547bda5021ef234ec7230d3956c638986210e6556be1118240ab5b219c3bf55ab8c8e4852ad4c7170661569e1bb95a58e560ce2ad1c813070647c2ad0c54f0b7d567e42a9282ab3b095410c559b8faa56663ae87baab2f22643dc5595a5021bfaac9c78110de2212ac8c79f0ab1563e3b087baab1b0de4397820d0679562e3b085670f75561e3929586ab13105422c558786fa1d5aac2c37d0e4a0ce292ac73124a9560e370879d0d31560641e8240aaff1e9c34c557d8ff647c292ec383100e4972abdc6c109a955e61c080faaaef1c8c2f6422f845e0b4a0c5c7c103161602abac3e308b51fde21487790fed55ce010833304b20852ab8c2ed06d60bbaab7c2a3186155b614092dcaad7057415a556982a601d2ab3c6ad112555962cd84d0aac71484a3f55618f4a1c3a959c52102aa4acaaafc16900f15576199825b0429042e1c6810aaab7050403742f385020bcaa77c4bd29dd0ad601182b4aab3168c26842b5856a01d2aabc78b0e1d55560749516836b03ac0da55538b52132aaa8c63b0201553e392928ca60f0024983554d8026117c239554b80424d5aaa4c4bf23dd551e01b8472aa8b17143014c398f6e1d1461c554384ea005c08d554181ca012aa9fc0b102fe045aa9ec379066d54ee12581e7042954e615b865f2a4554de2f485e10e1d54d62c484d2aa67112c22386eaa8ab1244a2a545b8962516a429c31d080e214a2fec2250b8217f2a98c6d309a954be1ca8278aa5b118c05a8529022e12840b484ab00f549f625c927caa570a8498955298962133a179c42705e5042628b812702114cee09f858d0a224ceaa93c13b00dd52ae2d384cca4fb00bc93e807b09de52aaa92c02923fd548e0f4839504f55486251849f0cfe156a236c02b08d913ee06f84faaa3f179434a551d8c4e482aa8dc13d0a75546629384f5016a1382a8bc2370095502e2208316a7ef1e7434a50258a3616bc812404180824fda01fc03f2815514e0a9945294bf0cb41408a5eaa2b050409a907eaa27146c260857caa234ba415e550f85fe09daa86c41503360d2c22c550b895e13324e8c32d13a154260918068aa0f00f42618470aa0b035c27e550385f609d2a80c4b129ff1b042675271870249c422c54fd896653daa7dc30908b553e625694f78b52) (ReplayFast.packedGroup 6 0xf2418c8cda94d7542466544d9828e01a218cd2072a724a6c68d425b8402096c18c8d6b063f4c8c73f431984b608045358d6284b70c7c12d8201063231e46b58c6d240e35342f285e90bc24e0426c8db50f4e056c99c85590b6a31a2677c52b277d31e618f8c7909461e9c0ad928b18ce12c42578de898f3363c18f4c698cbe1bac34c4c678f4e128c26784cd0d5a1614abf8b77893e156218fc201063e37fc1008de314d701aca8082871b350c7e18f825b040229ac6b58d2b18d254246854a6b8402581c5bb8069023e481c3d384a314d616142ac849f0a3a146c28f957f18ce1ab40918d3496ef1e9c25181550a4215642c28a6b89aa1ab4aac431f84022ddc535831f19f531a690395391a9929ae1008a6b240e54e46aa94171a3529ae6b894171a41096e1008cef1ac6096c9918a6a96db09ec9cf827694d74524682425b840233bc6b1932318f214845358181029e045c00b800b2a7e08046778d6316da01ac63484a306320a0c32f82771a8a1a6c99082190f36096c3754d63a972358a535ccef14d537fe6b58e7f079234aa535c2011bc64c8c5354d35a99234d26f1cd6327a63482269c59709a531e6677820118f133be6928cef1b1f363c9c096129b1f05340c08d318cbe37fa677ccef1a4b128cb004d118922127c34d4cefa702582a5b6c20116da507c63cd38118f12dde5bb94171a423494143814700dd31e69448d8e96ef363c6b883c91a612db634a87a718f208049c086950f3a1e9c18d8d711bc61b545b682831aaa54e467a8d110252538a5b6c31d06362db41eb8b7698f34e046da4201821a080463c8ceeab4f12c4a4254778e8a143263cc201021a51dc63c559d89461e9c2ad54778dbe0804086865f2afe51daacdc00f00360852ac7c333042d55ae24684990d3554ee3978338aa571bdc38185eea29716f42ac4d3f87e6043c1fd47c78f3a1f1a69bc73f229534661bb958899ff1af426742018402025c94d8d2b1a6e518c69f431f863e01a2100cd190dbe4e941658097040233fc68d93d31a8933fe16593a50dbe346404b820129da29ae94d8d248403197c13c952f1bb20e5ca9d85d114d60c5c119820119fd29ae18d844907a60f441e687c50d3229ac251952a99ff346ca848cfeaa771a54a9d879d246d54ee18d86970d2a128c1eb83db14d654ae18f8cfb99f6520c6984a6b950229f43528a6a863f04f40918d1084030c7c18d82009bbf08cc8f94d19812e346469f93d31b35346636f82cb0cbe54bc68c94832afe377aa91c65f04f633d49f454e387b60f5c53e54cf89461e9c0ad928aa96f1c9c2f74cefa972336a63ccc7919de518c670548d81a603eaa3bd38119cd51d6149806ea81b049ca065375a4c257025b2c7192b6d0ebe1d78b64a6c712b483b513f894644fa95cc29128ed19a624486688d571ad435541eb855a07aa0cec3690339062e2d9818aa52f1f8cad8529189724d8a936c293297949561bb9474a29b0a848a64dd9854a57d26e1c60f2b713696010953a9b3f100cacd455d897215726cbc4092b1d17f630985fc9aff0a74a914d798e4652da6b3c5b529c5355e09693749113184c4444d49898a4ae268bc4a52ad534561ef92549a130f84ad34cf58cbe54aa2e7c6610b9d32561bd94ce9917035c93b4c858e824a42640c72124d931e664a8cf498d7126434c44d9894636d2190c5850ab1043626c810d19020a9432f806306420c7c6cb84a30f4e1a643568c9518d6518cb048c8498d751946e144d9821a3204152865f09b231ac25187a70d361a642f286ad192a322c903938518f1322ea328d6a98d7136408693811ae2322c9c28c9489b33204152865f0dbe55fc086938100c60c8418f96091915043664082a50cbe01dc18c8d171a12128c3d3869b18d6043401092352a56471c2f485e1072e0e4c169835d2a7654dc99c83d509b2156a086c10d1a123204152865f0f4e128c34c8d171a2a481c35694651a99319e18c8cff18ce54da635cd090946197c64082a50f4e1a6c68b810d252e345490386990d5a0c646358d492a5617a42f083970e1e4ce423191fd0956367a68acd7f192a518c6b54d099bb2043668b8c81054a197c8a68da509461e9c34c869b0c76189c64a92971a12345401b847309820434160920722c6355a086c321063a35e40bc8519021934566b392071a91342664082a50cbe369425187a70d364a5c2f185dd1a2a0c646358d0926720554a464da599020a948a68d17270258446b84d1799020a9432f959d1b4a128c3d38699192a585468b95092c2e518cb075617813e34dab0ac155072a54bc18083f69b3f133c6cf4dd9a7023762b09d1491a2137666ec8c9528c636d2acecc81054a197c36f8da52aff128cabf4da5813e4e04ace8d311b4a542468a559d99020a9432f9381005e12e48f782bf2a5e344404f94051a6154b619d8216a7a704ec0345289a64635c26cbd38119163764a9293d31aa9345e68594631a2d363612a80210cbe471c0f4952b016a08641cd9536990352e464041eb84c21b7c01085e5042e08640f381eb0d2a1e6c6cb80131b19365e23c860b27ae193a6c6c05f25121952640cc811b2e3254a318e7e990354b46b1959d005232048a4802f1b1956768fb8c94aa5b197c9c08d8f229234142518c6906320a6c36f86970d321c9c2ee878f0e1e5674640802900d2)))) (q (q (ReplayFast.packedGroup 6 0x577488b52f783fe419cb44930283ff4c0c0ff9337212e5a3c97b9092a6f71964a0c52f7a12e4dec84890990cb21ad425d92f719b639fc9689000a6f712949bd960120014efe214909aa6f7425c0328519213212ec9c3533783fe4c0c9bd967d266e5104b31960b201d4cde99b9686a6f746442c993a32072582c21395b6a66f345c99b92d12d154cde68b9337282a040c9df5337abba461205ec005017907feb46930326f603b4b4890570bb20a1411b933703fd5a4607680f92d2240049688e7f0512581c84884e5028a27f403989d8ad2302bc05f812b025a39fc68b9090ad1f59f482b568da6f64c0ca20967d2d1a403caee966321be585c73f568dad125a2c9689686ad17577481956899a2e5a1eb318e7ead0b18ac23b56838cb212dc245567d8bb20a14a28537ba606425c078937b2a2e43929bdd303212e4dec81c95dd2c0e46229bdd441212d4c0e7508e711d461ad4729967d1d36167c981937b0a2e39fc71e815101f21394075813913b159f632c86b529c6398c25292cd02a659f2b40c4f112e54c0e09c9302ab6f03acadb567da88238f2b38c0310151579e20b87c8a7b300c49ec95e72ce259e4b3e84b120e212c4b31944122164b44810567f8d6644c2b3ed6712bce59eea7b95d520e159e6aeb8e78acef16a4b3ac4ef0a1159ce09c853eace3579c837966babe244e2b33c37b2641596e2cd84d4abcf579cb3596212cce540483055e7acd61b34b33965b2a021354af3859b2145579e36684d50b0a133c25784852a02129468b90ab2102146c14486770ee6579c2ac566f890211cab36c23725e159aeb339669aa0242d2b33d65b01d216a4965933f2cc654c436a80010182143402582370339599624992e0acc74cfc09b965cacc31f3c607565d80024beab2dd65b2cb959260329648acbf162472b565daa023972a18c51b2861596eb0e9618acb30a243bd96578cb219da956c023053e4ab29bdc2890ef604fc9bd5619aa023afa43bc5c110ee17ea9ecd61927b2575c79256218d9a5882b0cd3d92a021b34b0c4ce180ca3382b2ad5011c35035e1198218806300c406b808d196900c606b8031011a3c6ab29d441202d00c60468030ac9b4e8c81d564b8d6a538a018d64b01ae00c4b12cf0b2c4750fc7a5403181ae592c0188f4b0d6a589426191c72c4632147a2847708e212ec2fa84792c9a3d1ab11cef719625104771819126ca0afcb148e7f03d2471c16782d1053a02c4b11562581ae3bdc79b965301ae592c7a586b52c4a097477b84c50d6a008401880eb28823b8c0c8852701160afcb148e7f053a0e549ad811cac4b3cdc7a58f4708f61b9c2e99624aca73d14b28c5932c9f13c4284c0eb0a1159362e986b50cb219d431182d70d51592e06b808d1e91035e04680d6ac93145ca5856478cb2538ab22c8b92c8726fcb20c505133158fe32c8cdaac7b0ee40ce563b8bb2587ab1cc0b1003958de92b8732ac6b0d1c07d563386460c9c10d43e984120de41f48336ac6312c4256917eac5f0c8c19386fd0e1617ac10d40d781ae4f62b13c25904960d8206bc0d72c4e3c6425694f71de158b617182d91619589ea339626ac571b34267562985124b72b13c0d72c3a3bd2b12cc2b0bee55146175623aae60d8206bc08d01ae4f665ea8f2281af4f6406b961d0d9a3bbcb10c5d9050a51a433a561f8cb219d2b0ec6cd2595035e04680d6ac271b143599136a7c71b0436991bc81af035c79193d99de23c94974c6b30962554a5f5c6c52595035e06b8bd5aa023d9a06bc6cd2c264f64261803108f211c427a802104ba017c06b84730c1a07c407d838907020dec8e381e925d24f8c10a85d10c4e4d9413f826f18662ff45ea867b17d61f9c1d3819ca7b3584c23c93d8ac37005c10a56138d9a584ca31961989aa16a4780561783224acab0ac5a92a61584e9658efc9bd3130c6f452f5824e4bd2b08ce63287e3a8ab07c5172be94e3e252815d05464e3ab05d2d11cfd582600280c2ac0f1294b00c153259957d6093853881a7034c05887b2aad31294ab454c1885a16640db424d83d2530210fc24d043d570625295b982a614842ad55b7826e06eaa60c395053a09d2968c2a3072a0544a4794c125a201d2ad8c1532b1f148408c4cdb80ca336aa90c39507ed538e2ec82850ce94f8e0c880b6a7b300f42618471190a471a9eac03100424aaa9dfd18521224e8c8195003825204d40a19002a73f002c9ea528986460c9c10e51a98276051c8484dff888e0fea6f5c491093e1a626f4c73f0e8200f423b4de3830204626dac4a30d2a548434d4d9b8286050483c4d8f896233fa6b5c4b1095e469a6b1c5890b423ada6aac5890b4237aa6a2c44708a63a2a69ace5d0d7a397a695c65f27b1348625884ad21192dde25187a716ee33ea68dc5890b4242b2685c143213d341639f847699f70ac4abf4ced89464f8a673c4a30d26127c2a94c6b891a31aa670c4af19b714642454cd58dbe547a666c2532b1d332e28b8511206931e632f82cb04f131b632f82cb2a5d31a6191832507f1319e1948325023529ae82c81311ff50f262cb85ad23510c66257933c84b70ba444942018cbe1a4a086d3c10402043412d8cd506324c8c66d4319821a096c670825b021a0c649c08ce70f4e128c0ad928b19da12bc6334319821a096c6668a6b021a096c666820119aa) (q (ReplayFast.packedGroup 6 0x4dbc74d879f105221e475187b5276612fc35793430a360afcb4d536f8052011c034804901ca047c11981df26de0c5ab62c6591d455b06035829304fe39fcb6096c3a702461ab60c4530f3e21e40348395025240da901c2910cb2480ab5fc2911f295af675d96bd0a5a5aaab5ecebb00d60a4c13f845300d239fc7e9811f0f3e0fdc1ca967aad4f195c32c8fc11afe3de275dd6a7030e01ac25994db08a65aecb598ebaad775aa4b5cc6ad28c95abe2408c2aad4f5abc229806b04fe0a4cb534e23abae3fc26a6d5d71fc9061e04f81871a9a388cb33537b8b6616d47518e9d26f63a6ab5bc6590d6619da711c1871a9a388c259934b2d6b57547354e23a696388aaafccef0239121e0c29692830f095c6a686e308a6557cb5a806b04fe0a4c04f831705920b1c0c396b71cfd061e2da8b6f02b61e7c6b3932f105a20a41fb873b2766121c917851b2516061c246857ead6f12ccaea8e88ad6b557c6a6809f27023a6c75696b389665752aafcd4d08a6557c035827f0526027c713815b0f3e0fdc1ca80690252387aaafcd4d013e4e047154d518b8a1c9c32a4d4d8dc61834229955f2d664d2c03596a91a9a354487384bf23c9557e12b955f0dc6114cb59806b04fe0a4cb548e7f00f30c5c15f936900f212fc0b4918b2d26520c81d56b3aabe5abcb5556b18bce1cac10b56afabae5ab69c08fe4ad574e047e956a1a6ee3f4aaafc06b05260a4413f86e308a65a84014955f273a5aa6014827f29ca0afc9b88316a73b16d42298e7f21ce056c3cf8d671bfe12fc64a939d03bd557e149827f0b6a1b8c2298b6f04ae0c5c15f94e51cfe16d4229815b0f3e359c43c8829083a1db43e5922f0a364a2c246955f0afd5a86035829304fe114cb5096a780d2575c7e0879f10f20e540948f78ad4339fc3cf8879072a01a4b3dc1291ee5171632a86530b8a17c29bed37d26d14dbe0b482bf00f133ae0b481de99d333a4675936eac3300f423854c1824605b4a6056178ab2434e08f806e9b5314840aa8558817f37a46d44031817e586489c9619017e44742589619017e59ec01896a121a644749c080692922449c094912f2c2e407ab3dc0bf2c3200c4b50827f253641bc0498e7701da01a49c0804b0252449c119901f26b659c2b0cc0bf00625864b3d806b052259feaeb90c6acf7586405f80312cf659fcb50535b80164d6ab3fc2932cfe12c4885806919b604a4810567f8526133c034967f0d6604a40c4910b2d264082b3fc4cf292259fab52c6c9258959ee01880bf2c3259ec258929b20e158c6359961eac33586405f90bd269600c2b0cc0bf006201ac1498e7f00d24a6c094906719b6405a05fc031017e58c4b0c920721c9586601880bf2c6258640348141025239fc66d9038ad47190c2405667a696398ab18c451006158660188451017e00c4953d29b212d02feb5180312d4209fc143828b017e1b5436082e522ba4a9ca7491b8a54f470c2258093031216ccb0c8069023e55040ef40bf817e596c0c496311bd24d94a8084d5258a45746fd91af0b0a470c0ad92a708961e7c27b81df2cce0feab18d631099d5a8e01884512cd24a6c01856a180d600c2b4fc6590d5e480aac7c14f2b1d525e2889496ad3b112c0a681dead3707a414e815b04ee124c2ac4de3829e14846f15699a2ca42549948e9ead2f1ad43639198ad0717642e990e2ac7f148408e56238e4e17c2354c4b10d51436614190d8a643198c13b4cdb83025a4a242c37706c1110e31886e6817f540426784af237100c6018808f017e12140188f491e363b8c7a581810cb21ad4a718f0b2d2639fc22196591e85110ea718f0b03025a4c73f8289196a32c4b38814f0a4200440588de30732481433a8f470ba2087c33b939f0ee61ddc1378f4d011616d42468558817f00c4047848500623d2478d8cdb00160024b118f0b004258fc70880ed015e02fc0609393023e04ac1958f431cfe3d2c35a865901da32d4658933f009600ac119823f1e6e3d1c9b2829d042e17442f386730ee60fec0ee81d70886155c990922f01c558fe0c48f452c7e3d2a66dc4851e923c6c7a586590d6a538c78580650062024c70881e919b63d0c28b96831e6e118401e801d01564e4e076812d017d336e32c810327263d1425d8cdaa727196435a94e31e1607a40498e11254e5a5479b8461007a13dc27a9392ad2b00ac99f563f897658fab49cd7f072a053424f8118acb31ad4b2c46a98cb21aa2242c031011e1212b48c6b32c755a3ea8091aead1b145c0968538ad1713f42c15655a37250de25886c12ac94e2e2588eb4a57f01949c54f5b8bee26da242c4851eb612c47924f5b890a3c8caea8f2497ab1acca64448597aa12c47b386cd090a596c7aa44859eb600c45ea84b1095e3d9c36684851eba4a9c27792c52c421b3499f80ed0002012c060850b286e08fc0ce83c5257d2f56b158bd49eb73d6cb2a56898c7611fab38c18126814f66add833b0e56155a986c79f10594c0e6428476a5ef08a41334f5b812600c20ffd4e91eb500c601893d92ce24c0c0ff911d20ce4bdc85e85d9261a445cb44828f0ef619e432c911ead1339fc97a960ba5a2405a986d11d217a176498691192746405c9688e7f017b0a3c074832d026e02f4101530d894a1314a20901703224c3299bc12501d24bae19692eaa5ef07fc833930325ee) (ReplayFast.packedGroup 6 0x4a6c72d4cf383e64d64060929b1f15324e3b687c483e701ac67980c103e6324c7439031a7024622743c0690182039422393810282454a649d3811d55039608f80e483e7324c03480c126b2050474340b9805201848f2936b273207cc05c80069927324c03440e580520392649c15b04fe111cb5e80c126b2324c3d281291c8933ce0608cf329723efa679c0c127023f8c6798cf104fe111c03481291eee1e96290815b072a21e408d87930f4a005c05a903104f55bd632f96f4810305a4040570ba6922db26b1cd631d4e1654757570985361a62b83c13d028e3dfab82c14725ab1de496a570382da3dca9fbc2b127ed5c0624f855aadff12c47f656fd89623fd25fdcc230fd62feab7dc4a304320bf469556f98ef214fab7bc60b0c9d5bd61ca86990f46548ab79c12320855bc68508131200d2dde86694650b0a1ab45bb56ef88f211c2b76c2c91bb15156a2a852924dd5bae3c4870e99d7128c69540e5a6d612cc866807b01ca1614675432186421352b72c7a709461a6ab6dc6df293b197c67d5475897e14640bc949c9b6b1e9c6da40c181825b6cb5f94751cfd5b6e0358293018201e4aeb8069026a4202a46c3892919194e39f873b0ca50306060806aaabb0c8c193821481835b2404a929b2dca557413f80692d920954010860d00f2199406081e9042a0cd42f585c7246635fcb6d95a902524002b6ed29b20b9599e2a584e4aabb4a6cb7280792aba3e2484a96b32161557613f955d00f201a4b339099270204a425f909120020934b7492b2accf5b24034825500f212cca3296670d6642e4b6e96cd2dd305a4b73c2bf00fd557613f80792ab95b9694d829100f2415c7bd96b320c1558e0aa9562adc7478c351855c9d0304ec09e8e80adc3050472756df82824202b6ed3810252428c9599008adb701ac149827f00d2047c2e980791efe33449c08129058e0b247c28f6b1f1a0e54290937102361dcc05883f7090a0fe2afcd1f10eaa1c8c2ad448586461212aaed3811f0a01a40f495f9199e334408f81291ed609341ca8521058e046c00580b12aba0d82b6cc1ab21995b5e034811f02355b5682e946320c15b3e1548155273e1ecab64d29b2d915b3637196cead935b24b66806b00f20a4414990571cfe0b2c126914920015b4e1659364ad9b01acb6496cd25360a4c16595d700f24204126914920115b4640893d69ff704a47fd56cf88920c5ab66d29b269601e4aeb9060ad9704a47b543cb8eee10ac1e556c980ce01e405056c7a5363e0a03cc09700f15b1643496bb8d5a133ab53c325064e09f2b4dc147025e40cab30c6b3112533361548cccaa97176433c521787ee485c1f8515b897a122a6a6c2a9062d351601b84748d870afc12645df8bbe14ba2e7c3d704f514be2ff85ce81830954aa5407980d6030403c86c30a5e351414995a91cfd35161498e8b22b61ac4a328e7e81030afc040452f8182351403c86c31a9a07a4afc827f013e471433286e50ba656a4b4d86af26e25984297569bab524d647515661888e1dcc6ff966107ed353636180c100f2353404f8e22a6df4e048d54e23a6b23a7a6a6c4472d751b0e14986c31cfe0a4c06086c31f7a518c7e046c380f21b0c9b78fdc8d87353471186c30ba60a4c13f8d45018201e4332969b238a1dcc2238dff07ee49241ca86e52cf62a443f38abaad3707a433984890cae5a9cb4d81290215477e2d0968c9a9b01e40608d4504fe388c2e986c3088e19940f495f923be1b943b987751a9a056c43c8dff2cc30e5c92487c518be1f9cb304e2381823f5c0608e22ad775aeca32809f2d914dc632c86af0ce5477e8ef94690ce5351606080791a8a4dc403556bf828239fab57c1411d155a0e8e28558a6e34dc4b4182910cca040404f90e921c61b0c37296aea6e312cc9a594db2cce43f26a2c06b1a8a5afa8efc6c50d923fca6a2c0c100f24d2c7cd8fa10d8a4b12060c0c11a8a01e4b52936e81834dc46a2806b052609fcb558e7f02b6111c99f80ed00d200040948f7301820e548ef53719a8a027c03c8e292d9254a47184d4580d601e404f96c51a8a4d2c9b856c5813e5b14b6384472d765194b64c6b30d923b0ab63c2932cce3a2ab62c29304fe027c73f96c50526027c18193591cfe09348a48e3cad8b111c12b8317057e4d647518069097e04a471e807f02d25a4ab60d38123155af6191832507e15aa60a1853ead370a5413d56678d92519233dc5d90cf54e762e892aea6f71c142745371a6b2398a6a2c2911a8a36f47364d458526519435686c91a8a5aa29b7d5d71ff1480e358961e9d7719647ed452fa6b23a9203cc09f00f1061e39d873d105501e60c38ebb2d7a01e4297453384664e62297d6830a5e1ab42998e9f1cc6480c751453380c200a4035934b00d209fc14990e7273a196425f90df091614cc339452facce114c014806b2696012413f823326de0c5c2d982bf27b6438203cd6bd1d76061c03c86ad00c25b042e993592d8a4dec75186750ce612fc1498773091639fc287852f1d36506428b8e9d1c7a4d0e0c2814d072a4b92297c3032d3501e60c38ebb2d7a5b042298061268614b4035827f052639fc297807926f514be2e9806126de3a8c32c84bf0d5e122c33985170a5e14cc71e814d15554d0eb60845300d609fc1498e7f268616d474d807980524dc403c534388a6))) (q (ReplayFast.packedGroup 6 0x20a43a787c106c1382618193648b97172c3024def8e5e1c3a166d18d0b1a4652154d5d703ea02546f780951c120aa404a92311e8e03a42e984c301f21204511817f2c321cb491742a9812a0aa494d8e1085530aa491880e9059a576c7a142cd859a39fca208ee318db0b2c285c2972a850b3605e8f0a855302547048e4b03ea48c479b971501d232c465a94411dc60aa427785090a1616142d5874318da3d32154c03d09860aa4b0c84770c560b32918c0952d91392e04a96871c1303047084defad923cda666d3a51d5528862f194d884db09b4aa2845f043111a624b855a83eb0244234809503ea5a5470844b786f64f62166c52104ae4e7c10b930702aa12dc08d9231059a0f34317831683eb11a40fa8095144203049d28ea097a706440454a2183ea11a404a802b2d924e945e9446988d20254b4a930d1c0d12de666818d2d9d11a60fa9695096e53dc04a96c9274a396a0fac1f5012a11a470493291ddd11a60309299012a5a5472541f583ea37bc2348467012a03e423e93290b5203acb278d8f1442385470e8a1f27ef16bc272530d896e53da673c79b19cd31b63718c6c9bdf11a404a96951c0d11a625b94f708d131b6224930c88d30254b64846701f211f4b4a8e5b1b1e397c3708c6d1cb21ae4afd84690a062892636c0952d925a5472d8d8f1cbe1b84035827f1bde0b2c32f8c6d08924fdc3ce96cd19f60584ae15717894636a2b89c129200d5c363cd8694879704dc196828f07955bf6262941aa8b316b435e84d4971316b4a2c41f581225bf45c4970d00562f4cb8982b126523bdc848806102864ddc0fa8c6d015e4002b8ad5dd1e855c4e73f97131dee42441469376ae2739fc0749711826e5c3e19680c4ae1b02547508e9b2e1a0ac404a8c7918da0e346ab8e3cae1b5c3470856998a4e064408b4b89adfa119c04a8b8900562f4cb8793df2db65a62b87ce7f265253b477b4bd3a586425a5c4c0951d423844b8782b108ce02549ae865f03da07bcb728cfb0c16174435686df08fe3a7c2f785f70e5e188c5c481f717a55c3e04a970d9ca604d4a758e7eae0f0ac463656fd81825bf4b83424186e60902b83c0911ded5bf606096fc817b176405e55438a420554aa156fd812a02449948e10adf71cac19f56f5a7ea5b9263cc29b18f15bce09794eaadc30cb45ee560d8dc234aa623c5a7188d570eac683faa7cb126424693e4aac3242c0fd8916a96f16f46264203865a080aa56d4411dd5503e26184792cea58629aec2cb27854cf6232848f093a1a64a5b8696a107175c84152b5896212bc7ae4b9f9dc6510477b4b9b9db604dc7704afd97362bf430c8b9ea54f175c10251c58252409a84fc13d2de51a0e3c787a10d06578a6fecdfb1bfa0d827f0c6cf26793ef692183f29f73037c23b4f298d721b3c8804da98f4e36a275cc29100dd1e4e3c995608793168c1e445a58b4a4612743c29704ed30beb838f8502763ee259dcb3b186630bc30c8b3c9bdf393c1468e4a9bdb05040948e389bb7197c9ae81e92df533ae38485ee96ef113c38484e88f33451408d42498d9e3a2a084c25304920d82072c16b256a042205cc06b19d62ddc3cc80e5017136e6a5696f50d2d02e6b6184b3270202e4a7b909e81734e0425980b9013e3aa205cd3811bb6043405c4ceb96ee03949c08fe096ef2ddc6dc879901ca01ac6f6809f094609fc6758069026a0504094907d2dea40126f6c09f1bd92dde072879916ee36e26f6c6ad28ca4a6c84a4b779c4601a40a08b7726b23a126dcc0e51b724a6c7c44db981ca3f5c0728db929723ef26dcc0e50f32128c3d3815b251653a47f4479981ca03047f780c1232e03043cc8eb929fa027c8574799896637bc6f6806b017302e4034435b86b60d2407d40e581ca07cc7948db90f323a1a61ecc3d0fc630ea743c06b27023a1c94d90909d0f12cca7b914d09664e0413f9059051a197c83c8069023e400c69896e92a5d1e6679481f300d61e6436f827f16ee43347438f358b0a1e6c6794f2981ca3ca404f929b27023e12794c1f32db61f1c6dcc09f01c9337e05a811a82ff03b450f40e580d60394b0680e503e605fcb6d93811d3601a46dc810d2d8212fc05c40e583e605fc66f80e526b233a603481352dc1039667480e508a7570c03440e581ca114c034938102823a2c6c7915499d309fc0f984a30dbe197c34c879b1d0d337e0f9817f00ce028413f844701ca1b7c5bb938100d2197c08f81291c7e523c34c8ead0f3a519435e8eae81cb0394034417fa70205fc7e98799adb658320bfc17f0f321f1e034813502823dfa3ccc17f27021e64a5c8fb88f331e64a5c8e268f3301a413f812902823dc429087990956503c794479999be337425186df0cbe34ac34c85dd0bc61e6c3c7870f1e6a02d49a084cd030a16547dd417fa70205fcb6d929b1f0905fe9c096db00d209fc08f81291eea111c0d086df0cbe34c41ca952f291e1a643cc818302fe0fc47f2879d1fbe1f1c6748fe70b2a1edc1be81c724412dde8e28b7699e7128c6f5968283e701ac8a980c1254e07cc6799153018212cc9c0970d2dfa53dc850570d81824a6ca5c907eadfb07cc8a9806919e612cc13f80c1023e04d409490070a424accb749543872a550a8a9c09f03e53a1e0348dbd2d5d33ce0608fd90182027c7c596fd29ed07ce06081f319e6) (q (ReplayFast.packedGroup 6 0x329c11b82ec9923133c25892071b0d320e193832300460ae410a4c7b80a6320c63d4c8d829e2dd2641c093009d31de63b806a97370c9c19185e52879014e0298c91009e2e6c04c8cbe9737014c6488a8f03e60d441a7834506a6360ca808dfc951f02540184053951e014c0188b9a80a72a3c65f81f300a601aa502c32506460abc5024a8f809e2a3c04e8d82951f0b540188cf1096600a454791ee973732fc035827f140d2a3e1608dfa8d230c941948690941b0c9467a4a05888e0fc24f6c2bf1397197cb534691829a0452029c327064a09fc1658274809f013c16a80530062014c4f6804f05aa281c13f869100d632fa348c04f0d9a1a44a328cce8d2316a402786cd09a9014e63380528a8f1f2c411405393da013c1928cf500a632ac9038d4680a7283409b8053095a013c4f6854729fe330a2a3cc7700dd014e0298a0d18ee27b4a938cac80a7013c5068427064e197c192827d05aa0d3c1a2845513da31ec04280530a8e1a440af89cb02cd1a461928323140a29d22a3c3250652047c09d8125022a327a029c9ed009e0b541a7834508aa197c5e38a0d084e31ec0548327064a09f40428461007a4aac02984c319ea0ca434786890d2212842a38115151e04ec0928b9a951f0c941918a9114ea48b454786c103f6357263dc3270cbe0c9413e834f06a20b4a2a3c54702cd31de13f8bc698e7168c9519076941b2834633c2a5178f0c9c192949294830adc2f2932c941b349c02789ed19420a1c506806e93db27a402782d5006227b46788a412c42334a4f6c04f178e319c16a8031140e09fc151962113da3662633c2d5006229046ac8be58d9a51925e3c04f05aa00c469d8a07053e588468e4b6b8d1e17c2549c3b7162129e6213890e94830a7c5034a1182a22daa503c351069e0c9c19282d304e927b61a8834f068a0d4c6fe8cf10d820b0496e49e9864e0c94a4a40558e161bf419383230556008c4f385eb0439013e0278a0714222f9402a8cf125961acc67b49e78556008c53c405583e601524e5c325065258fa02ac9e7013601544e584b32b9232340148a9326d901564f389cb00aa026ca008c7293cf272c2598c9f178e2dac08f965d00f5272e25989cb13ce039465b49e7815e50340b584b3284e512c6468da701ff007c07f49cb869e0d4c08181971482272ca00809b1921272e633812102d60d141938353064a026c07b89cb0556008ca81955c9397026c1928323139601cc4f68c7718f603a44f489e50752279a4f6c09b064e0c94641827501d2367418186b313d931de196828f159d272e1918a3b139603a4641832d18f5319e19383250646057415783f105fe09d2520c34f06a6040c0cb8c671956049465f816b020612cc38586fd0652509ca258c6f195a471c65285f102be17645204c6782d612cc1938325052e5b9c13a4be59426013a5e3c169064a0ca464e8c9f02e604742938cba96d70d3c1a98325065204548a28c66952750240b483250652344c9678dd6942328440278a07199e026c9ac8c7694f3095caae4a3f8cca1c2c37e832303e20cb414785d90be22daa50ec503099928465038a11009d284e19383250536524a508cca10172518c6a04a07809e281c50880911941284619380c126ba34ea506c11f028604a46998b7519f928262588d5c940f281c0278a09141a0aa40608cc2941b4a6c65f4a09864e4d72503c091009d03fe193832908c24e52027c04f27a901560a98b74809f348c0278c7d00aa57746b9404f80aa348c37e83450e1a0d4c27380fb01d622bc0278a1e80ab28fc691834f068a16bc22e8d8b01d6015451f8d23068a0d4c07d80fe940b2a4c1d68a8281ff0c9419180ff1aca28141fa815517c928162a78b7517c903fe192832308564be45098a1d0756153c4ea40559a461c1c37e834f068a0d4c191805508ba362c5038c7d0eaa03fc0788a0d140a1f6c3e28a10940f35a402a834f068a1174691832314f22f1c504832706460ca400f808d003a335c0268a0714120c9c194801f003a12cc01381a900f535a651f8585009e1184af28d6880ab01549eacd7b095e53dc6914a09864624da02aca3f0b5e348c37e83450e1a0d4c19184e317a224e40278c7d01fe03c4504404f809e01549554c698e3656fa53ccca72536348a51fcd23147e35cc53c8c692bba31f26d4c2bb253931a60468cd7096641dc6b94bf3815e503253cca3f1ae64e046534a3f94f2348c51f80a50062128c6d48be5a882340251fcd230b5229e41a7834502ba12945ba8a3f0a3615643cf845d05465af251fcd011a46048451f4b758a42319a51fcd7b1a460d3c1a98d01033605b451f4a8d82ba1e9c15d8c6894f3348c2d48d65069e0d1422a832506462fcc53c8bc917ca258c1d583a9151a4f545be4a79864a0c8c53c8bc112a20edc1da8a8527aa2dd253cc32307420e941d18b6914f224f49eac073057a02949ea80a897e735941a7834508aa348c192832317e6362c2158bc917ca0eac1d48a8d16fa01cc9ecc06b194d2fce192832317e62f245f283ab07520eb45468b7d27b2301a5f9c325064652a45e083b707720ed45428bf327b22dd2a6cc07302cd52a619183a1074e0e941d18b6914f22f6c9ecc0730f36059a986c2b104ae179466a83ed042d1d9625187650f421a52983c5e319d94a6609f94a8a4630644b694e4b905a) (ReplayFast.packedGroup 6 0xb4a420c841058544ee2a783e70f5d44ce38b9443225750bc44251218cbe09e2879d0f327ea1e542f18694a1e71a5c34c85e30bba5baa839c76f16d941261c1875698ab15dc0cd4b518c2e2d425a9c17302d641225a6cb4d18aa2d3c3088b5298ab187c30c8c54969b188430a861b169918d631a92728db71a843dc86db10fa227a811c1fb036d3ece1aa834704c935063bd8d4081cb12cc072467f8f1e19fc3d095e29e4f0f5c34d4e7b82464ada243c4871cf63c9c9ac8fb29e4f121c73d913b225643cc83980ed224200c40478f2727f252e4a7490231d1644cc2d89716a1e744842d484cd096244f2243c48721e641cc89085a9011a511a243c48701263eca243c0991e4e4484a139023096644ec895949100d6133403491330b0a050424397171d15509e04c91491e4d44ee89d943d2872509aa23d0cd1f6550f6839943d224257240468fb2a87b41ccaee8e7aa873026489d5147815e451cb4654279cf644ecae9812d028a408c9688e8aa2774e0479350f39e4e4a6c83950c9802e0472243d13b21e60a44745848721914a9e19692a690cf1fac1d3843110ce56f23c3c61f03f6348a3c1c3792b491bbe3c186ef0f0d489639b836b044a4892a09c32306f20d82a06c2092b094f8e3fd9260977f0f0c1d88bbea727077422a4f11a4b6510a583c3ff07fa2c1a5e2c3a3077a0ed45e24c5f9822317c7888c0ea65b1b34359910aa62708dc11f81b6a52f17640db4c118f6a3042770c7db1dc137ee2518dfa98d30eb46344a8386da2a0a8f4c1a103e945763669696a2b31b349f151098d9a584a698c2a51a61346e2d18d1a8d5712fc3554a0582ae281267ec40919f92e6e0108b9a99ab0ab466a50fb86e64a5a83fc0df21f534b60278d2c9b93014c6e4407d897201f27dfc1dd23d1309e24f943897f72fec6134045a8260112798cf311cfd3eee05793929e6345742588f3129ee41fa798cfbb1f7e3cc4883c09703e53efe7dd8fbf013a41fa7dfcfbb0b5243340488fbea05315947414fbba21239fca80915c9e5b12cca4844b5896a5242741d1591cfe3eec7968e832052441c04a914f22af54a473f514f8d7202e283dc6c1112540a6a808e7e9f773a0c814808d1f7540a673f91592052575c8ab5029854e39fc8ac84b11d06007c989907b265a453c25280750136054c883902902d6511a996d313265a41ea97dc13925f54cb673f9159096241da989c0991d054c1e00f93fa9d074cb47dd8e831e5a02449899106a5bb17749834f35854e1a6a741d2dd22b239fc035827f1d06455c25895291b1e13343568f351d154fb6370879b1bd637ea8a2c4a502b24b32741d1591d063cb433291451f764f560488030a28b5acc73f4e839d06019c035828b220e45648a28097055241ea9e2c4b12ac94eb60608030a72b4f148f7532da6b23a0a03dc02900f65b649b553139cfe4c4c73f952922b14c4e3609158a5f310b474552dda702453a967d3df01714a8e0f4970aa42f12fca235145a6b23eea87ec4ad290943ee2b993aca1b30a2c86c50f9853a4c4a879c293050e44ea877c28b26ed43b615f91e2a1c70f4413d50d185064dda861c4210f89417604a81f2a04b0a0c14590ee9f373c4462f8c659e223192608cc1118be3c447cd4c118fae1f7c3e88c10a027107c1694c658fd63192788c7f10fb63c427cdc7d70f9e3032788c7e718c53b863e787d9180d399e1a384390832485a0dac593036937f62c3968c836f438c0db94e921e537ee3cd93ec9baf54ec3494da7828a525a6c5c42b0375360e3cd8d7b9bd615620dbcd7b2186360c7cd81b721f2025c048905d055243ea6c1cd831e2235ec86181b7018243e26c1cd7b2186026c733809d280241726bdc1b721f2438c36694a5099d35a601880a29713149c23095e8836f35a48768d7b1e22360c0db49d7857630c20dbd0e3036e05746c541b7a1c641746d390d113ae054c80981b7084e430c04d94811ccd06de80985a9036e06ec0b580e91f36023473349d7a0ba438ca5289d70f3643f45c490fa93af4174a4f94311bae01d400f80eb01f212044eb4dd7a1a2417487e842b21c60acca7d90c30daa1bac5484da7823e362c09b90d09b3354ac3494d8b8a36527c3d385592862161487e84d50d7a43ea6bdcd6921da01a4b6e811f293e050494587a721a135a66b48d7b20ba360e04c8e67011e3e6c04e90c3270a43ea6bdd0e30b4652942664d69a7023c426b2d6e328c935660c293409a8f0e346ab4d4180e6296a2e6c4a3204908b611685cd0c0d34ce04a80b89a471f9cb1e4a8383521bfa539c33128ae090a530c70d0dfa138a1d7ca61075e2a0c53983a314e92a0e1da83a91505347668e8d23180a1f7c6284d279cfe53dc8314d238fba1fd46094d1d8fe21fbc3eb8c089a273cac0968ee09a17344c6858efc9a2704e409a8f5099fb1d841c74ae398462b8c2b38c3699e304bc06dc28700dd02de26e80db016d32fe011945e997700a4ae34cb78e461d52650c41708221dc264fc04f00f2014a648c6c528d24ae263dc03d098611ca504c15727f9014e0298a13141131be15682570bca085a504c053141231bc6c3804f0dfa1c3425886bd290a362c6b984a30f3616d4a748d7b0a3631de274855298df1b044f48c771985282663d8053064a33d46378a09099d31be4f48bc7139609fc15f8c9118de))))) (q (q (q (ReplayFast.packedGroup 6 0xbae08380530d5a19dc298840505d519de35693188a63041c298867710be48e4598485f901633f491c8b5e8cef18343e6885910be221c44a944312062cbc40b867692071f3440e881b2db22cb42cd8c688cef1f345978a5916b620846348535168d14c63e683231626292c405881d102e208458e8b1916362c543b084090e2614d41c794c50f01041e02781a10f9a0c941918425020e2c441fe853116361d7c1c788511136218c219922b1632200c40d8b1d162a163c6cf453187fa1f3440a87fd101e2c5458e8b1906de10cc43088990b1e365a083c4250c1a013c0d080530f9a1ab41b2867707fa10cc432886110c6221c42a886f28864c6402987cd06a20d3c1a28353064a0c8c1fa8d9d096214c46c88c6916ea240c52d8d07020e4e1a298d2391206296c5ad9387103614c45a44677884a183402781a106a20d3c1a28353064a0c8c57a8a4d0cee2c941fa89f91b3a364425889f493f31094192804f0342183433b8b2506ca014c33287cd0b6a2c844fc8803164e163c6cf928128d927e62da832506460fd43e68707069e2c8c413819d0f9607c494584a5057927d6356853509a119de1b287cd0ffa203c4fa44e78d5a373cb668dc90cb2139c33b49f5964e2c8c788946c874b0c9419189f5074a2a4a4fac3250646292c1d08a4c89cf27d42129253064a0c8c3b996bd1cfe0fd408f8a5309ce057452e44e79a5a1bf41a2870d06a603ec27380eb13f129760378cb094a74cbc0ab8db726ee32c24fad6cd0dce494c4fa8a530c8a20745944a538c1a2c0473f87cd0dfa1c34192832314a62c4c58f8b2f288622144378c690a5a139c5954a538f9a0c94191844b101620846968a5315e62c4458a8b19163a0f8c3af871314ba292a529c3250e36294c57f8b23168e2d741f1875f14b2297629a8fa30f01294e38d94431106221444c886f14a62bd45938b2107c61d7452685350f01294e634813914a60f8c5818b3315f5294e5298a5d166716342049598960339fc3e6832506465b64599844b1016205c6968b5f164a2c6c5808b5b0ec210241f1944314b6220c090959e96675b6473f87cd064a0c8c57b8b13163e2cc4597879f07de1ff4a218db7149e2ccc441812d0ec21024acf49f5a4a627d4ac596d9903a203c598558ba4a65b3437389f5073e183438386fd064a0c8c566922d16621ec42a88b2a959b0e7c3e6834f068a0c94191880b102e208422a8b5f164a2c6c5ad8b490756510c52d8883037e2264ac58acc93eb0e7c1a783452d9e20744108455064a0c8c4fa8b11162a2c641d98a4b0a0e07344f949f5875a0f145908b23149a073428389f4ad9f0c941918b13075a2c7ab66c6ad18ce272c5e38e7f057e1a24b64c2eb25b30c9419192d92d7b0c9419183a707722c42929c6e90cca014c6e98d6d069e0d14192832318ce2f1c22b8e7f0d1210a45898b1f075a2cc250ec66500a60c9c19182330472353c01092530429102e20580c9106111ae01484b326d628742354bf197e2041457556a79ce6050c705569785ca4492b43c3cd21f15a0e231848f0ab213aab2ec77125c517162e28100a7534ea42f8564f8dd61794374563f891e1a642f8563da20a55fab0cc41305fe1172b09c41306021172afdc405071d493e801924f1dca048477c51f98ed647e20f3c02103cd493e09c924eabd304b476f509fa13e5bc298fc0a9151e0292821c283036d3d4e7a990be9bbb4c7c8214b4d8e7e34dc5a68ddca04b130423f4f53a04a3d4c1428f0c8497007c61841e78496079aaf1c01f25390136052804d0115540ea818a52abb704b40948f56ab8f123c24e869aab87076c410845c8723101c1c855bd8ace103cacc55a5918e0072aa1c6a50819540e52e8567147152a631095b2a94b1f943e98ac288d3123423452a98b1e4aa2a4fd3d5014d525e0a08d269dcf3b9c74154959d163a0c2ca8e7e958b1f645624aaf955a2abc3e78ab0a927130423b4ab5956a1f8c3e78abea90302e476c51c5812a34cc7694ee99dd23cbc0998f5083cf079c10c4d13891e126c2aa47998f32344c0a191c49a271e64689546983ea3942931cf0103ea3bd2885c12f028e4102882c4932e01418e39d873d10452ade2f28654956b2af456087d71589295655b8ab514aa185452b4ab58c422ad255bca591576185c55b4115882a04525aac73d082e121208ac115032d2d462e88b5516a131661bd80fa8f3305040959262822b1e6408a4c57893a006c13e4b558c3e186c47f4b51920226fc30e89b0969b2d345aa8c5916a2315a809c53513092a963bd814515493e8ea628cfc9e2f08a404290129cdf168c09e92a49a4f349c8828e7f22165212693ce7f1a4e3c5c7378099011a418ca7e8fa29cdf39bc6938f172902418c0479468a90339fc88594f69a4f349ca4041b582e606d2a40c0671cfe02a46b4910b29014cb66c78e8a9a4f39fc88594e91a4e3a0c26680930b62169c7d194651d164fe4996510b8962442aa48c15327f55206034811f025240542908dfb1d16133c35e910aa8d34d647d1532da65a3cc2a2fc65f054233d40f486970d3217a42f0970b0ece4b8c38785290941511e3a892090e3e1a4aa1ec173242d1e0e259944b29e61594266420984121e0a3dec7bd086950e62a484e4a85f1c5430d8732a84f1da43e153f98946146c3cd9682a56f1b74879513d8452) (ReplayFast.packedGroup 6 0x4022022c0ed018a07dc0224a0d8a5a281e8018068940b185c44949ff8d8a132a4fcc06322b527d618d840123ce23aa4f9c41110320f4c22c454d8a9a3f0a4f6c1a50dfd279e1c1875293970e0c40f8cb692071164ac484110231013602680a881b3107c06c48eb8e360ee419848958e46457a42fc3ed24990f7e1ef8d18909b074ca6c484b8e4a4f3a386c72506fa0cf2070c0e129a517b690785ed0e3e20a2385c87110991c1e26b8b728e030f6ca2646e5a84e498434c4677857605743d38d7a8c63002c08b4443896612c476b44338c1a02e2193c54b09c5065e2a484e280ab0154221805080ab1b9402a843281ef095c10b40558dca1c0473f86311a5a1994028870b0dfa0d3c1938353064a0c8c02a82af0be2353c2ec87071a1a03dc048827519c6065c0b58adb05f607dc56540f780a20abc33b8d2d190e0d141a980f701d227fa383d3d5142118c60288a050c611c06372866500a21c0402a8d4f053228fa02ac05500a11c06372843388660142372c051009e01e4aeb8cc3009e0274028467780a2026c0288a13012a07cc658809f009d18c60288079196114c60a193968887284c6e4426b83a2303203ed4db00f90146135805119ad09ae2988d6c80a301449ac8c7c80a335b4029826b1a86110c6c086c500421994038870b0dfa174c2f5962f135e30ac02892aa888709ac6a18021064e0c8c12e821504fe4f6404c844284d735b4029826b04fe5a446c344e798223e6c60a426b978e139a038c07104fe2f1c135807104fe139e0188a068887013c6b6426b80e209fc193832504d510ce0608cb0880b00f4261966e874b130c01e95070c5e11da175c613204503fe2e9929680e301c407f82eb00d6026c65840ff85d603fc0358cb084d70c0c13a40ff85d603fc03886ad04d61b7c4f38dc92c76353a135c70100e21c2c37e8351068a0e943a9840503e24ea41358433056637142eb8afc88670e943724405874a01c43728d4f0626320a1d2c0ff00e21b846e2969f1b910bae038804f013a014c07f80710d5a0e9437182eb0ba2327c9018cc685d71ab403883a500a603fc1759630874b014c64f946b19790bae02980710bb2014c027832300f2329412b934e81ff03fc03882eb012233da175d6b91b9d09963e7896e839b196490240ff80d6330a038c07105d603fc13281cc85d718c4380426586a20d1432486e7141a099a07fc0ff1ada373c03882330d5a338c16082ec839b03fc03882330d5a31ec6d081cd23e6321a0e6cd6d151e27b417641078bee25e207fc6ad00e2014c33286e7088618f432480ff06a20d14132810700460a7c9444107820e31ec03594651939041e0358893195903fe029825d039a03fc0838d432696329a083c05300d60baa07fc0530cb209743328107006203fa083d38d1a8503fe07f825d020d0baea1f8ca4839b35746c3962100a5041e029969119a64bbc6a5407180e21ab408381cd28ca33da0e6d5d700a5041e2988071820e01c41928dcf039a321c11b8d4f05d633d401842eb990e4e1467141cd820e01c438386fd069e0d1438681cd05d6338c54786dd1ba60e946db84eb18ce115c73f87ad08521de460043a580e2041c0e682eb19c62a3c5cd8d4f0dba0d3c38387c51b9e374c1a783450646319c22b8e7f08520cb449a8bcf2dfa1edc6df42eb820e373c1a8834f064e0c8c03b82d3139637241758d4f0042086c2e8826285d750fc6e441cd8dce28746e241079ada014c33286e905d60e7c6c387070dfa1c340e681071ae61ec42758aa4820f014c02785b5020e5adc2528b751a02014c3b985590a1e0194a58410796ea34040958106839b35b402986650dd20bac6c383a5039a35ca1d2c0530ef65ada175cd6d009e349c997844b1ae60e946c38d6d00a60c94191843280e30c94191925300e2361c6b6804f00a60bac693932f089635cc202843387ea1dccb5b44059a4e013c1d2c15726ee329a175c0711ada014c33286e70c1a494c38386fd073e0bac0e68d730f621dec21941cd823e35b40278159020f01bc6534071a4a61ab438386fd0646139c02780530cca1b9c3068107074a0e7c03881f1080a0af40ac87b125b210ccb67881d104207341968b19162a141c4f94433a5b25b645668b30880b0c941918af515e60e841d68af72db22b32038c39f023e014c332804f0e0e1bf40388d5d00de330c0ac80230f6237846a0955c80e30e7c08f80530cca013c1a8834f096201bc2198677080a00c48f782d3004e2bc44758071255519de1cf86650e0e1bf40ac87b12d9110ce3328327064a0afc160827500e610160188c9c874b013c1938325080a0afc2198157074a434c13a829d19490e9602784050866055ca9483a48a63014c33280308867014c3328d9d058200c466e4405823e014c3328351069e101401882d315e201bc0398caa880b10140298665009e06843e68351069e112c219803105a510ce192832316122bc45838b0506ca0fbc2198b0f10ca1c6c4258330880b1014029943f1b3910169038053009e055ca1f8cc2820f18340298327064a0bac08386570cb2367487c827b1aba0a8c1d2d20719850bae1928323074a48b440e8acd05d60eb41d98a4a85d70c941918b11078a2932083c60d0f9a0c94191810705d62c7c5888a4d1016207440b8821164e2c8c5928b210eba1c5ca2185352b25)) (q (ReplayFast.packedGroup 6 0x3e2258ecb1d1f091b167c694631f050ec613683b11d8a1b1415c8b268d8b09b41d88ec50d8a3e2c14f84611f02006c00789170432174c1198b311f111b161d88ec5091e006c007846104fe01d410e8219164e3e2c5958f7d04ae33041898f8308fe3e24362897a965709fc24e801b05123dfc1ea827a964f003c00d821907623b14247849d19a2333caf087c70d2e29ac7bf83131f1e10a47be4b2191263e0a1d8c3b11f1607cc341c4511ef90ec61d8849d091e006c0078683055a4f2410e4683999e33443e386831efd0ec6232846319a2333c1d8870e8d073df434184291f1d1f1e58f82b72b8d1a0e6688ccf14d60a84ae343b18bba1f1a19ac46116663e02136c46508c633446678683076209b45908b47066a2c9a590cb2b04db09b45908f8a968f11847c0801b001e086c599c23316630974597d1f31c412cae1d8868308ca118c6688ccf0bce2c9e2ee870e96433dec2ec896508ca17c4396895e8d072c841368f8b1efe1a0c58c931e964309b47c58f7f0d062c647be895d16422c9c4b2829f2aa12c9e1368f8b0d061764592c29f1ef52c861368f8b12d2246635a8f8c8d0709b47c5849d121e0a24149828f1efa3b147bd92e11f1a0c0c7c186b312d109b624e849b091e006c007849519a2333c341890f12323df40f38ec5253a2c847bf826d050229ac7bd945f04f61a1433f876710bf217c10e4b218d06243c48c8f7d03ce3b14007846319a2333c58f89d72b8e4e6c4af49198d0612742478cd1199e246458f86990dbe0ec61d88f8892331a0c24e848f1232507413249198d06127424784650036118c6688ccf07623e2436f86970bc64d2438743b18c1a11847c0846507623e32341c68305363df2341c2a508c23e04232868304ca3e3459089188763180c1d84b218dba25a43608f828d07126c2478463092a3344667868312be1ca42714a6b8f121e54971426d84ca09b47bd82a704ca3dfc24e848f0d32243c37082811ef909b62308f81091e003c2318cd1199e0ae495b8f8904da0ec47c649198c063e241d8c5f712cd09967bf8f8f04ca09fc59087771f160a9caad8ec484cb3dfc7c789191efa10a422d8b210ef23e143bb8f8b2b8e243c53583c707860ec476288c5126a252c0a9884b23b609944b549199f1e3dfc59087771f1611847c0849d091e119414d86990dbe3e343018f890bee24641de83c30762259c4a0895308224802590cf8f1efe2c845928b1905363e2a592c49d123e2c8c7c58293051e3b147bd92e11f063e3418186bd13812c8e2308f81093a123c23286990dbe3e347c486030bee26ea590cf8f1efe3df422d842912d92c760a88b1d0a652c7e3c887a325c52c7624e801b16374b9c6ab4b1981820a6476242cf83da0b3cae74b159f664cca566c2a7094e197c34d802327fa33d40f492ad07b62b32589c15d1b692c46057851729311d2625280748af34f04abf44fb8af213ea120c22305be0902203c2270d4e1d220bdc407250605ec41bc83710b92c3e214828105dd2c260a68d30960f577c29b4b0585664a72286c0eb0a1911b601580490c2e11b2581c1170f312c06145826295ff00dc23c805e95fb0a6c9f291fc95f70a146934af7ae161a6257ac65f094e1282578c8070f892a4eb349096940f49f42c295e48a531b4c857424d805e55220f3c27f05060a2c14385291a7a3cc482f8d3b03d217745358a070042079cab9821d066a4b8c8a485331afe0e54126866101b21c3c05a955e940f14a414582871e620a0c82f8a6b04fe396c503908b20be4e048508af10016558c5494af19bbe4aba552c6c12169281e578849f140e002c034811f025251fc2994a07954a127c29785dd03d234ec69e821d066a281c3874aa59cb642bc11f92f11cb529ae535828b0a520a1c798828320be177469d8d3d00d22a94396870f0b8e35fcb894aa584fe0a2c29482871e620a0c82f8a6b00d2047c2ee8d3b1a7a45242998d7f291e19840a1870f21421c9cafe4a6b851614a41438f312702428428e8a0780d2047c0948533072a337a2eec663072e43e2294c287050609fc50382d5154a414c82b852900d25b5408f8d1f178e197c2f185dd0e1e0e5c3c8827b04f20fe41fb801706ee104c9ee845d14d61b74abf452995ea0e5429480b52dad2bd67fd8068954b179432f8aa515e241f2552caf50da62a9257ac65f1cfe2bc66bf8a92954b197c9198bc700ce518c449806929ae519425584af15b62a946908f8d0bca00f490590ab09ea11da552ccf52a6e2a941cb846120e92b6e6688de91a512a962f085e919ea54dc676839707363ffa549c069025214ca503ca07050609fc1438a9327024162503c27f050e2a4c5529539140d2b3610e837915971cac19d4aa5a70241e2549c4a30cbe5b9434b90810d5a455a52ec5af27f1296e32f8cf5246a129c9fe85e508321c0434d4a538f3a1baa526c2a72b9d292e36994648a6714cc8044a3f8dba4e0a50ec6c128c914ce80085332a023ff2508c0d101f514ce2998a111db514ce299809b1c6914ce5088edb0a6602447b545338a66401c80094650d664022299ca111db60acc25390010cbe02447b580290966539c26782bf0d5a573c8908699001a508c38084110a660c5a508ca11200a030480386df00d601a408f900304fe400480484b10946363c266900b0b0a360a508d00128c6) (q (ReplayFast.packedGroup 6 0x17cc72294cf29d239022f9cb332db62d1a077cc4918961f9c60140e78f2204a41328e3d18ea31c46f688a7026a14cc0a0811f1c862d7c25187a7299e39045b982d5088e0ac41fd887927da4924a4e884f1c92391c2ca87b706260c0c48c81d90e8a28dc6098b5d177a03bc07383ff044617ca5b9ce3d1c8638dc3698b5f299e53247204b5f9c8a2ccc5a3c0791c8915e62da959084cb2d1c0948b5f028239fc6878d0d114e04d4299811f04ca40f42bc8b73169337ec36e8b488af3112c3cf85b50af22e6c4139587054a0fea5cdcdfb0a3e533c6b3844b0f3e16d4a2e93b303be0fd443c82b7192915e680b903720721b1c225879f0b6a40ec3738659105a561c1fd92b9053a403a132c129168e229c2bc9037028239fc5af901716e609940354579968e04a45af81411cfe229c2bc8b73a02e114481c45798c1a1f3432f86eb0af12d1e5a38b5f826a04a404f8532968f04a45a38b1d006211447bb84b3099e1b048274b5b8daa4b1258ec1411a4e229c09a81290a662c748104b49944244fa5a3c8a7026a04a42998141168e349ca6794e920352d1e5a38b4916b61b4c360904c96b7533ca6484cf0962412a5a4d02b0da653a49628e8314ba3a2a5a3cb4700d60a0c8a6900c968f533ca7495012095229e0948143168e229c80c4b47828604a409a85330f22027c71f48a7828604a45a3904100ce1e4471f88a7240e45348084b478252050c09a85330f2238fc8198b470da6027c80c4b4782861e440948e3f206604d429984cf0966024c7ba4b3388a238da598d3c10d352cbe11c9082964f34442ac4b238cbe0a94abf4791a6b21e42237c7410e7e11ba3c8c791026a04a42998b232cf6025c80b4b23a67e2c843c88129028200acb3d8e7f205e4bf481b82d50062130c2308d0f1a1a0816152865f23fa0814b72426585aa09fc13285e51a492c863c88129028640ca453c4511bb91e4609a81290a66050c453879116462c84592c09701712c8ea94904496431ae48224791914e1e4248ccc5118a61f9c60448a7826a04a42998141114e2464816902129d2030482594cf209d24660358141025204d429988a71232405458ec4b129d2133c80d86b3299e407a48cc9191b1e53a40608e8b1d062974798491984fe24648834b1980ee07ca48cc4b10cbe5aecabf48a785aa540445395d11ef1229e816803129d2533c82547918252050c80c950120891b163ce86dd0d290ec61a58347033d0cd6340868d094107061a3834b0382043c0cd42af8f4e58f2132d0170506403a102c51d092e4b7202ec2651efa01745958ec480bb0814151820500ba1274247801b001e438c03a4265840a099402e848f001e07cc2248ec51f1e0abc03a8c3102a23e147c191df0a6508161328f8b00ba127400d82051632543a102cf7f04ca3e2c7be828907623b141028911066a246448d4335866a099431d8b2f2aa10ec6132903f1f1508165928f7d04ca08147c5433584ca3e2c02e833507623dec3628f7f0f220a3c48b8b1908aa0ddc196893e8d8b099402e849d091e006c00786c51efa07cc76282af00ea0bfc1e8827c8d8b09947c583b11ef60cd402e849b00320a1448b83e3079e0a8c467811b2d963b121d8c3b1053a1b121d8c3b1001e006c02e88a70f2211521d8c05d0036003c1d8830f0431229e1bb837f04351e4602e849d00361e4219ac2651f16017424e801b001e17647bd83350432086c1d883dd06ee11543c8c411082609f219ac2651f1617647bd85d3066a3e22362c05d093a006c00796870439132e35d8f5a84cb3e0c1328ec500ba12742478465092a334466784cb0d8a1a5c34993bd04fe0f94617806e8d8b1184ab38f80899711847c08f830d8a559c26546c588c23e0425682651d8a0174232846319a2333c58f8a6b0e4e3e3c22d870f01721e3c3678df11f09132e1328ec5093a123c9e0869884cb0a9c007848f00ea09946188b1c84cb11847c08cd1199e09945358f8f1f0612b426786bd1f190996247846319a2333c13292b70d89017602e8f8284db127424782bb04b72c7c34c4205a87e3e3202ec01b040a3df402e825b05363e349e1848f08c6334466783031b1e4cf48798f8e84b73e2caeb8f8c840b11847c0820529663e22102c4611f0209b4265805d1ef6096c9038ec519a2333c3c88f7f050210a47c782050772229c7c586cd0cf5229e2478463054e4ada3c8c05d1ef6481c76284611f0212b424e846519a2333c3c888a71f16178c58f82bb2d7658fa453c05d2c423dea3c8c4cb00ba3dec6688ccf0f223e2c14282a3122d1e4658f82bb2b8d132e2308f8109961ab459044cb80ba3dec2ec8f8b0bae1744136849d091e334466786970d262c7c5358f7f1f1e10a47be80b905663b1202ec05d053e4f0476243b1855a0aac0f98ec480bb0ec402e8e21164e3b142308f8116563df405c942b1f1901761d8826d164e3b1424e848f08ca006c007846319a2333c02e821516561cbc7be8f830e1e07cc26586990f221e3c6178068899711847c084ad0d5a1b8434284cb1f1e1fb4591405d841a09547be81e71222242c037805d0176229a595c1e700d52c9e007848f164e2cbc7c5807500362cc4710809b04ba3e0c7be821516561b34488863b12352cc623096951f012cbe2308f8108ca17ac227872f2b3608cc597805b12e12c9e2f286c58d8a) (ReplayFast.packedGroup 6 0x12bc034814122a213343ce8595235911d69c08f590b122c1a1d7cea92702385a109c04704261794340868d0d1e1a142728475288e568c3ce83af1cfe2e145e883b517f10ebe342868d0d020ebc02384e508ea568c39385e50eae0d8ca2387cd0bda1e742a6804700461394109868f170a2f445fc8a1f076a02ec0348f2a8a9b306460b8c1d17f21ae436985a30b12100c3de4475808e083c342847489c31494a9b447589ca2cd460c86211835011e342820f14f615ec023835f833e2cea023c5510042008c00785e50d021a34023851b094213042a685751da6385c2358f3a808f011c0cfc5e10bca51e491a40478af6067c2a88a7b0f1e1e6c3d383af001e1794340868d0d1e1a1423a8047094214745e38a7f2a6d011e2558021004607c4517810d00d25abc2a184e1008e3f2c6d591e4808f0d7c0158c25008d28be70b8f59269a3cea2bac0b9014511d60cf855114f61e3c3cd8021004600242f2868d0d1e11cc23a84970e822f1ca9b84d70aaa047c2a680691da63d647b28591219915367118fd68a8728bc5228b990fae2e52270ce171d0a02e41438e7486bf12aca43419f8a9e003c340854d0f4e0034005868f033e15d43d9970a833f1e9c00686810d1e5c2c2a785430aa2002c08b81c70d1e1a042a1854f2466046c20c81170a920d7c0cf80df09c10d7e2a785430f1e1a043478b750236045ca9b923308320d7c0cf45518f3617949048a7b0f1e1e9c010820f0046002c34787270d0a2aa425584c5098655145e38b3b150a48bc2a48551152e2a6479d8f5909e22a1a54cc0e7028204d4b38907c952f2a5c54e850115312aa63cd85e5241229ec107800f0bc21a04346868f0e4e1a142508bc726721cfc59d8a7e954f3a2c1438486950b179401084970956008c0058a7f2a6e13842778a85150f3ceca438e16950b12ac034811f2d7e37e49a84a7f9b8e37dc6c78df294f7179453bc0210901296605c8fac948b1f743f78ba4945f2e845d187d9172515ee3cd85e50d021a343429446875f1a3c5e3857b04260084107800f0bc21794340868d0d1e1c9c3428a770ec61cf4011800b14b24984a2e87cb27661e743cd88012abe28bc0b28799075e29545228f2e94ef1cf48fc9025094129163cd879d0ec61cf4011800b28ba4eccaaf879900d115ee3478bc70af6084c10785e10bca1a3c3938685148915ee010820f0046002434786850af648dc20b84211a920c5c0514a598ff649a41a392368af71e6c3ce868d0e7a002c2f087270d0a2964192923b23f2517c2bd84e509c129662f2868f0e4e548a522c7630e7a008c00581f127c64984a2e87cb27661f343ce879b1002557c51781650f322cec54e83af033a29da519c46526a528be1aa8604945b0dac9b389d294371d8c38f87fb0f55229e45395e91e3915462a8935e86230dfc18892848c3f07e433887190c3e56d4445888510e221bc2ed86f116c928661b7942f142f496c4604a1588260bfc507c1d725ad282e0f4829d2ae5280e6cd89db028a3be24f8c7670f6127be834859b20cd27ae3968b7693c724c43f3892e93b7276c09a81391e55276e6cd8ef2848f58dc1234033806658e242fc463118a25b4a9b885e90a70324200883086631c6c0fb833128ae214a385c3310e16473a4e9c7eb05d210c2467c4d51cfd230e2a892268837043c20d870084130fac104430586fe0c1422a48c187fe10c21eec37707ba115245bc225048921ce640869490a70b5cad7403f807e11da41ac0e71dc90526073814882f704140bd40398072022a3b4c55f2bcd1c7608288348e07230446181fb119d1a2e38e81fb14e50336066880b062a0eae15286e88233075c8f540cd862a105c4058a3729f6497493c81dd03ae324c55c8763019a04641d58bc1150a02ec50a43ab8756141c4e943ab8a0e286c50141199786286405d8a86819b1c0c55c8315082e202c51b926524f253ec0eb81c51926115c1b181dd24ba0334af3876b0ec61d6c0d0855f0e6e046437486eb0cca1a1c345860d0ab20eac52c8a45156629fc4f1822503f6170438e885310e6176a1d5c3ab0ed22bac5f88a2f106b03240bd43ab87660eac5f147699416041456f80bb13dd03363818315082e202c9328a3708ae0d2455c876b0ed21d8c3ad870524f253ec0eb81c506960774af38b470abe324c08c81a1116e15ec26282d3106a276c5078e8b1a4e03344f587e513e10336082817b205a3dc406691f6941f0ecc1d58a0e94173a2c73f85a1204d276e4ed850113b920d641a85071415214e0648852941714145534835941620d4283850515c9282e11282270a0e2c3245bc57f0942118427e4703862a105c4058a3724ba499493c94fb03ba075c0e2845719260d2455c87030ed61da45ae8a170ec6579c2af86e90d1622dc25084c505a6282c53d8a2d1d16311c73f4a0b95ba282c58b4a2d94f63a2c5548a2d0fca28ca554c50715ce2d0c5db8b33155122de4dc89a30a0e22da5aec7c90c16118426084a1168f1a2c3744ab9882e202c3e24a7b87560eb455c4a1b94361f941e28e8a94172ea45ef8a7b14162cce1118834942f285c5fb850717d928de1bb83dd08ad1e4631d847a845b08b43038465003917ce25984d0836b04d40da42658dba5c320efc2b72de906260c481de82531774a9b40e7826a04a42998791114e09946f680e71c7a)))) (q (q (ReplayFast.packedGroup 6 0x243c06b84ad00ba121c03594f703cd017606b890f012a02e4a7c805d005e4f7c85c4a7988b629e258bc97d162314044b94b0d915a141c4be4ae7a536243e03d890e95cb01ec9e08adf88c23d04487c0d71e0653e47a6485f83220f6624d83d8873b185430b8900845708ac30541af8e56086a083d3291c3901ee06b807b213606bc243810700e60a8c745845b084e217a083c07b020e4f547ee80d72136123c0078075073a30c40a8918d17e640f21cec1af090e01ec083919f01ae426c745845b084e0a2448741af80f6041c9ea8fdd08c245ac24e801b053243b413b410788c201ec8b58465035e026c1ce86df233611fc301810723410e7603d81af05660e746e98dd5093a123c232801b092a1a5c34c872726564d243d641af854e01ec230916b0036293415f81af011a478c7ee41af80f6375424a848f073a3a2c24380d72136109c22d890f050243a46e9945f014e06bc4ae439d891e003c03a807b01ae426c4eb8151231a40f41ce816b1fba4bd40468ea495730f6c13d4a9d85ce0b8c4bd864311fd2a66398833e952f24d41d6894a921713944af4115935e23ec31089b080f7045424380910136118454b890b022a121c04d8091152e11842598a9900f63a6254cc115090e026c0488a97221a126c24a8a071d6e512caf281ab2bfd2a5e06b805d01ae1184847849b092a1e0c50390ac92173f449948e328aeb15d448783a9126915d61d183a112150c8624e8574822b035c08a84610642423a42fc137118918264b588ab099714144b041af88c20234b448acc822b045416a86e9035e0c86ab38114835f035c16a81150d5a06bc22d8e8b084e013c24d848f092a11846d984cb0cfe0c844b6849d091e1184039890f0d360a041e190dd126a179497092492b1a45f4304896b11e218644b344cb88c236cc06b82d508b63a2c2138115009e12742479173027e2314039890f0502437498b84cb0ece593c34d44cb893a123c00d800f08c654dc42f87732bc106be007846113ae36a408f889318e645ca08ac0d7009e003c23084cb022a06bc54b89d704da36cc9b18de4835f035c26584611126423a08ac4cb05aa035c08a803128ca017208ac4cb12f60b5406b849d00362a5c01880a700b6016447f88b9022a01cc48d82e321c625a208ac48f001e006403a88d1034606bc4708969079e1a3408a45f38b4617ca54bc2d501ae3a2c22d842712d1132e36686c10996470c3608e010da60b5406b804f08c209b4745845b2172109c4ae8a9708fe06dc02d82b911e20b944874a9781ae0b5402786c11c0209b422d8e8b2172109c4ae82a7093a123c34b890f0c860b9447844cb89960a9c36694f089971b0470086cd01ae013c8e181f1093a123c00d8463267a1a5c34c934924dd035e2658487152e035c0478fdd15321b047fc4a9981ae023c2308a971fa2224c7ee40d781ae11842658f4d1e82121c44986c11ed12a5e06b8a971ed2026454c8a970996121cae88ec29533468454bc4cb090e4e14265848701ae4bbc54b44cb81ae027404b8a9d1e99035e24e846101ae01dc265809f01722a642598ab91d3254949be90dc95732a64265809f01ae01dc05c802f27be3edc76144cb8996035c2438a99097312e403584cf05b6478a54cc0692702039c54c918c950b039c03444cb88c22a148b540d788c2035c265848715722b7690390dc9573132c06b849d091e2ae40188add21d235846af84ad00d609fc5538b1f2d761a6256ecab90126132c24391f51d4a224c3608ec29573132c24380d7240e3e82265c0d700ce118404f80971c6652047e894031f41035e033801b001e118455c916b1fba024c04b8ea51ad2121c26582a10bca035c8f94ab980ce118455c809f012e38cca408fd128563fe255cc06b090e0a2c55c80311fed2ae6243828b00a62a9c2ee849d003609fc13d8463157254dc67c848704fe2a9c24e801b04f62ae42f2828b00a6177423195371bee1b4c13b849b092a0214b27957f257a37946aa84d495731274247801b001e3c9c10e4ab3a8563da254eca9d1db12aa624e848f0562096a54ec4611e82126c24a8783140e3d7a54cc46122d60064b388d591fba4a448ca4a9788c23d0404c8e98950f481c8744a85803211849c094e900d245cc8bc8d5901cd1f1e09487c689970b54375846108ca180c8b5919b0996468253fc451230129ee4b689470742256253bc65901fe19d2522c12b162128be64d8ec10f8e39b2501d3c107f5276e4c2898d08c611842838501115e54144c147bd823e09fc037478f918a252c1d9896c8d1b0d2c93d4681806e5bba2f6cee3025a3d0a2bdc65f072a0a94864827a8aeb006c13d4551829a15421ecc019022e0f6408e4551830234c22a6c395054a522a194c329016a54da23ac34906763692023c5e514ee011a1afc4af1fc1084e3678486833f32e4b398ca2808f1a1410780470426067c408835e875f280c09b89da833f011c10785e50d021a34342819f288e2cea023c2130b0a011c01185e50ee615341d784752a16468a1d7c54d008e0084011800b0bca0eba2a6c213004617943b9854d1e8e1614b54454d808e17948c34213808e008c2f282130a9a5b0c7a3454d8426011c0108023001617942a683af875e15d42a895a71ec515462a883ae8aeb3d442a8c069023e342c9768b208a9b1dcc23a8f512346) (q (ReplayFast.packedGroup 6 0x15c44cd80cf02de247417b838f10b20d0c0be842d0756349a0b7c49d003609fc13d404d96be073c18e88e3080210942fb8465092a1184492804d123a0b64afd885910b621444218863085e05bc11082270c1628ba0b7c34302de0b0a026c30d00e6013217ec3a70ebe0c74212805d0fce2d7c5bb873716e6238c200836d03520324423834302fb088402e85f708ca11843058a2f044e08944928a79084248fc17e855f05a601dc0be8837071d1cde02e846508c21cdc39c8a2f1336182c2b883550f91211e02e87e716e6238c1d3840110b248e2211c46108f5031e06393d700ba1f9c211898d0f0b118c275c73109d5108e08f849b091e118c64a40c7877e047c02e87e7084a126c247846508c61184651852d0ab2156c64e85f716ee25145f8831b06ca1c6c05d8b5d1916266c27487390dee1cb486189b1124a0ffc2118a7924ea0e145178227018e20c4423888f11d617643c2875f2866255a063c0c7019e03ec0e188e288470ffc39c8365063607ec11182dd11d6211c424883110c6031c067842f11c606842118c54994701743f58ca309ca262c652cc7512e1328e3f384e5131924e649c80bb115d328656e896f0fba25a264fc3452bf1327624d848f08c630742ad49a5934a27043fa89a8934b1fac3f689a49907320c9924c998546476a5f8c49b0032046c5f8811696ef2ddc3f387db1391325643f855a99271ca423184e298fb119439086390bd52b7663e87f50fbe26aa3f9c01b001e2b7410e407b8fe601ec4d247f38fea1fcc4df4c83990626ac3ed89a699071fcc3f089c698fb270c3f089a498eb1184322847a9567118c2308ab298e30fbc00d8ab898a3127400d8c5104ed31a639785f098a3127400d90c30eda09ea623c72309c530be23287210be1309623285eb0be21904acd48d580ba126c247846311aa156c3f388d3183b1c8c2744c1b937e270c3e789c098331ca42744c0189361c8cb4141af8036003c39381ae87c30f8490047c58706105c90887c4922f19ac48b4bf9891e003c184807497c7247c48e87e312350c2e1858be297ef1274af54bc1891e003c5e04bf18aee213a5f6c30b093a006c5f1c30104ed2d464d78671138104565a8811497bf2f7c5f189ab0f9e26a25f1c7d90fca27225efc9c5138e1f4c4d348df879a09ea38ec8df119a254438e88b297a30b4c13b4bc388c211f25e0c1d100e92ef6021847c976f11942308c5c975355840fb81f9127d2e965d289c90fc226a25d2c7ed0faa26aa5afcb5f138a1fcc4d44b9b893a123c23286990d260adc57245cf87d6173a5cac01b001e179410d4b85a47609ea0cbc729032d2dde4e387d513892dce02e8b5f0fce1f54a6e89c696cb01744b6896b0f9e1f944b794dd12c5229628288a4968f2d945a3890496cb23fc1bf896896bf1f9c3f689a696bb22ec3f388aa968f1f8c4804b438692486a301c46508c2180a559c57109f1186e4dc861b13590e761ce8ab3137d2cd639e876325c523ae1b288ea95bf2b7c4bb4b338c3225f2590c46100b611fa4f1c97d12fe1f3c4c0492593c6249253cca7912092b9e232801b001e51ec572c7210bdd2b7e308897c95bb320410a4ab38c3223fa554c92d125e1f8c4984a7f868a1bf43a94a2f945e26ea53cc8f10fce2402517c9b90fce259a487c95d12fa1f9c4bf4107820e270c4df87db12d1220647f81fb12851f1e24e849b0706328422c45f781ae27044df87e712d1096e12d89a713521f8c4d2425b84b627043f789c484b71fa43f289be820f041c3ef87f1138d04a609487df0fd62722094c9c30faa2702083c96f0fae25aa06bc0d712da1f8c4b540d78fe21fac4e2407b8fe2269a02ec1070f8e017406b8a7f0252017403d80d704b61b7c054425b94f2096c2438129093a2b9424786970bca1a64903806b1abe358458f8aa684b704a453c860d00364d7405c412980ba01ec0948e1d1eca2acc3e3412980ba041c3e385f7090e096c56e888102522aa2440c6ad01ae1f1c4878893213504a602e920700e2041c3e38463025222045174129a40e220464d81291cd92b7606b805d0f8e42cc9948ebc84b717dc0838ae501ae12742478add216637d46fb91bf04b6243a56ec05d0bee121c3e38ae5093a123c56e869900d622045538c9b19322c7a56ec05d0bee121c08387c71553220476045f780ba041c3e380d70bee29fe7609329216d17de16a80550bee2b74554805d12f61f1c53f942b0d723a9253fcae5267a123c24a8a7e95bb041c57280d7093a123c2328495216637dc8df94170d324eec8d645f795521f1c06b85f7017207d48e045f78d5a11843e384650c0625e42fb889323412aa6230805d08fd29fe7008aa928bd041e53c80c1020d29e603d8ade820f1f1c02e807b01ae2c840838f028f8f01ec2308f410f8e460453f80c1090d1f1e230807b1e82035c8478db31b622b9424e848f08c61f1c243890f240e2c7c86e81290d351f1e230807b1e82035c8478db31b6212742478465092a2b9c9dd941722e5017603d846100ba3d0453c848715ba035c230805d211e01ec7a08a79121e36cc6d8846316661f1c8c04b3388c2017403d8f4114f22c86228848695cf1184572849d091e1a6436f918322d6518c8be4a7988c2017404a8fd101ae423ca7e916a921f2a9c2438ae501ae29e4745405d81ae0174573909a80bb) (ReplayFast.packedGroup 6 0x25244ad860b0e221c841d6898124260eaa1c8c0c7070603241cf83910846484c319863f27ae1d5438886f70756105c57841fd975223ec47681fd11d10eae4e18907137a26d44a4866b06ce07ec3854391819226043e280c6839f0c5494240d78446089449540c781ae01340e789350e360174063896912ba108c909863f0c1a18cc478896512ce0d9c0fd82250cd61704a1086bf10ed0c2e0bc853281af01340e789350616252c1d680d686170134064943512dd035e026805d12d61f944b180d72cce257a06bc38d009a01744b587e5039e035c0eac3f5119d073e02685db12bd0526231854b09d504a6094804d029205f44af4129829204a40ea817d03b64f5c0e1c939119104a60a480c90936118c24a846102520d5c1a78417082a10442fb84391356256c47385810e4a13fc4a4899f075a40a2094c1cf02920e0c22b81c3025205240648759019a2602094c149039e2f04094430188c6311a094c2f72b8e032424e849b091e006c13d831b07a204a43f9855911ae26ac4908949136a14d40fe8f528387073c0a4838308ae127424d848f00360c0413d83d10ab2127400d88df093a123c34c8bc100ba03240e1814900320fe43f9884f185e3004afb89850fd2246c46889af202619c46ee4301839e05241c1845707c6300402e89850fd2262a0e7c05d01922fb40e1843b02920e0c9088af08387270c3f489aa829301741d5830b009a2d94026830100ba1f944b1814911560e44064804d12de213c2b884ca8293017418087e5009a258c064896f0342070c0e7943502910eae02e83010fca032402683ab12de258c1d9884f0ae2258428281d911550ece02e83010fca01341d58963038e01341d5805d06021f944b183918342074c0a4c0190936047402688db12961d7c462878f0722041442e8833029214b448543ab80ba0c043f281a1093600641d5811f03ba2f7c12d8417019a071408c8915022e0f1c1a189510ebe1da438e43ab83ba074446643438252476a18dc41106ee0f3422b43018192013424e801b12d6271c20b830106ee0c6c51b88df08ad0c6e026896b00ba0c2e18a81dd04b50c06026896b128a0c0445d80bb03a2234a180c04d03ae25aa094c49d00361db41e790c304ed0326026805d0f6a04a45ef83ab18360c043e7896b0192077402e87cf062a0c6c208894508b611741e883810616234a18dc05d0f9e25143ae8735093a126c00d801912ae102418a845b06420f8c469811b063624041bf961304f90c6e1d6831b08c20d9c1f4892f04460ecc22e841511c60e4408288590a660d0c0d180cf11762634645899a87d3584c1d9c381061702ec45d40c98252013402e83010f9e25ac3da83ab18362f7c24e801b06ee0324b09827d02f70ddc20883cd08b103261bb805d0f9e127400d81a10392076c0ea88e31176234c064817b12ae10441e6830b08ad05ee3ae846308c20ecc0bd855f0ad613e44cd4301931e04a4026896d00ba1ed41d58c1b062a1ed402e81290756306c038804d12da0c0439885f717be0ddc1f445f7893a126c1ac84112cb9176e231887e860304a402e87b50756306c18085db0c92278a2edc05d02521ed42ed4301825201743da83010bb7108c4f14301920a04a44e289470e2e0da4026896d00ba1ed41d58c1b08c218342fb89b303f6278c31789bb08fa1704021947d107220ec43a8857080e176c498866506021ba22fbc12900ba1ed41d58c1b0c76278a217c35506920c541f4c1dd08b90eae3eb87d1138904a602e812902fa263c3e8898a825304a4175c759058705f44b84129809a01744b687d112d2031e63a895c809b017402687b50faa2ddc0948c7512fd013602689c900ba0b0c21289c506de0bac4d9890f0bee118c230943512b211f423d898f008618bc324887f145e29e4063894685d7017421282c305d6243a17ec6270c050bae161805d084a17dc2308790858701344c7817d88c63072063c613044a0e84345404d80ba1fb4063804d02fa0b0c5d289a521861bdc94382ea8587031c02682c3194a01743f5898a82fb031c026805d02fa0bf4a6e812918ea260217ec05d0fda0eaa175c2fd05d505f6063804d00ba1fb40be83ab934a56ac1f482eb85d6268417bc2f707550fa602e89a505fb19144ba42eb8ba223e400d800f2492180c10d893d05d6268a0bec0c7009a0bf4ad580c7009a0bf40be827f07560ef463a83e90c1a18b4217892911f60dac19893d7127d10be38c8671085d0b0e231872305862354271442f91e6249c4bc82d906d6088c0fc85c128410fa606382fd02fa09fc02683ab18ea49244bb83bd11e6249c49b860306d60cc430989788757320431c8ae685fb013402e87eb08ca118c094892d11c22acc1ff89990e72033c17e89af19021c8447f915f24760dac11182dd117225540d4831d074e214c92042fd80ba1fac4bd921311fe4f5c1b58223128607ec4fa417d818e013463a88c7018e013463a8015092a022c0e9817d12210bde3438c7c8587118c2a58c4682df1194230897924ea23ca026c05d0fce109400a849511a617dc5af8b7716e601344ab876d2186022c0b7891d03a605f61868073014905be24e801b2b9901365b9805d084a1f9c24e801b071a1d7c1d382fd16ba01341b5836514f225141f4827a809b01745af831d071a10945bb873711c610042fb804d247e))) (q (ReplayFast.packedGroup 6 0xad640a831303ba116c2df87a70dd1052600782c312fa052416a82b5086225fc40a805d0bfa25740ee845b0b7e0f943d38031072117f63ed82dd130251c44934431858625f44bb846308c2031c3e68821101256d44ae898111060b7443a8899124e367c5db855f12f213e4b4085fc856b1ab415a897f018e1c4c3e68821101225744c082dd05c61d74201892712222edc34389790f22186449b95b3077244cc691888329c6226432c87b882930b0c4be83730036003c00a801902920ad44bf80c7104220244ae8981086256944b8832788c61cb4193443188061d7406387cd0e2611941df843110ca218c443886f0e661dfc30689710cca113a15ac071091e2054393868510ae017459a89810fb6257418a81dd08764c7c15a845a82930b0c4be897712e205240cb897e82930dcc00d800f002a006406387cd10422024ada895d130222343c38403105e24dc2188149077e569230dc8d3076e25121cec60d08ca1184393861b0739231e38f8b35068a55f2459c3230e561c3a455c6cd1cfd223e1da890c91130d34565487f8ec61c7c9d7487781be324c3b4485d88ca1184aa187b912461a8462e894090b70e844368e7f1e622184359959690b327c413d485788ca1a142f8407b80f6258c4b587ef12d115ce2b98add12c5214e24e8c7090a30fbc55c484f85122a4a38ac7290e3e276a308c7150c221cca423c73b0e7a320a421cd031afa37f46bb47998f32232241dc34d06b2115241bc71f1669065e231819690671ca459a439d8c060e72405c80b223645748cb480ba2b2442489a47f388c21b7423d45678abe159c2b188e50e7226723f2c8750d4222223e9c98f0cd6262a3c8c2110f211f1e24e848f0d26512434c41db83b647aa3e2c6b31e49182e3058904873b0e7447e89b70c4226e231cc63914f50f1e1e3839d11f9186e939861a8f4b246c1e18942871f0ff49bf838e8f231194634478f88ca118c1918dee838315dc0e046398c722a5a3b6c73b0e7a2092188c311133119064d888b50a0a265230dc61b136e18444d7461b8c36183c30a89b08c0f1904303422b88ca11841154769915e260c28189848eb32074405875581be1c5e3aa87171326141c4cd4755916622ec28088b081bf126c231849508c213e427e80df0b011ce6231846101be13fa39bc46308c213e21bac37506da25aa38ec71b0e26251238bc5050a06269a353c41919e91036353840c845308a4b02438f8ebe0ff41d3838e809b0134063896c8193031c06489c88c0f127424784650c0e1c8410586990bd519b6336891f122e246a336cb510cde19b44d9470b8d4646f2329c3730ca519c63a5870e8c730ee41d3893286830dac31c88650c6a0d044ab8653848a495c87d463586d618d21a0c36b068208944e983a712a518e6443883d21f6091411289b88c6b0ff41d389d28c270ff41d384308c1723b41dc88f08c0f119457243c7878e0e7431089b68bef127c9494579882e17da2b9c585194115c63908c248a9b197c2a6453582b615e227dc2bb162513ae14f8a5a8483188412044db8562560a265c3812b85124e39d8b4c885f0ef45df42a98fbe0aa21efc821085d0e263e995bc81fb0e2407e41bf837e0f7a22cc2fb1e2d10ee40c913a8847136c27d40c78ee6031a1f4c1871c950f6628e914a876732343d2439190423efa1a1c493184d0cc63299330864319949d642fd89464fb2154c6ad18c9096e09c8c72839f068415441298542376a066c46508c218d2063c0c700ba0e440948c5117bd031e063805d072204a45ef80cd04b504a609481cf03ef11840bdc05908f904a60fb80c7025203241a188bf062a116c17e817b07a2252405d88d685fb032409480c706620d0c45f81f7062a0c8422d81692aea0f3c1ec88d705fa256a1a1c1f7018e033406381f707662fda198c1f7018e04a41988343062a2fc422d83b307a2315a1a1c33103ee0e4406381290192271c45f88e7062a105422e83e906860ec21f4c1910b790cc60fb8391018e04a40648331138e22fc4738415062a1a340cd83438ae614144cf433183ee031c1a183b318ad0bf60d181050a6507de0e7846108fa01740fb87e305fa22e402c81ce85fb07dc02e80c907220bf455987e32c810c4628288b883ef031c02e80c907220bf420b812903ee2aa4188845d06920dfc19883c788ca1184306839d0c0e26e21b1c031014d0c460fb80c704db127400d831083ef031c17f8391018e017406482fd082e1cf4094845b08ba0d140fb80430152029c13693d483ef0e44063805d01920bf420b812908ba0ddc4a2871b08c211948e989b9009a0dfc5a38225070222ec1ce836308b60e7c53981f7078d073e1c881cf12f90cc61c880c700ba032417e8417025211741bb8945070222ec026837f168e0d8c22d839f06620f1e5f19575075702ec4694311861209da0e7c05d039e1f8c4bd42fd938e1f8c4e141cf8722031c094805d039e0c444f141cf8722031c09481cf075623cc17e897d12f20dcc5998315019a4a1422d83b312220ddc1cf8927066224da1d9c49d0036430c3b680cd04f50eae1c889e300b9073e06489810756003c00a80c70252073c1c0805f019a02a4ae3949e87572fb40634391818e04a40648383072231d40e789808723031c1c1873b02520324232846107221f1c22c834f06aa105c20892e327ae) (q (ReplayFast.packedGroup 6 0x123c24e805505d223cc30389770d2619ac6e441498416015416a8148841704144ae810312ea25ec3fa805d0ff625f41b7818708ca006c0078463002a006459a8a6b0f1a1c9c395839d12ee24dca218885111a212441791cd1222082c4a6826f124e0b8450c91d5076e237420d95a48417510c446882f074221b47988e7f2c4206720a4c10312ea04144ae897b0fea01743fd897d08ca11841918325068a0d4437e8055126e253417482e105ce0e84479892712220e448e9819d03e2099c5b5864c820b040c4ba801b001e005400c814902de089c20b880100ba08ac4bd820b064a0d1402a894d08ba115c36a81c503a21a4468688dd020a5692115c0710e2a2cd2113c149020625d44c08227102e01743ec95a312f9089e4c0816f0292040c4ba897b0fba0174409897d0586089c1a78a0f0a0e22b2113c1491302040c4ba897b0fba0174409897d048209b449386a505be0b6c4798911072208ac1048979126e089ca21888310ea22642fd86f12a8509b60a4816f020625d44bd87dd00ba0b0c409826c8587123c00783e707ca1e742258075263d09060a48981020625d44bd816f04820f844bd87dd00ba204c232846304da36243c6426d942a2c32120c1491302040c4ba897b0fba0174409873502de119423189270d4a362488f8d8514d61e3401891391f62442412082330456193439393990be2097473c424192fa25ec23088f306623544111837306920d540f88455141e09040e288ad1072102c46e420b90022cd402e871f0fde25f20b7c2ff04d905264bf80c702de201c0818975161a05242308c8b12e105264bf80c702de201c081814882df25fc063810312ea126c24a80df0afa25cc0b78b1712f226044ba8563103a25ec35091930a0616a445681d7215505be4c0897501be25cc2b1849b092a15f44bf80c7093a123c0a4881d12f6180c31489770d2619ac8c885030b5222b40eb90a882932c5c4ba4103829205bc189897d0206082c1b489370bb625c2105c97d12f626043eb805d0722006c00780150032082c4ae830f03ba20641bf897f0e261d743998883110a215444c886f251e249c2098455073e1e043bf866f12220f3c1f1894d2b4a10240969282841725f44bd89810fae017421282c3104907061d083a3126e08244884103829225ec0b7831312fa0e4400d800f002a00641c387cd0ffe20344bf895d0e260dbc3998883111a21544178307077e082c1a5834706f20e1449b88ad07722a0c05d88dd2b4a15dc0e0819b129a040c3af83fd25050efe00d800f002a00640e981c72b4a23741df89ec860f0b5418382fb1222249c1de88c087231194230860d0c2a49cc4bc420b862625f40a4897b02de0e1c406895d06de1ffc3e6897104160e44189897d029225ec0b783870ffe25fc389880d12ba0dbc3e6860d0e662214437888310aa161423284630e5a48ec4a6875f074e56fc1fe968d2505082e4bf871312f61274247846508c249cc4bc86150e66220c445887510e210344bb872d089e17bc1058698881b1184232927312f219ac6e191cf124e07c497b4391845619321c3c05d0fe2257418781dd06fe492a189c3131302201406388c712fd0c4e0b78387062625fc40891f0862705240b780cd12f625e435085850ee6031c3e8875d0c0e207c4bb895d0cd61c64307840328e6226c44f886f10fa1dfc3be86d7077e4a920b7c14912f6161423088f302de25f4189897f018e1f3440f880512ba2604174875d08060e4430189790d42185c36d95e522f50e460b7897d062625fc063881f12ba20144c084030eba23cc0a4897b06d61f341c889d310c2226494787b9124e0f863508bb712f10e460a4897b11e60c4c4bf816f12fa031c40f895d100a26043ae84030e960e4449b874f0036003c00a8019073e0ef41df95850f8e2444ad2821100e625dc328866b176e249c352806b1ecd0e4606387cd08c61c6c1dc8a2d0a5a138c4b8431382de25f40a4897b093a006c408805d118e26043ef895d03ba0e0cb0c89f304f905be479814912f6006c00787430c4205bc32a8977062625fc1c8805d0fe21f5c4ae898103ba105c1f08407926e086c811439192f61f343ff95b51302180c44187e512f10c4e4bb814912f6188424e848f0ee6031c3f1866b0d260c4c406895d05d2187c89a891100d60a647b0431392f6260430189790d4246f20b7c16f029225ec02e80c70fe21f5c4bf895d13021c9c0ee8417166a0d1415ac05505aa11720b7c14912f623cc3a187cd056a257440c880d12fe260438990fb0eba220c442889910de4a3c493841305fe25fc0ee814912f60c4c3bf86650cde4c7c488816f053e1712189c97f03ba052424e848f0036003c00a8019073e283c9c9805f06ee029c054893700620f1434c80732b490ad64798149056a25fc161c19712e10ad6212874312f61194231877321f62094446882f0c6a253491d816f8e5a25c20a4c14911e605bc203897d056a1f344108815101225744bf89810eba0c4c31e8391081a0b0c49342b5829223cc203897d00e20174063897f056a25743ed8981166a1ca44b84407903656aa1c8c0c70f9a1c4c2328463113621bc4b8872d09c6113c29686650ef90b0e23184610586367a189c36f018e1f343a1846308c225dc56f8611110621d444c84071b3e249c161c55f09f211644b9856b11b9) (ReplayFast.packedGroup 6 0x61c0ee843b056a01d45f88103263e087418782ff03fa022c05c8f091d8e3b74a028eee830f01ec8ee87ff0712059439e8763045600640c3839f078e1ebc8ed854f0f65061e03d87ff0ec60e2439e822b030e082ca1a83f0841701ec3ff8148830f01ec3ff805d02ca1d8ca7081871e6239fc364898a80f7061c1c48165035e1cf43b1822b019a123c00d800f044e016c321821d00f6082c16a80311ad2029c7d9807502962f0438088c313160f1c4558f30841701ec00783890e7a1d8c115801b035e03341138643043a016c0b2848f041600c46938d69014e3ecc03a814b17821c041e3420b893a006c10543c78aea252c447893280f703340d782270c96016c0c3838902ca1cf42328463078e0b54187805500f61e3402e43c7891e003c0188d69014e055c03a4227918e0e2439e876304560594acd83bf030e06bc24e846500361184113864e877f1194b1141878712061a1dbc31524f10e260b283890ffa0c3437443a1926a23b416e8922873b003c1f780732a210e261d08165073a1d8c46183890ff61ffc4ed43a1873a0e243fd87ff07421ca44ed43a38c3625aa1d0c7ff02ca1d8c24d848f08c61ec42748554873b0e243fd87ff0e7a0334232846308c21e343cf847d00b22984457898d0a0e26121c4c1650ec6126c24783890e3e286c59a87a907de327a1c4c05d02ca06bc39e8763045603341ce834f00b2016c1d083e507de01ec1c494e112710e8639e876304561274232801b001e11843d587af0e521c9c327951123a601cc13e8d1317e2476a1cec05d019a0b54184805500f61cf417a849d08ca006c231846108fa027c2df87930a9e2fc49934165835e123c0b282d50dbe01540818d2a82cb0334230816500b611f21c4c8d111a61fc44624165819a11840b2883306a60d1493b81f72afa29842a48716869f2f0c0664165819a11840bd81af093a119400d846302ca178c3478b8482cb0e2439e87630456199424e848f08ca12540fe834f00a64eec0b24391910226ba1a7c73d0ec608ac1c481fd0d121274232849507224ef43cd87a7068a0d3c02a805d1cfe115c196842912690e4639e8763045607f40b2c3870d121cf424d801907de01cc426816502ce06f40e8887f023a01ec1928a6b00b90e2639e8763045606bc5ca86650ee612742478465092a0db45358b1f277601741c490df217a39fc0a28429119249e44af438988c20dcc86b90bf070b12b436a84ce86e71684583436d80a6353a0d7c49d003606bc3fe9471045a09da1a8c1b708c22a3c376809b03e63c4c78495c51e1508b63449250835f1cf43b1822b019a118423f805916420db4116883325c606bc0818115036e0e141a88372870b040c39e876304564b8c0d7836d022a06dc0fe88330f2a1e8458f805d070a0e1e49c8702870b01cc426816703a201ea1b9c1fd04fe24e4035870300e63d821a8c0ff130d08b60078015003211841a8807100aa08b41e38dc500a61994b10962f036d0db638f87fb14fe2cd21b4c49d00362e121b3c49d003629ac3b3931f06630bd413e431392da24d41e288c4860f05446d44241879e0902180c359069e29aa173c34f0af10b0e24d8463092a1184b4542b5868a0d3c15a426d80f620ac02e426786ce1a2a120c3d100e908ae23284631165089e8e9827684170bec13b41c18e260dbc895873283631c4c1b78a170e65061e24e801b28e209da0a4c1d32b410416039931e82071c9c59a40cd820625d408280cd0382082c4ae822713021f8420181b100ba0e7c407897f030e0ef41dc88a1122224dc417940d029223cc1b58434844f01c411541c1819a01c408281030382089c115c803106e0132113c103041625d20e0c95d12ea26040e0820b92fa2c344ba846112e2322c58841c18fc20174407897f03620e7c1de83b9074e244449b894d281a23cc16e826f124d06c63f0805d101e25fc0c388a1105e25c40e0946f034206b40d888dd291a22b20e0c36b06da23cc45686472aed061e6cf83890abe158c46e873912e50336082895d020625d44bd87f500ba033441489810806061c17482e105ce23cc493891107c209bc104894d126e11643b081c106ca23743dc81ad2b29061e0818975020a25744bd87f500ba0334414882b0e3e2604201818708ca118c02a8a6b0f1a1c3c3ad87670f16253442d89372a9e21da0a4c1b12a9e22b2066c105020625d44ae897b0fea017424e848f08ca118c0a4897f105a089c06686650d26181c39088f324760dac4a683a70c26218c43786ef12e214b418040cd844e0414081897512ba25ec3fa805d029220b44bf846508c6033430387210bd630bc479923b0c1a18a40f8836b129a25e430982252b022192066c2270292082c082810312ea25744bd87f500ba20b44bf818708ca006c007846308c225dc3358719019a23cc1b5861d045609044bc91d3124e0ffc433894d24761c943a58406848325dc4bd88f30c3a17d42e082250ca250840fc891105ea1c2c49340cd829225fc4bd866b044e082c082810312ea25743fa805d105a061c06689790c1e08ac17d89271b861a8c43a887b0db108ae23284630062447489a8faf0e961c3c79687bf225d089e0a48105020625d44ae897b0fea0174416848f093a0b5417482e111e6249c30384210d2600c489e420b820a040c4ba895d12f61fd402e882d12fe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18fc4a3821b0ace1a844d981fb21ed05be02e80c91352118c230817b133a54140b7417b8192017428089a882df141c45e415f8936123c68a85590f09052645288f68193013c2ed805d009e272c066846108f611f4021805b02de07dc06480c70e3a1f3440681491292250c45488ed128a1d74a548505110624ec44c907f10ba103c46c414980ba013c4e580cd08c211ec23e804300b605bc064860d02be0f0c0a482d505fe0c2448487a5123a23a4111865282bf07dc0bd815f117505ee06387cd08c211ec306847d00b607dc2319443033a221443784e909ca1cb429685af0e6e19041c8866b0ddd052602e804f13960334230847b08fa010c02d816f019207dc0ee839f078a0f0c08392770292017424e848f11a6247419380730d264c7a0a4c4e50a96052445140c988c207dc4e58463138a22f4282899d156613e49fb80c882df18340ee831510420f7c317863b0d1a116c06380c9137626cc5aa839f120a0894133894682bf118c27484e50e62152c1d58944809f0174027841702be05bc0bd880d03b62acc0638197933a271428288bc82f7057c4ed4165917219ac45a415f809e017440380c7131d046e02e898e809f1184066804f08f504569688198809f013c02e81dd022a046c0b7931f02ca057c03988c882bf0324410815e82cb0174064804f019a04540ee816f06c6016c98f811b03ee20844648073131622bc48988f505ca03ac837415f931e262c33789128237013c02e80c903ba126c247811f0ab6046c2248bf9075d046e24d805d091e047c2ad8115009e0774007931f00ea16e408d83dd06ae1054161411b819a07dc49c4115809e017406480cd03ee20840ee849d091e1a4c34c85e306120b9c1ee81c300ba178c1738309093a126c23183e300e6067c41d815f285a49ba027c0cd03ee017424d848f0aa6013c4ed410786964bfa027c05d019211845e18107009e1d2c23d404f80ba03245e1881d00b6045408d800f07061cec24e849b00360b9c22a8165032e4c7c10d817b0ee24b8c6e4804f0cda353c1f1838682f7123c007824082cb12742478b9b0c7e1a4a08dc05d093a123c00d800f0612026c04a86990ae2087433681fd03e63c4a083c0c90936006404c8106822b1cec24e849b06461c949718771079a212a083c44b03a2071408b8798820718fc066407b8036003c10d951103fa0f1c783405d8ee6126c247801b001e125423080cd00f6041c08a810300ba320c2b9884724ce191417b81af00e211fc924822d043607f41e383510cfe2c7c86783731cfd040e083807b019a2f0c02c81030f3621da081c0cd00f6041c0b2811504da2f0c02d817b001e1c7c0cb963302061e2c08d419788ca18fc2f5417b820e01ec08a816504da06bc0668bc300b6065c0bd849d0036561413d83bf093a006c198839c835f0c943b38102832f214c0bd416582f6127400d8851019a05ec24e801b0fe6065c0b281af00e6052cb854105861a04120cbc0cd020e01644078196822b05ec1f38209022a205c1db420982f60f9c0e880cd00b60c3c1bf836308b60c0422a411582f60f9c0e8811505aa116c41d82090602067c535420982f607441f3811505aa116c409810700f603341b180590ea904560bd83e703a2041c03d80cd08ca006c007846100aa05bc22d883b102629ac98f836300e60824105845506920ddc10a83bf022a5bdc0db422b9c8a3aac72d80e51c5d082e0f883bf1a1207f2104c05904da126c231849508c20d5c20a858109fe1c5a0d7c46108fe1b8c1b1419f868a015416a845482f7041c231817b1832344a0cbc07b0ea905ee066846102f6041c03d887682cb118423f86e31ad1052628288ca8237016443b410782ca082cb68814907d61cac19f848f259a126c00c816504165b440a483eb0e56065c19d834d04561d9c08d81070f161e620b2c10704165b440a4832303a601cc0b2834d06ce08aa0b2c20b2da20524039854f07d6074c083881504121cac191800f08c20ce4a24811502ca29ac9ab931e830f498c7a591e91e6d05962498d371a72371c9b18dac820f082cb68814907d62b2c02e820b2da2052403d8377020e0c3434486e88293033403d820b029206bc00c800f032e497c24780750e56126c083805d02ca0cec1a6822b0ece1e2c08d879882cb082c00c8149019a003c0cb925f00f6091c0d7810700ba123c03a872b064616143b9849b08ca118c1eb879d0f3e1e3408d873f030e17ac0cf81650b66244c54e8842833f493c034819e835f065c92f881518ea06bc02e42478416065c92f895e844f192459041498292082c395854f07da127400d885906462224535420b819a118423e820b0a9e074c06681f70936125400c84610086016c23d8c930b7e16e430687cd102a2064408822702c62134acd82b5023a4af4192876714d64b8c1df871103fa22bc4c6895f11ea262c1ba82e9048d0ad6066805b0416153c0e9846108f616fc40a8227109a566c40c811f0b0a1dcc232816908360f1c73f804f056a1c9c2f8853f1b2629aa15ac3c72b3607f4af79052844f119423183ef0f3a566c1df8d3703fa1e340278d4e841703340fb9439038506be4c8898d0fb6257a0c3c46108f611f402d864e82cb118404f847c82071cec38f92e280f7123c00d800f002a1254230873d0ec608ac0d7860d02ca0e2403d87ff23ba) (ReplayFast.packedGroup 6 0x31e59d920b185901ee073806e80bb28142ae404f847e08f4860404d84ee48cc9f4401b889620b200cc28f15f500569688532801f003c1a7805b0199003e06681f7009e0174007804d003220a400d80c700f61d2c247849d002a1a4c3b6846308c2372497187bf09f2037c3b440198036031c02e804f009a01ec3a5848f093a0054007869308c611842c2801909c616bc0668bc3151e21a426684610195006602e804f009a01ec40280190036031c247849d002a003c349846113162644066863317862a3c4c486a11fea512c8bf4019818e0174027804d00f61d2c23180cf003213a447a40cf809e037c4af4019801e031c02e804f009a01ec3a58463019e13a400c40cf86d60414067810308ca0174027804d018e01ec3a58463001e035c414923b019a18cc00d876d0f9a0154971875b02360c740af83a70292184c38c95ac8293100400a805d009e01343e689a1029226b20afc40100ba013c02687cd137626a40a4c1ad2449046e20080cf091e127400a805d001e1a4c027804d0f9a25444a981ad0aca379c9124105818e0174027804d00f6118c230810309f211943a5800f01ae20a491d8015133225844ce88f7132a253c174840106d6219a081c04f00ba003c02680d7105205a4063807b0e961db424d8463092a11842bf87bf09fa0d4c97140d78036031c02e804f009a01ec3a5860d091e127400a800f0d261db43e6846308c22014066863303ee2f0c6e4804325c6040c3ad840f01ae13e42af85af0f76138c44e88f50032257c4c4883d06d622da06bc05d009e013403d8805018e0414066863303ee2f0c0218103081e183400787cd1332258447b899701ae22c2082c05d009e013403d8805093612540b484ef0b06161400d80c7091e127400a800f0d2611840668bc30c6607dc02181030ad645d4af291908207031c306800f00ba013c02687cd12de270c48389bd117e100406bc2e9044a06a4923401b81be035c00d40df818e0174027804d00f61d2c0bd40d780ba003c3e9407b801e005402e804f009a0334416882503ee2acc320800f00ba013c0268825002a03344168ab303ee01ec06b81650cd6590a06bc00f018e005432785f500ba013c026882d0b0a035c06f95e5001e0174247849d002a1a4c7508a8f0aba3f6206fc00f00ba013c026882d0b0a123c24e80150d2611848b38e95151e43347e640d788c22ef4066407b801e0174027804d104a03344168ab303ee065a00dc015130d003e063800f0c8a0332007c461019a11ec2318461001e006c27c80cd03ee22bc4c685051305006e2af800f00ba013c026860d13b6202400a805d009e01343e6898f12be261c4c689910e320dbc39988971b3d003e27280cd08c211f402181f700ba013c02686e30dba18bc30682270d5a0054231801b104e16142da854b0b5e4c7c27c864102f6123c00780750e6255bc03d40cba322459c9488fd880f701ec02e804f009a1f3413788cf0c160e8c18995b506d6035c445883f048a090c0fd83a080f7013c02e816103a9006e02e804f009a1b743718227093a126c247801b08c620242ac811f00d213a437b873100f64c7c082815d02a62db203dc015009e056c0a7815923b601ea00ac0c7002a18ec0664015818e0054065810300ba013c02680cd105a26fc0fb8ab30621005623280150e5a118c065923b018e183402e804f009a118406681f708fa190c31f862b008620b455980df02be046c0a4890082bf013c304411b85d20d0206fc05d032d032e063805d009e013408188248033262c174895e802b0174027804d0eda031c2328463019a190c31f862b105a20940fb8ab3188a0054397878f24761d6c00c811b01be25ac48089bf1176266c4ab89b906d6032c18e863507fa089490640df8f221994063805d019a190c306804f009a1f3406f88f111de0e9c0e040df8e261e4433282110e5e0174063860d009e01343e695b3110a21bc3bf839f067d0066232805d009e013406380cd0c7e209423180150e5e0da200ac05d019a013c02680c70c7e209406f93b300ba013c026876d018e0334321862b0c7e20b441281f715660e2c06f815f083a0c9400c860d002a11842bb847d01c6010c1b09645044209bc4c7898d11ea244c172865282bf1074192801b002a0064118923d2765037e02e80cd009e0134063863f105a127400d816101be057c0b78e7e82bf058402e804f009a031c066863f105a127400d815f02df0fcc1fa807303a64c7c17a8e8682bf0174027804d018e18fc41685851e621184aeb95e52285037e0b0805d019a013c02680c70c7e20b42c288250eda118c230866501be39fc029926f0f7e057a0b0c04f00ba18e206fc05d093a123c34c80c7019a013c026863f105a161415d84db07ea074c3de80a501be1734afe8b9f08c2057e43484cc81bf074c0b0885f0b71032625884b31f81031e230847b0199013e02780df018e033406481f70eb1013e02e80c9009e126c247815f0ab213920afc48f093a0174027817d0e5a1a4c064815f01be031c0b78823082e006c0cf950f0036067c0e8849d21c61184507810724ee1c5a0cfc1d1001e0c241f18073060a54420bec04f02f7118c274416f82fa013a06fc0c9009e017424d801b001e12544d4816f138a1c8c1c182eb1382033465b8d790d3a201c3ab815f1376241406f89c90afa)) (q (ReplayFast.packedGroup 6 0x194233808f07450f9606a81c70c610e8623383f103ca519c1d041e580ca001c0a981e5260e119c032800700ee07941f1c0a70747054c29082a7061a4a7c6ac84c683cb0794162c0990745079601782c507da57440f242c5805e2f9499f967883c700c47f14065858a019487e81e308ce0c740a5809d27fa0f8a162c46707ca43f416243fd84b605ba1fac1e9246a33d420c8111003a00d416941e388ce0c7404e8467063a023c87e81e307ea026471543f583c6119c18e808f21fa3ea48fa846703c643f47cb83f1811e0c720f1c467063a02740f1438babae44a20f1c3f1071602640f1438b8132287487e8eac83c743f4739400787ea078c003838b2bae40821fac46707cb027418e41e388ce0c7404e83e508ce0d9c1c5800703c6407a1f2c38b000e0e8c04c809d1c6d001ea7c846702de0274003846702de02641c583e50cca5a541ce4007815e0194233816f02b20f941c584a52bae001c96690c687e300bc99f4007800e224a1f7d4631f610f96a7c846702de0fbc04e83f100ca0e2c1f28d2702b2224c35686cf2bca121c2c2879f089620a4416870d07ea32641fd43e587e204ac05783e487e301940ac80990716129465f93fd2d2a39da1f7c46702de014c1c5809d07de0fac03281590716023c7d68cd91692121c6c78fb087df02641c5802f03c60fb699f8e7687d700c47d743e58716078c99a90c487170e8c256962b05aa078c01881e301320e2ca8095d11fe90e2e71781e5a5de3afa0f1c06502b2019425282a727f60034ab381e18cbe55fc0fe41778d2e294c34d40d582ae36a2032c467063a027487e82c503c1001e01784ad29b60194003944b23c615740f281e302ee0352162d5d70715035616280d50bf50f8eb47912687c307a40fe41e1ad2a02740f0809907c9078604c84ad07c2078404783e287cb12b404784cf1c4a5b8c73c43e3a90a38aa1f0d0fd1c7d0786977802f00c602bc00391e303c20afc5268ebe87bf1e6c8318b48879b1b5476143c7a53e4b021e2c29f03d24b84108808904f10efe9f890c0876f00bc9ef84ad075f535c89443aba7be3ab21d1c46706390e867d78e2f23ea3e721cec0311c490e5e292827887271e0c503913087235994966438ba8ce44a21c4cf2325de3b521c3c4c517a50b5e16b8baa86ff0adc362437994420b9a1b7c52106dd0dd629082e686e7197c15296e486df05542a6436b80623fba00cc27f186200621b4c2a304950d9e994816e832f065c243842b1a4d0d8636687c486a70ddc19b4351872a54bc13d808521910d3e5478f9886972a3c7fa4341951e3e7219ac28101bd0cc62d494ae864f024471840df826e037a192ce2f03ea3afa191c32d01d60312190c4a70cbe47ea18ed4f902dd065e21392f882fb1e7436e869882df0594846946302ca05f477a816f1ca234cc0b2819680670e5c13d400f801e00ca102c00f04090c4e007833481b3003c06c40e1801e0382188c00f14210c360078af481a3003c0684309801e5bf2182c00f25b90c06007941a85ef003ca1442e7801e47f2168c00f23b109e600784a0803b003c00e424187260b4413c416582ca09040608165048201ac145966120e10916a508d26835f575c780416582de090412282e7048206bc175816485eb346c8524165848209140b28d3311261ae4123d381214509161228241035e091c175c7a705874f0444995e50d5a161467942b5856e547a123c4ad270241a4a7f90a2848305f40b78e070586091a0d7c17d04820ad40d742e7a0ba396a15ac1651a6601a444986b92dbd05960b781651cba38849b980b8848b2a4c8374241848205f40b78e071dfe091c78080951d8a4dcc122424782fa091a122d14d1df9090615a817d02de0b9c1758241048a34ca175d4b920a50b9e70382c3812a3b1425684cf2dc63c0215ac17d048e06be44981af04db52e4693426796564142123c4ad1de206bc2674245a9da518c8404241a9da393a113c6b32ac9082eaea8e5a840734d4267417d82fa026c0b78e510406388425982271cb905f610180a7003e082cab7817d04063df4832820b014e007c120906f2d6641c2120c02f00c61294153865f2ad214cc05788930d5a1a64b8581e1000d06a635686bd0d321e6c243417d82fa082c12081a8833f067ca32424388ea0b4a120c4a5054e197c44986ad0d821b5434c879b217108b612e92ac8417082c1164231a41a1bfa105c2031a425214105422da0ca080c7be84ad20e2089eb7184ce8417082c84342258d9a14a2110c52324dd086e5c5807315350846839827a84173e1497790a2840702440468d2102de080a104c6dd276d080e72694ff1cb9020e0078023246a33d40f48acd0112020c57a801d0ede137ca9b41fd8cbe2bda0fdd7070a6507de26681db8b0a046a0eac1930071070ea428ef8835f1b045958f00835b3bc49c090688353224c0cfc6cd154905beb4a8197211a05bc9ac8f80832f41940becd2129fe42320bdc789277105be0bd809102dd05ee048926302f609fc0fa832121161b7c0be9055051a41d432f957f2b4e421a0bec1f506424e94845417b83ea518c844416f80d6498a0b2c09528d239720b0c4291811057e3988379067905260078afc82371e6c082d3c119e5040e396930881bf0cb4b04820281af00c47d540cf86f20834a9d40cd96865812065c30f1629) (q (ReplayFast.packedGroup 6 0xe1202ec00705861e6c03084ad112653fc1e6404983c60d9c87e841b000e01dc02481f3049e07c42568d75224e35c403e404980ee001c02480b900ba47ca024c00711260124034824f083644a4073814126e60ebc35e8d2706fe121a1b3c1e3005e01dc030800721fa0d9c1d580b886cf018412784ad1ce658ac9e68eaa83c7078c00383e3080e07cc04b846706cd101e0f1800707c643f420380b928563f92203d3a5049d0f8e87e81e3000e0304030824f199a38aa0f1c38503c6001c87e8893292e001c03586c1050e45521ced62b073909b60188e2e83c7078c33284ad006258ac20641e3870a43f413681e2809300ac003824f0bca11b40359697009109b6127840f000d0186003826d01820f8c1c2811f04da093c0038061095a01ac13f840704ba039c44986670916512ca79850f2bca05a4281935b022d101e884946487c70e141368665000e12b4233962b026a05bca74838f01ad09b6003840720ba101c136841d07c510ee2038007070a10740a19126883b41ec1364407880e09b41c28467000e04d40b7811f01ce14846fd814105d64cb2203c38504da001c0a080e702860c741278407075f54e48a8431d8d72224a136c31d04d90e16034800686970ca49cf426d84da0d2c20d913886970d2c136c24f229a0ebc003826d070a107425c9134883b0ebc1c294b322710e16003806905d60b0c3cd806b154e0e14a4b426d875e0d2c1369137000e0b0c3cd8385238109b600382eb296609b220dc4b9000d0ebe003936f095a43f41d7440faa72039a1f8c4a32c050e263e685bc82071474a9b4007a9f2119c0b780070712040c1f8809f08d6386a1f8c007012e3b5a081c103000e0e241f88f668713040c233816f0712025caeb8007081e3b521c4c1030062575c00383888207001c20d843b1dae10747aa824f0206179444986ad0542507a20ec43b0836001caf98ed6880f45341274103800e33143328053049e3d8c20384a3089e0ab444984b50d5a1b3caf28f5d1ed2161428d944b27ca10742e68169072e15fc2f08102889f001c7b180070842224a21dc24f0876179422784a3280e106c21d844f0946093c2f282a1246a33d432f83730d3610643d082d3227a0d24a96444f889e106c00390fd1d9d113e9e6824e8877106c233816f000e10eca15846b1da510ee00394631c2e027c00394631e42001c9778ed2886b002ca7a43978cba0e5a20dd69508ce05bc04980071c36025ca808e0a876f1b74a8f424f849e001c1db841b086a57147894435876e001c20d90fd1e1a093c78a84351e1e4f7c01783091d8d10d600383b708363c549f8824e8837093ca01841a8863197c152952e8837106c12783b7000e518c70d441b88620edc12784672966224ca7c816f013e106a218c3b7049e001c21888930d72097a218c3b7049e001c210846708624b2c0b74431849e52cc1db800701263b22210c6b90da63c921dfc743104d097e12f8e1a847708ec3a38624876f093c7db938108620efc2108435076e093c9b984ad21e243dc28d81492956440221ac3b7049e10849b995a921fd10c67968421877e0edc2109463049d108673580951f3d0efe9c083bf049e4dcc1db8421218d0efe21883b7049e0efca3190f0877f0edc12784211f22431c18483be88630edc210967f21891086a59824e876f0edca01824e876f4e0412784670862224c35c86cf00d2047c09a80e7028205bc1db8421013e3ab2210c5211bf60bac74543b788ce01a409a816f0282039c12788930d9e1ae421884ad29ae121c6938435076e108221ac5b52e2d10c6256824f29ae324444986b91d7e417489c4421895a093ca6b8431084239e2218c4ad049e535c233816f26c644a2210c4ad29ae024c7d8439388be4d72127d695049d0c76233809f0639093e233824f063a0e4c2108007012e380c0038d651c351086233831d013e0e4a20ec51b276e1264503440f800e12b426796e31ecd097e04a8ed6849f12b4233824f29ee05ba127cb2507250756262824f04be07521bcc379283d0e8e7f986bd1fe10e4e1d18393081e001c76488930837001cb718f24881f0e8c1c98467063a001c04996951c15102ea748f1e87e30d84449439387e20e8c1c984ad0816521485f440b85d609b21f8c3930746431444986b3218d0e4e1d183f1072612b420594852d2a39ca1c9c3f1081e224c35683a300d60a34693827f095a0e4c24386bd290a106a1c9c79d18d637ac6b2839288370bac894440f881e119c209d29b02dd103e1f883a3095a102c049840da90a3ea2205c2c30f4e1026a768d2687e30e8c9a5913926960f8e6b283ea8747001c1d183e32a023c521f1c89320f6588423383a3063a001c1f18f6307e2101e00384ad07d90fc636a962100a6001c1f84403a9d23d721ffd4e91da10fc66628f691692047c0a7815b1dd6530c79943eda90a3d521f1c0071ecd0e8e256948520f60e8c90390f0874741ec90383a305861e6c44986d522010e8e256962b21fd0e3e58e81412686349a162c3a7071d07969a180e6800f119c18e809d000d01960f4829f003e097410c92c90bce0cec23a834705a64c8498e92de800f119c00380990639001e23383f100ca001c0f2846707c5079616281e507d60b140f2846729f205bc04783a1abae3ec2162c2c500ca001c0a984a5259a001c23383a1063a) (ReplayFast.packedGroup 6 0x30d201fc03f019f129c15c9488807f0a84067805f007e486463586950bc217a401b852b2bce027c0e281dd03a22d0c9d8954708ee016c642850101c213e452a8564837b33e49cc8c9a81c315741e68ee70a5216543678570819f028c01f82ff246900fe02f803f0e761cf41548cc91bca1364745403f854200fa059c42f077100fe02f8c6b0d2a17842f4803f016600dc07091d124fe033c23b84ed076903863a892a10b6e03bc243852301c20b5c5be82e116c5038601b94792606471a059c0a3007f1a542f485e118d6017c059820724fe033c01f80e105524ecc1e494950b6e03ba070ce8b079210649e140b38d2a178418b9479247e17a402f875105523a2c05983bd0a4902ce08f83b880bf0adc6358deb01c2017c173835d06b206f4107405f81c2282415b86950bd2094c251957f02b6441437293f52bb211ec1068439088e028c059805e841b0adc34a847b2a8a0fec154820d167646dc8cd8f2d1fe5094e1298333045248d2199c253056e282407081bd0b4a028a168c56719e9094ea298a0901c206f405186650f92094c15484dd08761492129c2b7141206f405186950bd2282c3a941bd856e1a54aa28a090bd2111c04f847f2dda1f240de927f041a0aa41fd814d0ae906f63e48447037a0aa459d84e2837b111c3e4875306fa0ccc1fd8395023e06f40e9857517f612b41e18ae300d23d12070ca09056e31ac070846f0a5600dc240420f85a648d2070c2b71bd631ac17382b70d2a17a4070820f13ce4a842db8582841f038415b86950bd217846358751254216dc0778487014600dc2d391d126060b42070c2b70d2a17a42f08c6b088e027cb7687c9007e35343a8848128f20aa459d8564807f081c12991d10212083c070803e8a1b167c28643e582960f921f0c2a107c1031e30680c6810727a404141c18fce07020d8c7e703610fce00583f285eb482417a44ad8fd2158a233c7eb0a95113e2518a3e8423127c10842f9895a113a019c66300650596233816484530be411445db89464eea102cc67040917363a18ab48b8b166c9524119828e14ea02fc11900bd0b5eb1682d71659170654d8a890fbe2a7a12cc16f210902ce0108259040e02ccb1345a599ea00842b3c31b25b513fe214856680bf0084a5a805f06ee4c1226ed17327023d021f9c4dd09fd0ed62db92a107690cce19983f289ff038427f457f81723cea2bec2a12a3d0b36166857d0afe1694849430b86165c0c7c1458389ca112c2e084870b0630ea2e0c4e50b8115c662485711895170661e8c3e8b4f0adc29185838a4a1b4c2b2452398062e4c1718b4489c3148c27042f5a492485410b42cd85ea0b3484d457f8b32162c848457d8b5a346c2ca909c8af315e42c585a1223115e68918595222d15deac388248aeb0ee4aed883527023bb21dcc3b90a4915ce005961a8ae31f3c626456ba62a39fa217c42f1d15159e5f38bcb075a3032235c46b1e350ba605b801c85bf0b7c16eca9114ae0b7453842df85d20b8416f8a4e85d329241748a6c8acb3d949c091ac81df03bc2b28c4f0fe2301a2b2c7eb0fd21f8c60245638fea1f7460a454b8fa21fa460443b58a960ed22aecaaf294a2b14560454b92323b8462787d5180914ae3a08d04876b0ed4745446588ca3d1a10ec1e905420872294cee9221640ac098915088c744942318f20879b0f3473f44f99d1614a427c8f568a53051c09790468a4b3d349c0918c879b5a6c1e68f428a0702e47a342939e860a4c7a2450199de045a27ecd1d244231243ed8c0289f304cc77644e7955a1f5c558442f828205147ab43c9879221142178bcd07522fa21dcc06907710ef627183bd14a9138e05c8f64877b05041dccf5f2b963d5a154cc1109ce317c15487e318250ed61dc83bd17b60ed460343c3878616542c480691ead0f0e27180691e9d0ef61e183bd17910ee65b48b9707722df2271c5a127023d7a1e4c425178a211217ac3c905e9137e26d83470822490c1fd44db87f20fdc1bb92428973169c24344b5828a14e2250c5a32cbd127686082871d05126e158940a892b3d1c3a28f4c892701cc56a42f38da608e488682f31d05123e1d8958888eb0cb409b8a7488db16b42cb9178860f007c183446b890e445cb82911888cb461c8cd9705231d0926124806a88c7520c80e446188aa3e4c1438f90849312cc1468249099d084e369821288bb05149cb445988aa42ec14390ca88ab0a341418d26889f12bc2598fc881674d14059801c80670a94019441d84720a04953441b8172380a203c52b28a90f8e0a292d4879b04cc77143af89460cfc39887a10ab50eae3968ceb09d10e7600f9490870b3d140ac81e086cf0aecabf41e189460a9c9fd800d03c10c2e0b9830a864b09fc143957f1cfd0c7652682eb801a4fea161c14d0a990a4e2c58f4c84db0354053424fa4924b6a0f1c24f1cfd01f603e81e31d3d093e0cb93bf20cd078e03e8e710472398a03ed313223608f485e4061a21a3aca02ec2930516349a024c5e5283d001eb4a8061000e12b403e8077009207cc449805d143a1acc73b405d9d7e58ac73c4049800e01f4034807700920184175805d01724dcc0a08e8880fb001c03084ad00fa078c06081f3012e0c920f1c39d04d901f6003824f00ba01f49d280b880fb0184127831d274a38c202ec00700920bac02e8d270282)))) (q (q (ReplayFast.packedGroup 6 0x3540de90c7094601546c48007222a130ca2f41bd812e011a06ac0972252349cb8280cf811e3c92066cb23008e025c17d404788c603348c9804722323f540678f4501324e1474e40cf88c603343e68dbf007e438402392072231033623180470f9a06f406787b7041e1afc0668159164639fc214831d02b248fc15381e1181e4a7c0e287b2819b1afc3db87cd019a0afc526842f001a0352066c7cd06da39fc21483b9247e033460743b99776579c5d6436d8f9a282415d8157087602649ba858b17763a6c86f8e67046e44f45ac420f819e1edc0de84a708c6011c3e68055007e42f410781591646349c15381e10dca4a7c2909341065a0ebc0e283c316e20eec5e7420f8af2445c288820f096a349a107cfa7013239c4a77960a819f06f423180470f9a373c88f803f21ce033c0ac809916463a8c73f823705020a9c32f93fb03c20034290832d27fe0ebc57940cfa316083c96880ce837b118c23781bd06da0ee45918e7f29da3b321dcc46308ca11bc0de836d0d7e12ec3db87cd0582481c591807f1cfe07c40b481791dc6053c290958f075e50d41dc436d8f9a2c8c73f9323196200fc78541bd88de118c0de836d1cfe481c1f18f4286db06f4232846f0d7e1edc23187cd06da3b3414182a5174613763e4923f1bb10db60de846f08ca118c3e69207052632d4a3a8cb104a63b8a0dec4630f9a0db473f84dd007e06f226ecdb72e0a32c21b6c66509ba0db478590df1aa6094c271d483201d137601f82b7178d11be23180470f9a015401f846f164612b678d83cd2179127e290814f1a4e42f4ac783af286a05041968a8088df011c2318f1b222e5c1473f8d6f00aa094ca41901688cb118c02387cd1b9e447c7a5803f240e439a231c04705ae363c8988fed089b1b54a32443b894e0aec21d86e5189a2e8c0ee82d9181d10ee25382bb02ae1b946268ba3177607747338c0f227a0b8c5ac44398daa0c62217c4a7054e197c190869922421d9c92c4407989a579c60143d780d609fcaac8454879b115403543b5abe644a217dd5cb22510b5e25785950999094e152865f04a636e2023c09d008d033e8c582d72d1a40ea023c09f0f9a0b5402a803f008e0bec06783cd076a3d147a587b71e1639fc251832d0536197ca0f86e50d32178c19f859117ba15245ec4377866e56141bb8d1c876b38447a28f4b0f6e3c2c25187cd1e8e0ed42eb86b7047a316c5ac96a3186d0f3606792b5079a33fc7ae43cd8b2a4ad426643c98d7a0c62067c433019d0f0e0a785210791033e02380cf05f639fca7683c287930ebc54043c38f9a0b5402a803f008e128c1da80cf21ce43840db87b70d6e1d1463092091a550ef614d8378819f10cc06743b9865a2f82067c0cf077254a4a328fec87730d7c05c43b5a84e1f0c9308d9885f71f343d38cfb02b60ac42238dff284e4f5c154420f87c639fa08cc7790231042676b95f31ea9038e8d395f31fd9011e04f87cd05aa015401f8109008e579c2238e7f041e038c70882931e863b347a58f450a2200a43db82c903ba3132071c44729da39fa023c109008e1f3416a8055086638441498f431d9a3d2c7a28cb529de144425f80290f6e3b8c14d865f059232ec8f7856d02d20afc277912104ee0c5ca1a8399002e004c62691c903b2038a164c4bf1b9a27e2129c14d080e1532084c0470c1a363c084424fabe6384a114c5b71899042605c8f552b963d72023c7cd05aa015401f8047021239fc232820f29da08a2084c7cd019e042426a42299c225494766420fa1c206f6785970521bd011e0239261088e094c02387a30ea104266b185950b423f7c87595252345011e02382bb18d637ac18640c7841a083c084911a808f00fc02380c7054a1a546f5952b05861f0c15481dd0a8606f49508570837b08341078f472086118a063c03f008e0a9434a87210bde1d4c2e485c706920d1c5e840478562111c34a952b0f864824154403f807e129c9fe8a0902960f8201fc03f008e031c0108cf5054248d420c913d05a64b6c9e583490e5e0f5c19d41098d7e4662063c047014501260a68cde808f011c06382ad0091031e0238257007e0ab4b588c6f19ea1d9c1eb87ac808f0ab41da941f007e0ed411487a709460ab4023923507c2093c0a794612a7e0b2404f84e3018e08cc0de8108818f12040634229807e0ed43d382ad24c207a491a941f008e093c17d844d04524f9a17dd235013e0bec24080c70a06033c1dc424fa48a093a1dccbfd18661f6c61b43b5807e33d43b39235076a493492c82fb269d0ed691a865f03d20ab42e782fb25b6011c10b437d95761f6455f433389ce1fbc3ee8ac285af462c2c5919284a74a842db84fc819f1b3c35e80b91ec500fe2be803f0946017a059c4a3093e147c28e95370d25017e32f82a10d3100fe059803f03a24ff201fc05f016600fc06740e18b9a2aea067cb432c0a48d201fc0b3007e0ab434a85e92a8a279c187809f08fe2cec07040b3819e02ca107c6b70da2447a106c6d504261af489b40b3854202ca103c6a7227902ce01f805f0166028c34a85e919ea48d420c824281671a5404f847f016655140708b3b05f648d2070c57f000e140a059c6950bd237ac9248c810ea60d1c05986950bd21d4c1a38349041d02ce3e48573013e11fc05980e103a6071c58185c081c32fec2568bfd0fda) (q (ReplayFast.packedGroup 6 0x43520bac1fb15b104c6372813118122ac4576810f037e2fd41d48bdc82e339fc25187cd03ea1edc215859902ea05c42de81c483f739fc14693a52da643520e2c1690dca025403b82d5181249c4518830f05fe2d2c5dc936504460dc46d18840824f0a6c5918e7f01de07d43db842b094616643e683890dca3024a868aed02da5b4c817410b85ae00e405d8047164639fc07787b7085616643e681270d6e101c14d8e7f09461b940e2810b02e63b34b5f828d157e3e540f5c54f00bd049e1c481268253128c3728a470a9e5222093c29b024d048e18581990246579c5704127964639fc07787b70856128c2cc87cd0dca302405c81271d99048e185819915d903be9e98f4a818f16f4b8b40bb8072166416b80470f9a16ec05d8e7f01de0334063918b0d7e445a077c03905ae02ec73f842b008e1f342dd859901de129c15986e50246462c3db8c0901223f4c093c173091e2bb2091c0c71cfd0466a1280911fb503be01c82d7017639fc06393d31e85031e09f92d48177011c3e685bb0072166416b80bb01de1edc08c84a705761b9462686bf018e445a08cc2d70072011c3e685bb017603bc3db859902321374626411981de1afc08ad11727023c6a077c599018e462a05dc0470f9a16ec01c859905ae0ac405d80ef0f6e0462077c7cd080e31342129261247e03bc439831681770ac402387cd00720b5c05d84a70dca046404887b70f9a16ec2cc811525a20c2a08ac11515d90466a0a918a8177011c3e685bb0072166416b811901aa1adc09481231e865bb4b838c790f923b8c09380ba824716643e681eb2dda5c1c63c87c92066048c05d41eb8b321f3409e96ed18f21f2405dc0bb156104a625d859901723d0c766851102e615ba06ac0d5231504662cc87b70fa2462c7a585112a3502ee1e883db08ce314a01cc2d7008e1f3484c87b70072128c05d90670d7e2c8c73f845b03c6303c3e493b3284e49841a384ff19ea375a05dc04705ae1f3484c87b7007204642c8829b0175046601c8b23023216443e6909909460acc37287b70712426435b909503d6008c2f2812883d739fc0fd905682331f3401c909916461edc2de859121321adc84a87cd023207d412c84c3053607aa0fdc3772dc107ae6978d2d06f1046673f8119212904c63728b9882330a6c77b84a30dca2e6414680a103d6415a01cd0990f6e1f3416685bb0072419c35f8407189a13740f140398f9a16ec16690990f6e00e42038c4d0f924ecc930923f17de312c1d38dd91cfd00e68488039013602447298f830052144416490988073424428887cd059a3bdc08c8ef72132424428887cd059a1edc17d803905261fac29d813103f500e684c81f504b2130c8488511059a34bc696843708820b2c25d803902d215ba17dcef721321adc05c42938b760b3426e8c08848316f407042299bd236ba070c0e101990746a1387c30ed609e20dec54f0d3106062de80e08177128c05d410b95de123c60740e1894619da066c45b032e300a063c13923c102ee37294b6808f1f3402380bb019a031c8c981bd22321afc085814f011e378c7a2943516463a0c21481411522104422b838306fa038455185491555042e1c2903522322c8c6788e82818f02ec02380c71b1e023c7ae40c78176011c0858e832646363c063410b9646033605d80470216023c06691851e8a15447418147012e036c88c40cd808e023c05d80cd0176060474184d91ad633fc8d34181808e1544085c0bb008e06048c29035199646140478f45012e446408590d121c1042e0478f450262042c67a41818176011c0478a85019b3d3ca2d8f5c818f025c89840bb83a2060406680c70d7e0b5417d87b7008e1f340a796711bc602d4a1a8abf045239fc2148c0f0636104422b8be1070202ec51a4229829e2dd43d383f10dea13a439687230eca0f3c15441d18302128c06680c70d7e0bec3e681d11cfe0f8412087c92766579c3e19261068e08a2120ce7f08521afc3db8c0f03ba1644626421fa4c20d1c27f94490d2507465918181818e0bec0c081d1019a011c35f87b7043e023c7a1421f9cfe162c3fb418183a2031c17d80cd008e023c3e682930d7e1edc0c041d1819a031c35f82fb0f6e011c3e6821f1cfe10a40e887c92766579c3e19261068e1bdc19d84fe83a339fc0a081d084531bdc19c84fe83a32afc0e88c0e843f154435f87b70f9a0db432f82a504821f245d1828321be33d40738abf0452087a1b6c6bf0f6e1f342c5865f054a09043e48c4d03a6050c55f422987a20f6c60787ed18c5087e0e98c4c818f0bec02381bd07720bec1b680c7019a1edc02387cd164639fc10f814f1bc650d40a08abe843f06f417d836d164604ba0c0c65f054a09043e482288233046473f40c785f6011c1dd8047019a0bec1b68b2300aa1edc3e681bd1ade031c097814f0a4259c40c08de307360e64a9f800b016a127ca9b821f279504be73f84a3202e0f8409794eb21790db617d804707760bec1b6804700aa0bec04b8d6f0af2445c129968d202d0eee04b83b9811e3c6a1b6ce7f008e1f34033809708d50c769c0911685f7363c06641c58dca2e8a067c4e51875033606680cf038a011c73f808f041f4c8c7a541c59646033c023918b011e03569c08f4a819f10e4066c047019a025c88f40cd808e033406a81bd079a033a06ac047019a) (ReplayFast.packedGroup 6 0xc401382411fa64a448b04241843e009c120809904b2163499d8e7f25a25a348174241804e00c4120829305650b367c1858d05934b44b468f72856759447c14293805e4bbca049098851b20b420b88228483026410f423fa5223cda10fc21f045b009c36694c88447013c03541c5838a4e2210fc027006211447a185111d9a12f49c48f4a83f703ac72d41eb8b12165c85041c58d5615a490b41bf8a0a307a00dc5b50f3e006a0dec5d529bd065eab4830b03322b5a0c7c2631fb5061e09b89d0830304dc0944175866a04a6ab78e7e821f20942de40e184fe0a241258e7e819f481c86f40cd802e0fca027c28505163c2a013c0cd019e009c897912d2b52035a013c0cf019a060407080cf019a1b34094810f009e008c0188175030e08fc9d384cf243a009c25585f503d24c0c00e4187ab5238b2087ceb100623fa49c291b4809f013c0c340e181c2026406780cd02520602070c0cf019a043c0704181a36600c45258fea821f033c066810f0301061e08082690ba62d3a0c0d0a7006256a47c3411983322d4c56b404f809e08e473240e1a3661b4c96590a8819f0384066912f019e3eac25995d52261038606680e100623fac25994ff23710386066811901c204a40188099094a0564b108181259a39949c290f6830358842528159259a3e620bac007030104a606680310d9a1144a328ed08233033408c803102520384066809902e906067488fc9270a45da0bac1311fbe3a9c9c291a682631b34b2d4129819a04a48d280312be63faa094c0cd00621b34094965b1e9d04a6366828b26ee05c208cd6552349043625994ae81c30334070912f22624ba483540e1a63e033401880e1021a04647f581291d6600a485492c31d6504a67f591b905821b0423c801f215204a487a8d1704ba3a0c57f8427176628545fe41299fd646e416090a92ade55b4741411981c200c498f80cd021e029c36681192156587c2e885d9045a416a087c0cd00622f94087411984fe0a241258e82821f4ba47f6410d806203340b7800722ea0be419840e1819a038485491a50b4655ec8dc40e18062038405340ef8d9a591a070c0cd0062038423c86cd0b724aa461140e182de001c8b691751f921b342f940cf80ee035a066d191019a03840678159094a4c4488c80992cfa3a72070c0cd019e129488c80311faa424c8c89193058212fca1f90e100fe05ac98792cc819f44648c884511e8903360188fd5230a0334067809926b23a72067d1932232464435a9093230a16e42cf80ce819b464488c90ef1e89031e0738f55025a3baa01cc7cd008e00e406380bb01c2464c84991190d7e10b4066810f08b6049c74184a7054e0f845bf828121c1033684982cd0b764614066813915560544665853881c302ec0638047021a049c3e680470176031c08681290b5a046435e80ef01c1046609480c70f9a011c05d810d007216b489886d50481043609485ad0176031c01c80470f9a16ec08686bd019a4b4408686bd0b5a129c3e680cd057604642168c030cbe1a641f383d3297e36a208cd01b2d1a448a086d131234e1b5408c808d0be63fb2077c4a70cbe0a9c0de81e08177031c01c80bb1e8a4464077810b8cbe0c9403540bb821651640c38039021602ec7ae818f008e0432085c047018e00e477d8b2b20d5031e01c80470f9a042c25180c7056604c484981811d0610ac09b81750a42054c65f929f0f660ebc870809107620cb44818a7482eb424c741813701363a7407490350366424c0b580911fa904c60638039025216b4a2c80910261031e01c8047018e424c7a28175031f4f4c74140c7807204a408581870f9a011c0638d8f1d064f4c7ae41298072011c09441878072011c09494591eba542482541759646042a094cd8f2155042e01c80470f9a0b342dd80ef094e026c15986e5021604a48c28e9d02ea04e4074818702a2362c74141878f9a2aac1998aa1112a27720bacccb2bea40d20b8d4651fbd04c68668fec8253026ca2c8119a34e577475a410b808e00e48558d8f212503be01c80ef01764614a0b8f44817700e40779459017503be02380392156424ca2d909c81773d7473791a68073011c3e682d7007202ec077810b021e116c08c8127854e021a091c47521cd021e0a985212bc64a7c05387b3010e0c3208cc7cd032e0a9c25187cd0dca59343db8c0f0d7e4e8c80b410f8f9a0602085c0ef0176128c01c859905ae011c3e6810b0f6e2c8c73f845b032e043c08c93c11e3504663e686bf181e1f249d99427043d043e25187cd0dca30245c18c0f0d7e3c6c09d828d152a07ac85e410d87125c5a085c7cd223e373c6e88f4b085a530481d810d2782128c372810b1cfe116c1438b82821b447ca60903b1ba2373c2cc93c1085a1f340858e7f08b604ec1438b7d14c62dfc2a787d11701042e25187a707e20554abf869507b21cb49fa40ef817600e42cc82d7008e1f345918e7f085603bc04d810b0f6e024425182b30dca39fc086852102a632fc94f83af0f660ec4ac48a9517060f045e7410d9cfe04dc18581990252048a085c1191d4503be14d80bb008e0b5c01c810b024e14845918e7f01de0434a088186821b128c3e686e503ea1edc5918e7f08561664086813b02e204c40ba818f037e2e0c53492550a9e043c5b88ba7075a2dea0dfc5211cfe0a3417393a50986))) (q (ReplayFast.packedGroup 6 0x56c0a78d271dbe02bc99a914d1e090a4e78f858f19520144288968d096a3b7c1298d26851b2d247b4427d81c209f495a828d29d209f2116c0e1045a3c6c7908f1f08425322116c27d01c24ad4116828da9fe3d72116c28d045a3d8a146c6c1299109f607080271e9a024c7a58f451d9a09f425185b50f364d84af68ee284fb32d46588f430a22161c29c85ed04a615aa071c007290a4442070c093004e038c070821f090d038607180e1004e53a410f9501237508fe25996fe843f16d408d40e381c2038c085d4e92262569c89140e381c2042ca8080e2821753a4070c093004e038410f848681c3042c88c8531222e16d4251879b26c2405c0708519222e16d4251879b26c24e4480b410b847e042c13e42859f2a0a0cb50427da29a09c2067c0cf00d60a0c271423f821608fc01b8271238e33d41509235190a1064117847700d631ac143879d1cfd09c69c080ce847f08fc1388fc51fae4fc47ea4271847e098e9c092ef22c1090629890de847f462c2989192843f374c01f8a86837b0ed47d841b9851a151a0dac05f1e15065e7a581799e6e3b349b98f4681c33e9c0bc9016816b4bbc79b4027816a038401394e9223905d613f956881b34b4469340b5804e038406c8175032e121ca7481b520ce445c0188fa7280239c48339653003e00c402a956904fe06e405a911a83735a7c88f41b5a9d2419cb28910e832f009c07080d902ea572c833933b1cfe529cb054175804e038406c94e9013205d206cc02729d203620c7c0071e31036606c802701c23c6c8338031036a3e9a0bace7100624d647d340d981c205d42438f1b08960c743cf85b5105203640354181891a125c29a4175804e53a40708f1b00ba01aa06cc27f276621e205ad569054611e401b801f013214840a9956904e200740078c85016a1a040208d4509321cfc2ff81752b6209f41d880d882eb0e6c1cc93b30e1e09443a5879715fe283c4124169800e3b2a070c0e129d2009a094d4db1ec503860c7802701c204a40b4909700623f64a128ea082d305a41b4803102ea40e47ec909702e606e20bac169094a054c1b192cd21ca00c40b481531fb2425c0b9801f0e920a8c0a98e7f084e04dc196817507624c6c19b8a7482eb054cad88a3b147a0e641ee416980623f6484b8173097a3d2473d903902d2439418f8fd90d8601fa0b4d2071e9104a601880e1031e467c0948159094a3f640b492cd21c905a604c93ab1d4104a62da8f4900d609fc1438f3102b61e7c225882927660fda070c1bd01c20d8a07fd3591ca50386013818f037a0384018812906163dcc07f801f050a3e0a094c03101c23e0c094801f094a054c0b492cd1f2905a62ec81748253038407fc0312d8e3b32070c031263e007c25280e101fe345c73f960703320c2c966829f032e1ad484c842715a2041c8eb80eb13c9048e12e8afe81ff4c7c070801f0062048c0cc830b02d204a40ae819700e639fc35a9099084e2b4408391d701fe2bfc16b953d047d03fe08080ff043d04a698f801f01c2048c018830b033204a412086b52132060481d4241897a290c120812500fe0b0481d4241a0ae1764131909882d309040b48285aade06e673f8181824a4b4a0b4d291205d048e98f801f097a00c40a9818102d21ad4091909882d3007c018815302d20a12091d56f076239fc98d8337084e048a0b4d56f076205a473f931b066e109c03f82c10245060698f801f02a612f40c086b5213205cc2c980eb00fe0b840dc4181850a05cc0c08a42850b415cb23909884834a4412c419780e6065a11fc32d159d087e0a981990616124a0dec1bd0062063c11f8e292cfa3e548a28031043d08fe0c781bd047e12940ac92cd26b2584211fc1bd08a2088e9ac8e10837b02640de84511e9906f60de818f0b6a026401880270446008412e84511d9a08fc23c8aff1e96072c0eb86b50cb22dbc1208e7f096e0a245c5930b2a2108fe04c823e8483359c91484e90d021474246853484470264b1280990445087e2288ecc837b063c0de809908a23d1c10f8d6700361c8c5058756843f026473f82892d3e3d2a0dec099009e06f4363806b1e8d06f607f81010132013c5ce82bd1ace006c0358f471e16488c0de418f831e009c10f94e92311087e01394e9043d08b636994c8843f009c0c7821f00623f6484b943d2339087e0138031031e3f6425e821f01323a8401491ef0582467210fc027031e14c47a4418f845a063c1208031004e3a6c7e9829327b5063e1208363004e087c0c785110062161c29b877b059239fa0c7c18f004e090410f82850a224f6c2c382bf0a72047c1c842859b4e0a12159c14514c90a1673f815725a20e4471e82bf22c5063e01882b31f2a0a142ec818e8567090410f82b31cfe009c96882cd1cc653bc80742cda87e4eac75142b388ba009a120c031043e009c1208fd301324244a1e918a85270b048c54241848200c410f802701320acc1498e7f059a0a4c73f801f05fe0bec12e8aff03d2282c18842ff852639fc36382ff0b1a05cc96881990b722ba217fd09925a20c2c90b42fb852639fc84a858d25a25a3481b429385264cec7c142b381320acc166809905660b5c142943f213216e42c3817325a20a8c0cc8ad285af415ca1e90e68567144473f82b31f06163425a42b39cfe0a4e2888063097a4cec9c390988483) (q (ReplayFast.packedGroup 6 0x94e73f856b01b5083e049820f1f2a481c766420f816a006c024820f008e13047a1859d196200dc295826304a60a1677185ed2601083e06a801b0d7e083c05a8049003600dc02384c10a56319c12980ce84fb175c11c862481ab02d4024801b008e1304180809901a9098e73f856b2df102d605a801b04c6024c0038fa5222a12cc67f426384c602d4887804901264e848f18fa684c702d400d827d04c6001c35e911484fb024c05a826304d7001ca328fa484c7012400d8047016a42f404c8f1b2702445ca678408841f0b040eec20f1cfd02d6024801b008e02d40ee8099299e024c003844d1d964c8c7da41dd8036012402380b5299e39fc04c809303ba4c8c76641dd8036012402380b5299e39fc04c81dd04d64bbc131426ba79a45a20eec01b0092011c05a94cf1cfe02640ee86bf0582083a131d3231e6d083e2148b0f05de0a1c78541dda99e39fc04c820e816b02d404980070132077476593811f8d077600d844d016b026404980b52d563b3205ac049016a026404981dd229a065a0eec2632d8102d604c809303ba09ac05a80490036011c049809903ba09ac0e4818516120c7a135d0e71e9643448c541dd850a3b320e4c0cf016905ee28b827d1e8901466ab8ee280930124028817b07d636f400d417b80925a9400d407b85ea2e846198c4900b607745ab82e3181501460248b5b0035012604c807b223a006c02486b1223d012603d817b1e3644746b7805100361f340e4911702b609ac13f8291217a0124505802101ce405c55180af196e2aec3a2911b04ba4b6c19580c284d701ec0e9c06b1e3507260a18eb9217a00843ba93770cd219cc2e885d3255e097488d417b80f6017602e8f1a80f7026400d926b00f63d246e58dc900364c8c73f806b050643940bd818b80922a120bdd18909ca16740a18aa303a630ea03dc17b031601ec00d86cb05162a3c0e4815b19ca338c1358049053a59ec533426b951e1b2c7ca8ebb29c507267e9826b09ca050c0a68aa282f7006c03d845102f6056c65a8cb10d960af47858021053a07a41498f37238e012405b81c9024609743408215091a125c24c81d90b9e15620e4c7cd092a3d1c17a86fb13d63102024c29d02b61484b498395009235fc1d9866103920d0a15ec6cb29c619647a5417b8d961f347a184e50b3a30ec2db93431e865a34771407b80361b2c73f82890eee01ecb2b8f4a80f739fc144807b1cfe006c3658777085205ec0a78141157a2a440eb95a303ba27845558507157505ee00d87cd02f509ae7e98f732cf61dd4166418b80623b320bdc7af0ad609ac55e401b8132006a071c6c10da63fc2070cf79148a3f0200dc01b01c2062c071809302f61304180848701260af47fc94371fcd0af624394650d8257cc8d8417b800e121c7e88a1d2305038e15e801b0316199402980e10126038c260817b060206f4258946305af521489240e3800e3e9478c84b314ba038a15ec0e10036062c332805301260af40bd82d708865404a6b8f6285af03840c5801b0cca014c15e82d702f700dc260852b0b6605ea16bc09305ba540416b42dd94ba5404a3286d32be646aa16bcff114ba1b4c162d65b1fc90af600d800701260af479f86c104590af600d80070316038404982c527020af2162c4b32a02001ca428a5d22e10af652e8fc684a31b04369917a8317006c070818b057a094479142bd8316006c070809304a23b241b0946484a30e3c034418b803603840498251057a3b540c59464857b01ac034828701ce4d0c79842518036114436680930886133a116c00728ca3b2a0f2cb6f2aad06d60c2969c83171b047b3401b8132006a097c4712a9a0ba200dc0e10036062c24385b3022a533c251879b26c204bc78d417b88f21a040bd95468317006c07081e51e9a062c08f82dd0a3637ea0c5c0e103ca3d3400d818b094616cc3cd93611dc6533c0578e7f266a06d20c5c0e103ca3d3400d818b0f3a16cc225882d1e863d2c65881a104a2130427293431dc608b423c86812a8e13dc30083e8845b3d1cac386bb17fe310c1168bd684a33d0c7a580931d9a12fc79b802f2686451c771418b9cfe3d0c15e84e503162914771418b898216cc65a8cb10126149c0c295192936062c2c084f70f7e0b147a3847904a249bcaa386550bfe19c2162cf4b0d7610745518f0b00420fd20f2c01b01c201a40f294cf2d7d079603480e103ca15aa116c365058a355a0bdc4f709ea17fc300843f02f60fa200dc0e1045a121c78d85b305ae050c88b81411cfe359c00d81810e4648bca4d80e685af08b40348f1a80bb447473f805d2ab508b60708093045a3d247668f4d0b660b5c7a582ff05ba0bec28d84c101263b3473f812b1dc60614170858085ff024c05a8ecc849b093479b42fb88961e7c41482e18f6a1aaa16ec56b268617b216bc0931d9a3d2415e803709823d2c35a82c105ae0b7428d8d6702b6006c0c58a71045e4ac423b42dd81263d0c7668f4b097e196435a84e5154605349bc8ee285af024c7a58f490cb21ad415e84c11cfe0a24b2c8f430a36062c90294e31e8e3c2c23c802102460974aa381d7039608bc16e42cd8a2e14f2164cf4b2cb23d2215ec09305473b3479b8293a5de3d2a13ed3431dc508b607093231cfe079403440e18132009c070822d04fa121c0288f1b19520a4c78e8b49023e) (ReplayFast.packedGroup 6 0x122433c400f83d233d4010839b001e0ca4b1393ca808f4ff401083f502c500d6253801f0cbe4fec15383210d321e542f7804d2a46106438082d3022200d4519402d854a548200dc4c105ed000e04980990006011c016804f00361b7425c86ad09a9013e001801b008e00b4027805d030635bc067402d8006006c35680f301ea00b4079804f008e000c00d86ad04d61ba49e08196805b03cc001801b0d5a00b4b2d8fa8805b00b4079c04f00063c6c02e80f3217a35bc00d8071031503ce0018f1b223a0a440e9405d80060452027c05d0006006c356804e80bb000c023805d229a12b202ec00300361ab402e80f301eb519476440f380361ab412294651f5d0176001805c808f011c00d817b008e000c04c8f1a809f5194267804989623ec2023c0470092000c00d86ad01e5012600d80031f5a5ae4023c003008e006c9c081c9222d011e023801b0dd6000c356804901ea013ca328f911f5a32441f540f59a4e006c356946529da3e42024c0470006006c356804901e751941f740499f5a12cc16b40478006006c37580470092013c85e934b2239012600d86eb008e16d400190bd1a4e115437384a30f364d84a5e9016808f0c74001c093041e011c0108003003601c411981dd046a056c024812308f203cc0ec81d7045e1cfc31686270c02060407a404980360264024423584ba008400d8235024611e407981d9039612dc117862729a108d604c801b000e3cfc11a914d0dd108d604c80070dba575c79e41c980420722119c20f000602647668047003607748a68f4b0dd20b04119829d032e0932119c0030036011c0ee914d0dd216d412e80210466471c091847901e6072c25b822f0c4e10d2119c20f01320a8a0eec00303ba011a107c093041d08c61439616843312bc11f418183021ba4251821883031e7c0c08d67104e1a043e09228845f00dcaa38d450e0e4d42116c4a30f3616d403882b7299e54cc29a88792766147c28e8d11104e1ceca9b420f841e001c02380210006006c0e4914d0dd25ae4116829d032e11447e6422d803600840e4914d00d60a1c1458f3084330adc3d38b26839307a40e4420f8036011c00181dd229a01c40358287051639fc6e5818a83bb07a4010801b039301c437586e70946197c150923527c24ffc35382d30bd217841ae8349267214d49f341978b6a11e40ad81811ace112c3cf86812a8e135c43c83fb0c5a17fc398923b104d011e049804680f753247ae4047808e01ec00d817b8132110cb5d407b8006006c03d817b032e060c03d800302f63654023920700d653a424e4197800601ec023801b0dd6013c00d86ad28ca1184035417b80f6011c001801b000e1ab40358459299e0be4267407b808e000c00d86e70dd201ec01b847902f6056c0c08d6708961e7c238922f0e62280a0bdc09916f201aa03dc00721b201aa023c003003601ec023817b01321b747a68ecd1e960b0435682a3030607720bdc0991e963c2c00d86ad2c8e3d22023c01b00f6000c023817b063e060e23c87a702b60dcc2f186271a8a551c917846882f701ec0018047264639fc06792071aa5011e04c804700d5033ea6784c7040901ee001809900361ab437586e700f63b347a582c101323c2c7a38239009e02d673f828105d901ee18f804f894616d40ad83730a6a359ca6694ba808f013c0238f48805b5ae400d40038126000c016801b0d5a0146a3295291fc90126356822c805b006c356965b00070264049801b00061f343758049229a00b2024c05100063d0c03d801b0f9a1bac2ce80b5019e11e40248284819f3d2c7668f3703924a449a18f44816b098c7a1407b9e16006c3568f490eea013c33d40518036000c3e686eb005a4534016801b00061f34375806b050e0a0c73f805108f201240674051a1ce3e5412081c926864382024cb09058610c40c18497045e551a016c01b00061f3437440038126000c00d802d1e9a3d0c76686dd00c63d247a58659097e01241448e7f091650640bd404980361ab47a186dd1e923d2c32c94e31e16097401082c90cea4e7473f402d800600b4024828b229a40c2024c02d000645349bb8451231100b6001801b005a0a0c02386dd21d100b600d8003005a1b74543402da6ee46248c590df0bb22c02001c093003601247a18003005a1b9c0cb807b1cfe33d4a9c805080f709fc65a8a451dc607a467a865f238e4ffc1cd834a80a30e34028402d800601247a3801b0dce3b349d08f4b004232bc659801b0d5a068417691f7242e0bbcab88233046a00b4200883110c248d415093cb0dfe1a9c2f4839f0485000e0248f47195e32cc766801b0d5a068478585d70472188c11d800305023d2c2fc82c105e247dc90b802d080208c2001c0491e8e3c2c11c8ecd23da000c8fb8f4a8093006c373827100d60a1c73f840f00d1011e027828321c9006e05a80490036011c26083010132083c00d809300f6086435e81bc843301ec00d820f0126596c6de8fa8841f045403dc01b16b601ea06ad2071f2d01ee05a80490036011c26083010132012400d8047041e08647a180490036167406a820f0d7e1f3412982b7229a125403d42539e86167413142198092024c010801b016a00dc260852b0f9a094c10c8a4108f209749eb8ab684330adc3e682f5056e1f34633923519ea07a4103943504320b4415484e10625))))) (q (q (q (ReplayFast.packedGroup 6 0x386c04b824d888657520f5c0bf013a02fc05e81eb220e3862119cded025638120f5c0bd017e087c6ca830903d5087e05f809d017a02fc04b821e817702ec70e421f88a6384c0ffc443290907de70995cb1c2907ae0038e0f05263a5a0f0ce13148a38320e4c0b91c2d06f605c824f083506d62e28eac823714841f29716817f06d41b180bd036a02fc08d81bd024e38da0dec0bd036a510472641b5836a02f473b80bf011e389425995d51cf106d605e80bf0236056463f80551cf2518c73a8b490369046e05e8e73017a569c73c40bf817a02fc726929b1c15042ea208e36817f35a405f80bd1c1602f473c84b1036a16d4b5d811a817f072405ec0bd017e00c4076936b07420faa05fc0bd021606bc0fb80bd017e06f408581af03d61e6c25181590b6a4d8426786ad03c107de24396bb007107ae266858f29ee41aa0dec0bd021606bc05f81bd03ee087c0f581fe843f3c7c8868ef083ef06bc0fb81ff890e5aec05d41f7835e128c2da879b26c207ac78f8ec929de3b7a0dec0bd021606f400394e9222507aeb5d81f6837b02f405480bd021606f4a749130837b02f408580bf036a130c6f484a30b6a1e6c9b081af00aa06f426786ad03d607dc32b8f1f19c23b7a0f5c4a304f2147427486f90e5a4ef20decd671a4e52e4205410b837a02f405f81eb02160124a7b820e83d7146c0ac808f1bf60124a558486837b001c05f80bd037a365488a41bd817e001c05e8d951e3229740dacd8f090d042e18480bf817a042c89484b1017e06d2085c0bf017a569c12d9070817f042c05e80bf011e4d647d4410b817e02f40478049290902fe05e80bf02163c7405e81ea8217042c89484b1036b53dc834410b9cde06b205fc0bd017e121c0858f1d28b63c92085d381017a02fc2438d8f225102fe05e80bf021506be25884af226102fe05e80bf01fb07ac78e40bf817e06f43ce844b0b6606bc26280bd270244a42588069099e229c356949b036a03f441641bd817a349c0de816903d7569c79241bd817a349ca5c8f1c835f02f405140bf817a02fc89395f307d505a60a385c4817f00c4aeb81bc817b02f404880bd017e01540b4830903d6001c0d7886903ba11b426641eb835e025c0b741af8336130c6f4824282d302f40d7816903d64a6c0ff41eb839e0304201416982d2025c0f541af817a06bc003821f04664a6c79e4233800e0304119421f835e02f494d821f2da6064406081cf2959087eaf88f66835f02f405f809702d23bfc034951518da039a0b4c0c1012e06ba05ec169017a4d6410f8245843253da10fc09d29d23e1a0f5d4e9215102f605f9359017a001c11080070a3636540a48d8f1fa102f60b48299017e05a49ac81eb013a3e3405e80232ad2087a05ec21f25a23fd47cf80bd1f8108ee2608fce843f51047bc41eb813a57c425895d51f1505a605f8169047602840f982190172183410f824503d6133a122d4e90489087e370821e848b02e40f994e5057e5494a31923521ed08ee0b4935907fd0776251823e82d302fc0b481f30172001c0ee9463044336547e7420f9b2a05ba0eec0b90966539415f95250c1a07cc52e84cf246a07720b4c221017e4d6410781688443575c06081eda6b23b5a0c9c0ed018902fe05f8091032506ae12d90aa8327064c05f81ab2b4e02740e9c25b1f1906aeaf98192832b13040ea4193832a02fc0c98fdf013a44347c24193832a02fc04e81d3032600a403184cf26d64db4a7384cd0d3e06ac24585612139074e851910d234d065605f809d03a6064c0ca94f71f09075625383970642088418641958326065426781ed0052018c260936b26da539c266869f0356122c850850f0619074e04e95d7032b09348514193896612c47f240f3ab963bea05fc23b050a0154148938103a6025c05f929b214502fe04b841301e612c404b80bf2552133205fc007017e1b7c16596d305360b3c0c881950326075424d8fff00d1074e00391af22de12c404b824503a61332122d23104890a4611d8291053a569c145429d812e08ea148cf55012e57c477c423b85220a749c080b903e63f94a92823b21e10a76084829185220a4ea3180b88523569c9ac8ece850b0a1406095d71eaa025c145c25b1e010a1606084432bae0fb2138c4f5068509ae0f482a119ea0b9c102821107324f1a0cdc09701ba36540cd4263a45e11c2129c4af1d6905f6701817d1c3506fe61981bf14490936a008fe4848b427c034419b898600f4b69935d2e0e5bb422f8fb90335037626196d318f2037417342438dbe0ef2120d6852a0d08fe3cd86e1022908ee9d094e4846b4d5c6ad92da8467073c79f422f8dc616bc21e83e8841f365476a41eda80205ba0f5c3a30d721b3c7fc41dd9e5206da0ebd3b326ea1e741fb41d383d646920e4ce0b2d4e01a20cbc52d032d06d62d981b4804f1ab43648026832f168c4f74049896601220c5c6e31d31060e0038e96830314cc0e78e4482fb38640e78e0682f7051409c8e4e80770e5432f82c3161209ec24b8423002600ea0a6c2b10f3a1b842bb83fa822b197cb844111829a548207ac4a70cbe2e22079c3930809033e152865f02f9024e2938350802f319c152865f08620e5413d801703da07bc169960506b20d1c20f857b2abe12443d18fbd0d350176253865f054e1a64027c7730a7d01363bd85d90a7a) (ReplayFast.packedGroup 6 0x3de2074c6d505b6539407180cf1ff1038602580c9017a039408a80bd02fa031c16a80e903024ff4053814b2ba203820bec28102fa3f0416d9464830357447cf417da9ca0a047e040e9aba23b5a025c0c9018e02f407281891eaa023c85180e925960b9402540c9818e02f40be80c901ca06047f28f5528ca0aec0c54181818e02f40ff82bb2cb61b54af980e31ff2060436240c982fa02f407280c9022b57447f240c9a90a045406441818ba21794ae894511f3d05f606380bd01ca05f40c081891eaa428c15d92cb03171ab436986d5235646c43ce86c5056a1744a2890f0831306040be80e52cb6031ca428483095e132414582bb03565774b4685390a66047c0c883c6830305f407280c7017a023c7aa965b011e1ab436986d51ec63da4225879d056a3c54a4285c5046e4ad408f85b32a8206220bec0e502fa060485192cb02fa03940c090a3018e3d542618de9017a199402986ad0da646aca7b81d51ad50606b2d817d01ca130c06386ad051652142648483054e0c346f587730a6d05f607280c702fa031c0478f5482fb023c7998115828a1712063c0bd000e031c0be95011f9e0454035417d818e02f4003817d00d60a1ca80914306125b14591417d818e02f40039501270245c20a4c2a119ea48d49e5821d059e1064a0940c7817a031c0a4950100d60a1c08a8fc106de2a120a4c0bd00d60a0c14380e5098637a4063866500a60c240a494c91d0643dc1b982e70bba040a0a4c2870da653a48da82051d050456259946505b64da2063c0e5018e4e04a7491a6818f019c05e82d50152039403381152686031c0344115817a03949c0932322a90396a8080bc80c302ec05f80bd01ca05240be806103fa381a030c17d00c204520bec17d29d238520bec1eb02f7443475a84b128b254a42668eb702d31ab40ed4149817a02ec07281f70226065483b813d096206d2089ce552b4e3972072c0bb017e02f40728d9502d201dc0be80c11cb657c475f40e5817a02ec07281131caa04d470941138286096c70340e5836a12c42e294f71ca902ee05f809d017a02fc06e80e5012e05a40ad94cf05620bf410c80bb28c6133475a85951d85039605f8097017a039407ace1b27023ab2072d4630379037607281c9017e02f406e852101ea054c089816f094a32fc0038e611cfa0a6474b9463026e3a4c0a48e950d660a3c1e5818b14cd052673e8e61065a05241d786df1d321af453e411380aa02f405f81c901ca037407a8113094a054c7449423001a0604aeb8f30822702442528153197e1484a11800d02f6060408981ef2bae443475a41138a4212940a98cbf2846002c9f9829902f600242608b89258e14ac32b827303de080c2d7943102260d0c3cb84f504c611dc240863703f5080e10184b32d6a0a3caeb954b0eee3b0a101d5d71c6107ee2d794310dc60d0c18b84f51002544a0f7ce6903f65c420f0c137018906062908d9502924f0c181803929d23ada0bdce5d28c639640c08d9502921b7c01c8e5e80c3030403040f5800e072405e80f51cfa001c70793d302dd03d60e480bd01ea33a470640f5817a02fc0e480e501ba148407a817b03c207bc0fece1b1c32385435984d283df02f405f81c901ca0374290817b03c207cc03b93d302f90786290814927a6386ca2c8e1c82f7381c0608e5b1cba12c40a4820281eb037407281c9017e02f407a92311b2a53f40f98e0281eb381c9188d9503e5037605e80bf0392037400381e102f603d40b741e181220784a2081eba9d2395a0bdc0bd017e072407280dd012205ec0f0c53329fa387a0bdc091098205eca2081819c423974b598e5a82f7146c18640dd83920374050416983e6386caeb8e18828f383c0608e9481eb510471d40dd817a02fc0e480e5000e03740b78e3b2a12383a06ec07701ba05f407a818101823afa07ace4f0a6649b472d40e5817a03940a3816901ea53a475340f59d5a12c407a95d51d5503d600380f51d1d05a605e80bf039203940a3825b012238842598e5d041605bc253865f02f62e242508e5700ba1ab4a9a4147839202f40a38e131caa3a04034414781ca072405f80bd028e05a472795c91c4d05a612d81691c0d051e0a381e100ee505c0be41e185964d74009838703c212c412941e1a0ee051e7038e4f028e078208ac0c11cb5039605e81c901ca04520c0d509030107860348e06822b045472a8195a21a3a9a08ac4a12b964e2c26640e5817a072405f81e1022a0244115809101ca39549748eac81cb0394258964920ee14ca08ac0bf03c2072405e8055012204540f5819528b603967188e4701ca39720f5ce551d5a516475741959cbe38cc0728e48822b001c25382990dc258341f0811503fa1c9c3b9800d03de2c142f7811f03d6323c0ca8e8e83d7166c29f41e1839202f47ff806903c238120e4c0bf013a02f405f821f046601540f58097039207cc70a8e1917aa386a0e4c097029e14846fd81c9007e1ab4a648e1505263ad20e4c521029e37ec05d824906be518c76140bb817202ec0e442499c2a38b47328249017108ce05f809d03d602fc05e82331c723a0c70680971122389a119c0bf017a093c11940bb8dbe02ea119c0bd017e087c0f582331c32128c142823f1c390a1670d83c91c2908ce119806883d702fc04e81ea84c7130413141eb817e07ac05e824f80f2)) (q (ReplayFast.packedGroup 6 0x2ea026c43d0dc616bc0f2822e804f030400ec04b009a03d4028800301ae02dc0868061009600740288027000605bc547808705f21342086c04d01ea014406b804b151e045205bc01f024609740f480b7259103a6a648f8681af018400e8051004e012c07a80e901ae2a3c2698fec81af007402880272992012c00e8051004e018406b865929c60d3a06bc01d01ea0144013806101d2014400e80d7004e134a077c04b151e3e42074c04b000602347be8f7b2c8e3e32036c3690095018600e8051004e5192028c06d01e9013600e811100da009ca64804d00da009c0258a8f00c203a47f480510096000c7f4912d004e007c68b8e8305120a7cab486e7023103a60258a8f2b52575c7f640618096000c7c395a9214d01360368027299201b4026912d036e03bc8da40518be6468a026c06d004e012c547805102e2013406b96211f3101362f9804c80a3012c036804d003e56a4ab7804b151e035c1798f98809b012c001906b2c42416a024c28f028a013200ec04901d200743669294803b03a43668061003a00c402840e98092018400e825b07150126030801d01d200c4025800302de00dc260847908e617d402486cd0226166c08693c51f19044e366804b00063e1408990a28093012c001906920e2012411340e980c200c400e80e904b60074030803101d2587489295a91f5103a6094813101d104a6074804b0006540485140e98096000c83481971efa41b425989fe80c3012c04d806080db026c025406180ca0074030804b012a110c2664065813e012a00ec0e5009603a407a80310252006c096812900621b3468b806d003a0192096c1292bae00c4025800700364452094d5d7006204a45f296211f3d04a60189071009253da032c4a500964b3408f81150dce11ec10d401d800e345c0258289022a536c8a0401b853e007cab484c1006e345c252851b03d2006c032801d258e11dca3c860504ea0d5498e41159a2e007c14f956900c9044e16086a8822303a40888031088604a2088c0e906c254a207ac0e5263e03a6025809b0096039402180e91e0253f412f40e98096025412640e58096037604f800281a3001c88a8251259502fe2238297022102f636086b920d902ee0f492db016f034462c40618b3616a477c401d80460a7c0f48061003901ee1b9811480eb34442a94061aad202da025c06100ea2f940254075817601d403d8e5d29fa0182025c07500f6012c75f406180c2012c03a82d5006201ec718406180c202fc03a807b064d01860038075017e0184025814680eb02f4ae88074810f168c2cb8fde80eb02f404382d5009601d4018807b0d9a4b2c7c6407580f602f4025807505aa00c4063d4e91fd901d60638087009602f416a803100f616c428d8007047658843668f9f08a23b5c2528159004601d413c855904fe195c98c40c780f6012c05e82d50062021c36682c4810f012c05e82d500f600c47fa407baa02575c06e807b01ca012c04392d11c89021e02580e50176510472d407baa02001c07280c7009602fc0308e9502de073c050404b809601ec0438182818f540405d407b80f6031c96880870096391c07a80e928823972074c0870096031ca6780e881eb021c0258ead025a06d2063c0870096031c6ca80e9a9d23ad2063c08700963a2475680c7028a021c025807b094e197c5c494a31d69031e043804b1d5a3a2472381330369021e2588087018e5aec59140c7aa020372043d501017657c4025811280f7012c063807b1c36397404380e9009605ea074cd95010d031e025807b010e03a4a678eb5018e3cb471840c781d2021c025807b192e386c03082d50986031c1418e6b06e62c8c102822d2c9d03a6025807b1c3601849918e88818f01ec025806b1c35021e03d804b01e901eea808060809702f400380c7009601ec043816f01d203940a48d172aaa436a0a4c0e5009602f4063808702de001cb31914281d3012c05e80c701d1021e00380e92a02023c04341158cbe042415084972ad64a8c0a796712a7e002c0a440e9800e540479f407b809602f403d80072a020ff48b8407b80f6023c072804b017a001c043d5d11f9d01ee02580c7000e3cfcad38f38809701ec07280bd01d2012c04340e38cbe3cd2043d5d11f1a44347f6404b80f603a410c808701ca012c05e815927fa133c36a80e329d246ea071c6ad0cca014c2da83df01c64c4c9cc40e99b2a012a064c4a30982146c13c865b072e05642d88dfb0bee4aec138408780f6039406381ec80f7039402580bd0cca014c04380c900f6023c68b80e90d5a133c25790ab2aaa43da074cd1702ba0aec3d383670d2a0abc32d872d022a17ba03dc0c9010e37a4072804b018e02f47ae807b221a3c0203dc15b00f6199402986d30daa0a347b140c98612012a043c0e9098637a402580bd05aa1994029808f054e0324173808704222884006803d098612040974115807a130c6f4830509ae0902074c04b098603a4084ccf5246a0b9c20c93c681d3031c0728f33009602f478a82370502513c2e885d71ec603a432f830904123d7418c8f6881d3128c35686d504021e6c7b440c9898637a4251865f054e0322070c65f054209ac9f040c9a7c21a6c29785da8097031c05e82d50192012c07080e50212129c136800d022a3f940749464822b129c13f80e928ca197c968827b1a8e) (q (ReplayFast.packedGroup 6 0x1c88d969f223900b60038178803b001c0019066800f001c94d804b005a02540018007003a0184123402d800e00b4030801d2d59001e01a804d009616a4029940f000e012c02980610205014e00e8061006a068401681d31fc900d6030802d0096043476b8f8d0136000a00ec061009a00d40258479017a31ec2ff84c3003a031c003822909461994029865f05ce176c5108b30806b01b4063800700c2013400e804b229a00d2063c061017a0434025804d018e11e4b3b9506818f018405e80070206012a05ec061005a031c025806d05aa000c030802d1f1a16a402680071f9e11e401b823b2cea11c2036c01d00c200b403680bd1f6203bc1848112817b01343068d33009501b6030804b00da025407a406d80c200b40258ed701363ec2032c5e506fd0186af880610096019403680950006019c25894ff035901b6af8806d00c2012c03280950177000c595406d80ca012c0268095000605bc2618165005a2b6c030801d229a0b9c10290510a42349cb79853280cb02ec00e804b009a4534030802d00da0194a0b80d480cb02ec258802d081a019403040bb803a012c026914d00c200b403695090176481c0348f6d02760dbc7c940bb80c201b4a84801d009601348a6802d00ca3e447b7836f079901b6025806100ca000c59580d080cb10cc026406180c201940368061096253fc025809501f901b60258061011a01b425880bb0d82554a05dc04b00c201b42d4804d281e012c0308095031d01b60258061012a000c00e808d1de21b0418480ba80c357c403084b1017a0344360806c80c357c4016804b017a000c06886c100c203a2068c02d0096000c7be40bd805a012c04d80e51d890136016804b009a03447f88095000642c406b8f63017a39bc8d540bd81c2034402680d71ec600b47f8804b012a44dc003917b098637cc14180bd036d038602680d101ae01ac7b140d7809a034401680651fe1034602680e102220344025809501e616a4a9894172251034608880d109860134070804b012a001c11480bd01ad044e0d794f681af012c04a80f301ae16a40899207035e1332089c0f32c2a431a068c04d02220384025809501a203ce025800301e50446070804d005a04447f280e51cde3e32088c02d009a03947c68245009a00b400e80070441040e0468f3e81c3013407081030da64b2c086c04b012a000c0468f008207012c0708095009a03d60468f2481c301340168ed7009a012c04d8003005a3ec4b0a8f8c81af0c2400e406d8096000c036808d005a55947c240bd803a042400e866500a607a407082e70066040a026d5f100990196046804a809b012c0268003017a54a2026c04b013600b4a3191c4805b0074025802d229a53f4025806505aa000c02680d681df03bc0254065a9fa0134025806501df000c838406580ca012c02684b3290a027c851406580ca0134259801d01ca36f426684cf02d242e2032c01d009600b48a6806529fa013402582d50006035e25994d721610196026804b00ca026c04c94fd20e101960268f2500ca53f4780404da9fa013203ac3d5040e0852026c075009a019c03b80a500ea01dc149406180c205ba026c04d00eb57cc259804b01ae000c03a94ff20d101d600e802d00ee012c00180a50572129c0b78021049603bc07a85e504ba048c10b82652b764a3439585bd00e903d60258003096602f426740ef80960074001820e81af012c04d80d7013e363c78140d78096007404d809f03ba3be201ad20721b500b6a7e8077006a0394a3280d7005a03bc079cb2b20e103be03386ad0d8206b41eb801c805b01dc01a8433006a01dc072946501ae1ab400e80ef21621b3c85c8069023e53b4840879d08922c8c0168a0d214503be03b8035229e519206bd0610d721b0405c9050809b01dc0258293000500d601a80e5009a53a4855404d809a5194072804b003a026c36084a7003e197c15393fb0352047c2e29068809b5194356803501ca3c043608ef1003a00e478181dd01e63be201ac04b28ca03940b78035006e1ab4259801d0cca014c260852b03aa05bc260804b006e11e423986010bfe1a0427a84f70a56007433280531e021b0435e8ef11e0601340e14035a8ca03943568077003a012c06b809b006a084c10690b281af3c0435c8efc8177532477d4087894e197c9fd8b8902c501b6ab28ef880c3365400ec06105aa012c001801d00ce4c7a00ec01d00962a3c03082d50006001c03680871daa3f3405b801d00962a3c043806105aa000c7c5961506d5021ea7e804b00da007403082d500063bfc025806105aa000c0b780b70096018416a800309660894267406d817600740258a8f01ae3b54043806d04b63f8a043c01d010e3cc206bd4fd0177012c03082d500060074547819f1f15018600e80bb00962a3c0f9804b151e0074030809b1da9018625994f700c102eeb358060810f04dc00e804b01d6031419694fd068101860258a8f00c207cc02580610136012c00e809f1dfd018600e804b000641ba013c13f0645007601384510039009e00e808700962a3c0308067004e02ec06b80510149035e00380c11f49009e00e802700962a3c0308beb14b102ee00e806101824d2c0774027803a021c0258a8f00c2009c3414087809601e40014061803a01dc033804b004e000c05240518042048c04f8255052a) (ReplayFast.packedGroup 6 0x32fc074811f2875006e00d81a1014e129465f811f02a65104a1d819e803700d404d818f058212fc977807f02fa05cc00d818880db1aecb144035813600d403680bd27fa054c04d921702e605ac00d81aa817b026c01a8d1704761294b008101017901b69778d170476040410793fd02a651040cb4035806a4ff40a9806c806b008ca20803502ea0652036d441032900660d0806d0032029c00f80d501ea50fc07089d700b608ea00cc06d0032068405341018512073200cc06d003204040d09441024e074a080c01f13ae08ec08082c10d7655b400f9441292206b2080c23b01bf04ec02dc0eb2e2100660368019036e202c0c79647043500663738101003e053400c86bb0472175c615805b169d0066105801901bd053609d8213039a09fc144824b047502c6ab7823a80db026c03681a101f203f407480f50902175c0bf83ab029901b604d806d02aa00a48ff80b082ab12040d080f9031603ac2eb8a1f0756288a036c09b00d905360d080fd01d2120411e80f11672487c51140df8d5e29da063d359026502f6a2081b4816350040c54081a88206b2036d401026500b601681fe80a30a5405e402d809602c4016822726b20392016c04b010200b4010826101ca01b4028817a80db03aca208223052a07a4036821504760cac0f04081809600b4072812901021b7c0758b232e2208ea040c129097e08ac2ec94410446020411d92b32dd2142a040c28f01bd01b695980810a1500b6036802d01630684052400fa38e33d41cc800e80db0684050402d80da00b4058823502225104063822282371e9c25184492862075c0a640c7855a3632058c255022608ac32c86af0ba603ac33a827f26b6471a036c11301ca04a403681190d762cbca1f817b04563654a1e81f680db04a408985d7022202c411586590d5e19d413f828f047619cc3b9806d2882088a058c0e5016208ec01684a301ca068411f836f06e636541108253044648242de81990b5605ac57540b1822602c40bd84a3047e3654110825303ee1adc2d5842b0f6e1fe2058d373022501b61ca81552566142cab183f907ee105416380b1090901869c28226809700bc02581c301e60274103800300a74e140b7404b83fe00be029806d044a00bc030804b018d032611b81308097018408181d50582007c02581ef019208348b194910a65012e03084a50982012c32b811b016e04c208dc1d52c960c04106406180c2040a017c2250206096401781d525de040a017c02f01364cfc0b240c783aa040c9c2816480db014c06e80c702b201b407480ed013a035408d8161a7fa545c07a411b81c203540748159094a59f496680f480db4d640ac8247049a01b40f681c5013a2d240a4816905821edc2c882a727f6197c94f800d149a09ec8b1923f0832067c169811b26822d0c11d81c702c107160f68219013a0524064c4bf038901b6126825b04320274064806c84b712940ac8659013a052435a94e3259a04ca003c0070ad501f6003807c83c7001c0f14253800e1252128c0072d7d093e00391a8849b001c6434249800e4672123c007191109160038d0e8483001c6dd423b800e39fa11ac007196108ce0038cae845f001c7a5422d800e32ca115c0071e9108a60039098844f001c7084225800e3bda111c0071dc508860038f4c843f001c6e0421d800e34ba10dc007232d08660038ea08427001c872420f800e459a106c007212d082e003911c8413001c88f4207800e445a101c0071add07fe0038f4283fb001c8c441fb800e461a0fbc0071e8907be003909283db001c74e41eb800e3a8a0f2c0072315076e003911883ab001c83341d3800e40da0e4c0072135070e0039090837b001c7b941b5800e40e20d7c007207506b6003900e8357001c81a41a9800e40ca0cfc0071c79065e003902e832b001c80b418f800e446a0c5c0071d3d0626003918e8307001c84a4181800e3a320bec00722c905ee0038f3682f3001c8b04171800e443a0b7c0071d3505a60038ea482cb001c7294149800e39c20a3c00721c104ee00390bc8267001c7314131800e415a096c00721bd04a60038f0a8247001c8734119800e3c6a089c0071e8d04460038cb4821b001c7ed4103800e3e0a07fc0071fa903f60038fd681eb001c7ca40f3800e3f4a077c0071f8903a60038e2881cb001c76640e1800e3f6206bc0071fb903560038fa681a313c461040c7800e3b3406e8222817b4b1c11a40b5a6b2382a029c00700a602d474d93591fa502d6003805301ba4242029c00700a63bdc0038f8300c2419c05a93851ca502d600390951f06419c97782590582007c05a90571a2e39fc05e82b92ad214cc8b1801b212502f60039097109e5a7a05ac0070d760b0411c956f01690186003809b01fd014e003805301320274030911b018e3f5a030c159094a4b34003809d013201f403092f11c51018604e806126b2001c04c807d04d212940ac80bd1ce2321c73186bb01924fec153865f090200349f08af9167a09ec14086eb0d0a09f49d98e7f0b6a112c1df4061800e026403e82690902018205ed2cd000e02f47148fc51fae500c7ca40bd800e01f405e40c7a70a3a7a05ec00700da47cc9c2910e80db001c73892ef1d19018600386e7167a1abc35d911c80a7001c766804d013e088a026c0071e36000c9c28e108097130428d8278806b)))) (q (q (ReplayFast.packedGroup 6 0x1ad41608005005201dc053802f001e01645d7402f81d628a401786e680770014014931e805f183401f4023800a082c0178067000a01dc011852d003201fc08a802f00460014296806700ee01fc9ac96070215008e0178005040e167cb07819500460362017c00525360462010c019040d003e1ad82d306ae58d2002c00525360014007803b00ce01dc9a3802e801f001403b80b9000a019c03b802f00760ab416a80550052059410e802104aa4b6c195937304b2471c00780ab01ce030a01dcb190009004e076804513f9001600280ed26d60016009800500a6026c2cf852d0052139407c80eb0272289c2df803b0dc2017201dc13913b2167c10c80bf033e054494c823a8047167c94c40058026001403b804b01360aac011816f2ad2037a009c00500760ab4113825500ee00b401482250b3e04e4009804f19a9004e014822500ee00b409c80eb0042167c08994150a1203140fb84ef0656085c6d2821526e64ec4009949302f500ee01d860d0456001403b802d005208940f8803f827203ac2cf9673018a1dd43bd819d0a1900ee25f8077005a00a4112859f04561964b0782230a5a12a4002822704aa0084031848b0a1e4a64028823a806f4b4411d4005807600143068029006e14b42728053013604cc07c80eb0272276401f80df0092054411d40538052026c0b240378076026c01b403b800a04a403b802d005e183401d803f827203ac2cf85392ce6031428a832d0a1a07040dd403b827203ac296859f28820534063803b018a088c28782210656112497d853f01561dcc1ca82971a7e0472002c029000a04cc0aa8164806f01dc03f816e800b026c03b802f005a04a4089937302f600dc0bd85d70b3e08cc116941501d604e429c850925f603140fb84890a2a144c2778005015a0cbc26084f308ee21ac2fa85c30de500ee09c9444805300a49c0803e80534d6401480030076014c11381ed02920b0404e93fd0296458c0cf409d807e014c00181ed0b0e0524296803b02660a9c272968d033e052c968823b05020aca014c0b5005200ec25f93d1034201dc04e802e816b02ec16a809b016900fe03b81a10096019c06e80a301ba00fc9ac816e807f068403b804b00ce00bc01d805305aa015491a81dd060600fa030c65f05424fba028cd7f0932014201dc03b00c202dc0808219270a082a080c0770342019c02580530202076c9c281ec816f027401d40618006026c01dc0b705aa000c01d8060816f02dc08881a100ee014c0f98116816f068403b8053016e045e0fb804b04560406288865913f102de0f9800280a7040403b81a100a6019c02580dd016e4e1408b823b02ae0aec6d4929f001a57dc0cf865f1635045e03b81a100a6019c02580b7270a0b04080852d01ba13940a28a45033e0614293814b25ca045c537826f253d040606e80b7270a086406e80770342014c033804b270a05fc11d855f017e04020bfc0770342014c0339659009502de9ac80b682fb051488140b780a6037405ac09d0291014e0d08077016a4e0406e81a100ee02d405b803b01ba4c8c11d94cf00a500ee16a9385007503de26c823a816f068403b80b52702068403b80b501ba03da00bd539002d026604c80b682eb284c12141598b6a05620b9c55f0071038e25380e282b31b741ef40f781ee04469ac814881ef02e40f9935902de36549b98180816b02d403082d5000502fe25f92be816b00bc02a80dd02b202fc05a802d044e14b40888257052a177c0b981850a4e4d0c272800701da54640c9935b065604749aa80f682e73eec11140bf82b204640168481044e00a4260954d022612fc05f9395045502fe25f80630cb2174c24593710a2e1dcc3bd8223017e08ea0acd4d5267e089a0a6c4bf2711046e0f3937681fb167460b404d8a1e14e201dc14908a20862017c03b044a00bc9c081c2807700bc026803b000603f2080c1ed2686067a01dc03b08660136026809f26b2089a01dc02f0076000c02680fda702014c103403b805e03f408081f3270207eca76823b05624dcc0bc803b150904069c0812c81fb044c09495250175031e003970f047502ee04f822681431504173402f814202ec296802f018e4d649038148817714b401780a101760072050c0a10a5a10cc01740a181fa0284080818b270a063a080c52d005e03f4050807d25e204cc0a482c10d760a0c17640a1820203f4063852d005e02840c194ed0476533c1b781891122074a050c10101fa031c296802f0142549424094ed0476056c3d384470562533c08d937507f607b40b493d7187103f6296802f01fa0534296802f240e00720a6c00304cd03f60a680fd06de040207ec0fd0a5a00bc11d825129d50536296802f0202027c0c18533029a365444881ee829b4dcc12c41018a5a07cc01740fd813e04c2040c153034208ec08080bd026e0cb4213808114e902f60a9823b0202061a03fc04b005a01fc07e81a1014e4b4407581a101f202f40634101894a0cfc39587312b7102f611d8153053202f409b953d27d6273c4e681f913bd03f69ac80dfa882067a05ec0eb030d0206069957880ff007c03f956f047602040a993fb00b6084a040c1370646020203fc01f2ade08ec04d80df006b0b0435a96288033006400dc035003603f406a807f01c24ff40a99441037901fe68b8101047500d600d84a50136) (q (ReplayFast.packedGroup 6 0x1fe00d943b00b901de1848000802705d40cd4005800a004a03ac005037901ce002810c80df0014081406d800a03fa031c00501e5018600280ee80bb00140744059800a039202bc00501c1015600280d680a7001406a400380362a3c04a8003044a0c241b781f72746088a024c25100dd007628d959c8033001400d8095151e006400d809500a204640218049003602540ed8a8f0cbe00742518053032a005c261965102e1014e00d809527460072024d38100910066184801880a3023400d401f803e039c112401f8242039c111401b80a2000c0528005003e013c079956f000a0144001804f01e6006c02981bd0206035400280f501d60202029c005009e03cc00f80b1000a014400181030036049407a80eb25d5006e0028051009e03cc08a8005009e03cc02880030206006c0864051800a026c0728069000a026c0728135000a027c081404f8a5a0006002800080930124103800502de0254079404d800a0062024c00505aa0062023c137065a29d40398b66805300a4579403fa7d65bec07140378e121be42f081de800f001c0b2402da7fa129c153865f14be00a6b7d93eb0d35001e09882592806060a000c0010026006400380f30052026c07440299f764b440de400180260064003823b01e6026c00080e88033004c00380f3005206f400c81030b3e029c01680e1253200da016c0d5060e00fa00cc029037a03540868003029603a4076816100320382014d4410206000c7dd80e88027001c079938101c9001e0038013012207fc04b929b0385004e0038091000e025c009803b005a505c014403b844a08ac0e7822e805b505c003809702862834b698191272e07ba011c0950432073c0f54013812e025407c803b044a03ac09c80230562089c2728013005a27649868128807700ec04b8047027a03acb838022808f00ec04b809502ca03b4b8381430047025407c81670045011611781f502f500d604a80348077025c5068225294e088a01ac1eb03ea0602014c22903ea096200ac1f7269a05ea003c007002a00a404680310052070c0b780f1040e05bc12080832a2e04b2014c1c3253607fa013c2872a4d00560038031002a009c04693810231009e00a81d5004e03e401480eb027213944ec944102a20652014c1d5282e046200ac029002a009c32f82a5006a023409c94410446024c9cb81f6806b0a94272859f01f203ac4fe8a270b7e1e7401680cf076e129c094822702720112016c481143d00a6a0b8015804e046c112808d02ca3eec00a4027806200b40ea80290232080c11d8083004e04ea016c03f005900be153816305d60842016c029044a023411d816500034cfc000817c805300a494d81d4805308ec12780da800f001c014802d011e07fa016c03100d215440734029800e4e04014808f0006089c7dd8cdb044500a604781190006089cb368128800f023c01480070006574c1134029811e08ec07b8207050e001c0374005805203740024021800607b2007cb8713f614145c64005800a003c11440178a4209e2007c0210052003c00b8307005a026c00281e5007e0822016c00f073a005a011c4e513b1003e0118005001e079401a803e801f005c0028249004600bc11d8289001e0b54083957901d604dc02381af02a6273c14f802c805f00bc010c0050041003e0028023007608ec007804903c9003e011803b0476001400781af008f04940b5842701d606ca007c04702a60014011803b0476109c16a807701d604dc4ea80f900ae034c00782df01f61b9c1bd8a75065a04540914047804600ec11d800504920a24a93822e8077008c16a8077007600d600281e5006a2fcc0d74035a5a200141248035004500ee0528369014d00d6228822e805f001494d92d1045d008e0118005041100b605e8122805300149ac81ea8047005c04d8005280207aa010d441035d005e94d822f000b01dc00b8021009600140148b2a800b005c002802903a900860178023003e0084253852d002e00140148077054e4fec08f802d03aa04c427292ef04b200d418385330a2e00ec0c186bb04fa14e428392f2807714b423c80cf039216fc07e4035854e14b411d8087050207bc2dc8587172100b667a923503d201d40304023a6b2005c0148164804300bc00b80050052075410680bf0a66006696896590475005e00b80350042005c01d8067006a008c03b801909d601fa010d4410351005e01d8067005a008c01082c1006a4d64002802900ee005c15384e5047605bc0758047025a0a045b0800f13f900ee01a8077007500b601a8077005a008c03f815327f9008601a8077253600b49ac8005040e0524010811500fd00d6027859f006a583c09c943d03564bbc0cb84c1004600bc026830c809f00bc0118005005201dc0538307006a00fe024823a806b167c00280352d1a065201ac023000a01dc00b80051a4e04fc017852d00464d640148077029203ac023970f027500be014800500ee0292011c00500ee00d403380230a5a006403f8115007d008e01781fd005e00d42cf960f00464b440da4023805e008c7988049884e167cadb403f805e4d6410c403580ee00d401dd29b005900d60179417045500be01180770076019c017852d00fe345c01a823a805f00ec011802f26b205bca1f9441025a06a401b82c100da4bbc0fd809902f100be2728023287e) (ReplayFast.packedGroup 6 0x556a015cb2b003100a60018224804f010c240402580860092011c0430065002606e80088027003c0094021803a04ba006c00d003300640008031000e00840119149004d008e01885210046007417340238a420024018802d00464ca4014800f007600d40a7802b276603346fd803d0f6e002401193290052003c015847d01a100360f38224800b0014006403f800a2a9a005c3a5001500f600284868077378c00540318016001401840379bd2002a01ad671001500ce00280a8805f0014375402d800a0822015c00503b500a600281d4804f00140ca4023800a05c2010c00502310076261800a802300f400540058022001454240118042002c015800b012e001c1128005044600449d181f6802301dc00540058016007401080290442008c01680270022002c0148023004200b401384c3045e001411d801d04420894215819103ee166401c94c7062a1edc60483750b7500b60058021005200ae011803a805300141288068802338240088038800b00840058023000a5c1c01d4027808a002a002c00b18da019c002401d8002002c01181dd01220072011c09700150086048800a803f03b4518401b8612002a008c00b012213140c8800f003e022c008801a803f0b2c005401d801600ec060929b0419006eb4c811f00d2002c08f8095001250ec11240138396472c914851d0aa9002e009801b00e60074051800b00aa01cc00e805900da009c076859128ee02e2005c00b00c600843cd84a3003e16d49b08073003a01d48a480588043007c039801d0041004e039800b00260164007929b00dd002e01a8022801300bc014800900060592004c001001616d4251879b26c200b411d8009026600ac1138027012e07a41508149042208c2005c0090266091c0008027001e002c04b807b2c9e00e2016c0090002091c12681330f4e056c15b8037005a37ec6b393390e5a3442016c027001e002c01c802d012e0522016c2d5001204cc000964f06e50026015802d0002089c1238003049a07ac0b2800f001200bc0a482830066056c5a4800b00721edc1b982a50c764dd45c740338056089c0178149000605941268247000200b40f8823b007e2d24005842900662a641a98141151500ce0f5800302ca003c004800b0f6e00ac1138141065a00ca01fc02b044e00bc0a4828321a500ce54095e714e900be0018165012e009a016c1eb000605940078009005a08ec0c58001004e12049f88181054a0dcc16793b118f500b6a768227005700ac0038218805719949ea8026805300c4013c01b00b9008e9c08058801f013c00780630046016401380290476533c8a94029801e00a4a5080568053003c039800f01ba01746ca806100564b3a013c00f01ba028a011c01300e5008602b805900f211440294017845e05eca158112801f131404b804d060200c2006c2b700ca54dc0bb400b82d2000c06e81c88013008401381ec800f0024003839f006a02341538091001a00fc00581a1001e005c32f8007073e00d425384c5060200bc13c4017802e06b49d18146802f109c0118237050206841cf832d008e032c579400f804604ec99b8194801b197c003839f006a129c1e2400b806a023c003839f007e00d404882a70cbe023400484a703aa14cc0b281310256002c016832d0502058c0148269162a113c0f18b66801703240ea4009800200d40488035011e049a003c001000e08ec15d8c31001a00ca003c035000208ec15d8c31001a00241808006801312640448276800f000411d82bb18620034004800b006a023c253808d01221e9c0ae8d17151a001c00b95c12e2e4fcc3d9865b01f24ecc042907f009619f439685ef00a2272c02d86f5031a003cb42847c801f06fc020800f00fa0b6c5d88bb50a0a280203ec1d502924ca40b8405b8f4e0d3422283d924dd01463d3815d1a2e00d404782bb07f61c34087404b81f208ec3d3869500960fec386815f0e620cf41a485bd0d8a01f424085cb16162ca40078c2916822cfc16c81b0809720842de400784760dcc11d8b230f4e19f426f8277010a5474025805100fa101423f8a51158e001c0d281a703462ca459b84cb13ed01461028245043e4e8c10e404b8c7a09a201ac01d00e5009e04a801a803f01fc037401d809e004e03f80670095000e011823b00060004009801b06de2a3a001c1a10006019c00f80688007004c00d808d0026000401180030475004e02e801d0026020200ec01300620172009c24700ba0934000802304761e9c2518013004e57f40cf80511a2e057427d85570ab6441400e8585144207b4090826900fa05b49c780850069014600080230476009c11384a30f4e57f4a84819e804f008c11d800106e6009c011823b00a24a6c113405180ba12640008089271d009e0098001004608ec3d3929b044e345c0ae82bb09b6009c090836f033d009e00089d7001a057468b824700ba08141868309149a09a403e854103da4ecc04295028027004c000402380a2017401381490122014402d80270292008c02e405b80a2009c0a4805b02664e9402e402780b60144099824700ba0b540188083004e089a028c05b00360004547805100360e7c08480892469014600d8095027601440138128810302440114035947215145644013848e01740d080350986004a03fc07f2536016203fc07f026e048411d92d100e9))) (q (ReplayFast.packedGroup 3 0x147c01b800d00e20014084400d964600340d080070046000a006c00d0032001c11d802d001e00f2016c03b001b00b42af8007047600e400685b5006900360038225001a0122016c033005a05cc11d8007094600fc1108235044a05649b0811f044602bc02f9335025100fe0198104805b05cc2af80070066128c016803f00821bdc2f481b919ce1d34a6540418946010402190490371010e382851f18ed010683184a3105a20a43ab8345068e02cc3e5937b0aa500fe100952b03721c843ab834707064ed201ed32303ed00b6016823a8077006c0f740338f3600ca01ad4b9044100ce11d8007003600e4016c221007e) (q (ReplayFast.packedGroup 2 0xac002c005001200a2002c00500360052002c00d000a1b74110822f094600740058023001e07640e881f70f6e03b40508a2a80170014006800b003a1b74110822f0946008c00781d103ee1edc0098591003d001600b8011001a128c017879b004616d49b0865f000a00940138020800b128c00e82790a3a) (ReplayFast.packedGroup 1 0x10062000c00380050045000e00180058032001c002806b00d20a1c073823b0a420b0a001c003000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37439 : (runProg 6 (evenMask 217) (s37439,get4 s37439 0) p37439).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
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
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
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
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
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
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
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
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [19, 61] [4] 0 0 (by decide))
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
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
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
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 50, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [24, 58] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [24, 58] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [24, 58] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 12] [58] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 46] [24] 0 0 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 46] [24] 0 0 (by decide))
  have Z6277 := (m.poolC false [12, 51] [24] 0 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6517 := (m.poolC false [29, 51] [24] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 51] [58] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6659 := (m.poolC false [45, 51] [58] 0 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6669 := (m.poolC false [45, 63] [24] 0 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6677 := (m.poolC false [46, 53] [24] 0 0 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6689 := (m.poolC false [51, 53] [24] 0 0 (by decide))
  have Z6691 := (m.poolC false [51, 53] [58] 0 0 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6709 := (m.poolC false [54, 63] [24] 0 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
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
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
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
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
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
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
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
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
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
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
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
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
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
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h34 h36 h38 h44 h72 h74 h85 h98 h104 h108 h119
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u34 (R u10 (R u1 Z44 1) 10) 34)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u44 (R u34 (R u10 Z2132 10) 34) 44)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have u162 := (R (R (R (R u34 (R (R Z1734 u2 2) u33 33) 34) u36 36) u38 38) u42 42)
  have u194 := (R u162 Z3632 162)
  have u195 := (R u162 Z3633 162)
  have u197 := (R u162 Z3635 162)
  have u199 := (R u162 Z3637 162)
  have u201 := (R u162 Z3639 162)
  have u202 := (R u201 Z3756 201)
  have u177 := (R Z3773 u202 202)
  have u180 := (R Z3799 u202 202)
  have u182 := (R Z3816 u202 202)
  have u200 := (R u199 Z3823 199)
  have u183 := (R Z3824 u202 202)
  have u198 := (R u197 Z3854 197)
  have u193 := (R u194 Z3866 194)
  have u196 := (R u195 Z3868 195)
  have u192 := (R Z3888 u196 196)
  have u129 := (R Z3317 u193 193)
  have u132 := (R Z3352 u196 196)
  have u134 := (R Z3375 u198 198)
  have u135 := (R Z3382 u193 193)
  have u138 := (R Z3417 u200 200)
  have u141 := (R Z3441 u193 193)
  have u144 := (R Z3470 u196 196)
  have u146 := (R Z3495 u202 202)
  have u152 := (R Z3546 u196 196)
  have u158 := (R Z3601 u198 198)
  have u163 := (R Z3642 u193 193)
  have u165 := (R Z3661 u193 193)
  have u168 := (R Z3690 u196 196)
  have u172 := (R Z3726 u196 196)
  have u174 := (R Z3745 u198 198)
  have u175 := (R Z3750 u193 193)
  have good : Claims4 f s37439 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3294,(R Z7299 u104 104),(R u1 Z9 1)⟩,⟨(R (R Z907 u2 2) u146 146),(R Z4969 u36 36),(R (R Z907 u2 2) u146 146),(R (R Z907 u2 2) u146 146)⟩,⟨(R u27 Z1559 27),(R Z5723 u42 42),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2630,(R Z6712 u119 119),Z2630,Z2630⟩⟩,⟨⟨(R Z326 u135 135),Z3835,(R Z7442 u119 119),(R Z326 u135 135)⟩,⟨Z1106,Z5126,Z1106,Z1106⟩,⟨(R (R (R Z1870 u98 98) u104 104) u108 108),Z5985,(R (R (R Z1870 u98 98) u104 104) u108 108),(R (R (R Z1870 u98 98) u104 104) u108 108)⟩,⟨Z2784,Z6833,Z2784,Z2784⟩⟩,⟨⟨(R (R Z617 u74 74) u108 108),Z4304,(R Z7566 u119 119),(R (R Z617 u74 74) u108 108)⟩,⟨Z1236,Z5325,Z1236,Z1236⟩,⟨(R u44 Z2229 44),Z6246,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 Z2938 121),(R Z6944 u119 119),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z752,(R Z4588 u36 36),Z7795,Z752⟩,⟨(R u91 Z1426 91),Z5462,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2432,Z6478,Z2432,Z2432⟩,⟨Z3181,Z7073,Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3310,(R Z7341 u119 119),(R u65 Z64 65)⟩,⟨Z936,(R Z5014 u36 36),Z936,Z936⟩,⟨(R u91 Z1597 91),(R Z5767 u36 36),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2665,Z6733,Z2665,Z2665⟩⟩,⟨⟨(R (R u72 Z401 72) u104 104),Z3886,Z7476,(R (R u72 Z401 72) u104 104)⟩,⟨(R u85 Z1128 85),(R Z5158 u42 42),(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u101 (R Z1904 u69 69) 101),Z6042,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨Z2811,(R Z6860 u104 104),Z2811,Z2811⟩⟩,⟨⟨(R u10 Z672 10),Z4368,(R Z7666 u104 104),(R u10 Z672 10)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5356,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u101 Z2311 101),Z6301,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z2974 121),Z6978,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z777,Z4652,(R (R Z7817 u104 104) u119 119),Z777⟩,⟨Z1501,Z5503,Z1501,Z1501⟩,⟨Z2449,(R Z6570 u104 104),Z2449,Z2449⟩,⟨Z3201,Z7094,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3539,Z7384,(R u65 Z130 65)⟩,⟨Z1011,Z5067,Z1011,Z1011⟩,⟨Z1643,(R Z5811 u42 42),Z1643,Z1643⟩,⟨Z2688,Z6774,Z2688,Z2688⟩⟩,⟨⟨(R (R (R u10 (R Z483 u2 2) 10) u42 42) u138 138),Z4128,Z7507,(R (R (R u10 (R Z483 u2 2) 10) u42 42) u138 138)⟩,⟨Z1158,Z5190,Z1158,Z1158⟩,⟨(R u101 Z1995 101),(R Z6093 u119 119),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2869,Z6882,Z2869,Z2869⟩⟩,⟨⟨(R u10 Z688 10),Z4452,Z7701,(R u10 Z688 10)⟩,⟨(R u27 Z1371 27),(R Z5380 u36 36),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2356,(R Z6342 u119 119),Z2356,Z2356⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7008,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z807,Z4716,(R Z7851 u119 119),Z807⟩,⟨Z1517,Z5591,Z1517,Z1517⟩,⟨(R u57 Z2490 57),(R Z6612 u104 104),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3247,(R Z7126 u119 119),Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3614,(R Z7409 u119 119),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1034,Z5090,Z1034,Z1034⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5870,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u101 (R u85 Z2745 85) 101),Z6797,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨(R u91 Z558 91),Z4240,(R Z7541 u104 104),(R u91 Z558 91)⟩,⟨Z1210,Z5261,Z1210,Z1210⟩,⟨Z2112,(R Z6137 u104 104),Z2112,Z2112⟩,⟨Z2900,Z6921,Z2900,Z2900⟩⟩,⟨⟨(R Z719 u74 74),Z4524,(R Z7770 u104 104),(R Z719 u74 74)⟩,⟨(R u91 Z1393 91),(R Z5422 u42 42),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2386,Z6400,Z2386,Z2386⟩,⟨(R u57 Z3118 57),Z7031,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z830,Z4917,Z830,Z830⟩,⟨Z1539,Z5649,Z1539,Z1539⟩,⟨Z2574,(R Z6666 u119 119),Z2574,Z2574⟩,⟨Z3274,Z7159,Z3274,Z3274⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3298,(R Z7305 u119 119),(R u65 Z19 65)⟩,⟨Z920,(R Z4982 u42 42),Z920,Z920⟩,⟨(R u27 Z1566 27),Z5737,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2645 u119 119),Z6717,(R Z2645 u119 119),(R Z2645 u119 119)⟩⟩,⟨⟨(R u72 Z336 72),Z3861,Z7457,(R u72 Z336 72)⟩,⟨Z1110,(R Z5138 u36 36),Z1110,Z1110⟩,⟨(R u37 Z1885 37),(R Z6000 u104 104),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2794,(R Z6837 u119 119),Z2794,Z2794⟩⟩,⟨⟨(R Z640 u141 141),Z4316,Z7640,(R Z640 u141 141)⟩,⟨(R u72 Z1241 72),Z5329,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R (R u44 (R (R Z2245 u36 36) u42 42) 44) u172 172),Z6257,(R (R u44 (R (R Z2245 u36 36) u42 42) 44) u172 172),(R (R u44 (R (R Z2245 u36 36) u42 42) 44) u172 172)⟩,⟨(R u121 Z2942 121),Z6950,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z759,(R Z4604 u42 42),(R Z7805 u104 104),Z759⟩,⟨(R u91 Z1430 91),(R Z5468 u36 36),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2437,(R Z6488 u119 119),Z2437,Z2437⟩,⟨Z3186,Z7078,Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3314,Z7348,(R u1 Z89 1)⟩,⟨(R u91 Z967 91),(R Z5025 u42 42),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1621,(R Z5774 u36 36),Z1621,Z1621⟩,⟨Z2675,(R Z6740 u104 104),Z2675,Z2675⟩⟩,⟨⟨(R (R u72 Z405 72) u104 104),Z4072,Z7480,(R (R u72 Z405 72) u104 104)⟩,⟨Z1132,Z5173,Z1132,Z1132⟩,⟨(R (R Z1957 u98 98) u104 104),Z6056,(R (R Z1957 u98 98) u104 104),(R (R Z1957 u98 98) u104 104)⟩,⟨(R Z2829 u183 183),Z6870,(R Z2829 u183 183),(R Z2829 u183 183)⟩⟩,⟨⟨(R u10 Z676 10),Z4400,(R Z7676 u119 119),(R u10 Z676 10)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5363 u36 36),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z2320 101),Z6316,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z2978 121),(R Z6984 u104 104),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z783,Z4668,Z7836,Z783⟩,⟨Z1505,Z5516,Z1505,Z1505⟩,⟨(R u44 Z2453 44),Z6580,(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨Z3205,Z7112,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R (R (R (R Z164 u2 2) u8 8) u36 36) u132 132),Z3564,Z7388,(R (R (R (R Z164 u2 2) u8 8) u36 36) u132 132)⟩,⟨Z1016,Z5074,Z1016,Z1016⟩,⟨Z1647,Z5847,Z1647,Z1647⟩,⟨Z2692,Z6778,Z2692,Z2692⟩⟩,⟨⟨(R u27 Z518 27),(R Z4156 u42 42),Z7511,(R u27 Z518 27)⟩,⟨(R u85 Z1176 85),Z5201,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨Z2019,Z6100,Z2019,Z2019⟩,⟨Z2873,Z6889,Z2873,Z2873⟩⟩,⟨⟨Z695,Z4468,(R Z7709 u104 104),Z695⟩,⟨(R u91 Z1380 91),Z5401,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2367,Z6365,Z2367,Z2367⟩,⟨Z3074,(R Z7013 u104 104),Z3074,Z3074⟩⟩,⟨⟨Z813,Z4732,Z813,Z813⟩,⟨(R Z1521 u158 158),Z5601,(R Z1521 u158 158),(R Z1521 u158 158)⟩,⟨(R u121 Z2523 121),(R Z6618 u104 104),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨(R Z3262 u119 119),Z7140,(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z269 u2 2) u8 8) u38 38) u134 134),Z3620,Z7428,(R (R (R (R Z269 u2 2) u8 8) u38 38) u134 134)⟩,⟨Z1038,Z5101,Z1038,Z1038⟩,⟨(R (R (R Z1786 u33 33) u36 36) u163 163),Z5910,(R (R (R Z1786 u33 33) u36 36) u163 163),(R (R (R Z1786 u33 33) u36 36) u163 163)⟩,⟨Z2762,Z6803,Z2762,Z2762⟩⟩,⟨⟨(R u10 Z576 10),Z4256,(R Z7545 u104 104),(R u10 Z576 10)⟩,⟨Z1219,Z5294,Z1219,Z1219⟩,⟨(R (R (R Z2167 u74 74) u98 98) u108 108),Z6146,(R (R (R Z2167 u74 74) u98 98) u108 108),(R (R (R Z2167 u74 74) u98 98) u108 108)⟩,⟨(R (R Z2909 u104 104) u119 119),Z6928,(R (R Z2909 u104 104) u119 119),(R (R Z2909 u104 104) u119 119)⟩⟩,⟨⟨Z724,Z4540,(R (R Z7774 u104 104) u119 119),Z724⟩,⟨(R u27 Z1398 27),Z5436,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2398,Z6458,Z2398,Z2398⟩,⟨(R u121 Z3142 121),(R Z7036 u119 119),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4925,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1543,Z5661,Z1543,Z1543⟩,⟨Z2585,(R Z6681 u119 119),Z2585,Z2585⟩,⟨Z3278,Z7163,Z3278,Z3278⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3302,Z7314,(R u65 Z25 65)⟩,⟨Z927,Z4990,Z927,Z927⟩,⟨(R u91 Z1580 91),Z5750,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2649,(R Z6723 u104 104),Z2649,Z2649⟩⟩,⟨⟨(R u72 Z382 72),Z3874,(R Z7462 u104 104),(R u72 Z382 72)⟩,⟨Z1114,Z5144,Z1114,Z1114⟩,⟨(R u101 Z1891 101),Z6018,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2799,Z6851,Z2799,Z2799⟩⟩,⟨⟨Z650,(R Z4332 u36 36),Z7654,Z650⟩,⟨Z1245,Z5340,Z1245,Z1245⟩,⟨(R u37 Z2278 37),Z6269,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z2946,Z6955,Z2946,Z2946⟩⟩,⟨⟨Z765,(R Z4620 u42 42),(R Z7809 u104 104),Z765⟩,⟨Z1470,(R Z5474 u42 42),Z1470,Z1470⟩,⟨(R u44 Z2441 44),Z6510,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3193,Z7083,Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3341,(R Z7368 u119 119),(R u65 Z115 65)⟩,⟨Z985,Z5041,Z985,Z985⟩,⟨Z1628,(R Z5780 u36 36),Z1628,Z1628⟩,⟨Z2680,(R Z6746 u119 119),Z2680,Z2680⟩⟩,⟨⟨(R u65 Z443 65),Z4092,(R Z7484 u119 119),(R u65 Z443 65)⟩,⟨Z1136,Z5177,Z1136,Z1136⟩,⟨(R u37 Z1961 37),(R Z6070 u104 104),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2861,Z6874,Z2861,Z2861⟩⟩,⟨⟨Z680,Z4416,(R Z7680 u119 119),Z680⟩,⟨Z1329,Z5371,Z1329,Z1329⟩,⟨Z2333,Z6325,Z2333,Z2333⟩,⟨(R u121 Z2982 121),Z6989,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z796,Z4684,(R Z7842 u119 119),Z796⟩,⟨Z1509,(R Z5543 u36 36),Z1509,Z1509⟩,⟨Z2465,Z6598,Z2465,Z2465⟩,⟨Z3209,(R Z7116 u119 119),Z3209,Z3209⟩⟩⟩,⟨⟨⟨Z177,Z3575,Z7399,Z177⟩,⟨Z1025,(R Z5078 u36 36),Z1025,Z1025⟩,⟨Z1651,Z5851,Z1651,Z1651⟩,⟨Z2696,Z6784,Z2696,Z2696⟩⟩,⟨⟨(R u91 Z541 91),Z4176,Z7518,(R u91 Z541 91)⟩,⟨(R u85 Z1188 85),Z5211,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u168 168),Z6112,(R (R (R Z2035 u8 8) u38 38) u168 168),(R (R (R Z2035 u8 8) u38 38) u168 168)⟩,⟨Z2877,Z6896,Z2877,Z2877⟩⟩,⟨⟨Z705,Z4488,Z7719,Z705⟩,⟨(R u91 Z1384 91),Z5405,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2374,(R Z6371 u104 104),Z2374,Z2374⟩,⟨(R Z3099 u108 108),Z7023,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u72 Z817 72),Z4908,(R u72 Z817 72),(R u72 Z817 72)⟩,⟨Z1529,(R (R Z5608 u36 36) u42 42),Z1529,Z1529⟩,⟨Z2541,(R (R Z6624 u104 104) u119 119),Z2541,Z2541⟩,⟨Z3266,Z7144,Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R u72 Z285 72),Z3780,(R Z7432 u119 119),(R u72 Z285 72)⟩,⟨(R u85 Z1073 85),Z5111,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨Z1813,Z5965,Z1813,Z1813⟩,⟨Z2771,(R Z6821 u104 104),Z2771,Z2771⟩⟩,⟨⟨(R u44 Z583 44),Z4272,(R Z7555 u119 119),(R u44 Z583 44)⟩,⟨(R (R Z1226 u8 8) u152 152),Z5313,(R (R Z1226 u8 8) u152 152),(R (R Z1226 u8 8) u152 152)⟩,⟨(R u44 Z2175 44),Z6158,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u57 Z2923 57),Z6934,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z731,(R (R Z4556 u36 36) u42 42),(R Z7785 u119 119),Z731⟩,⟨(R u27 Z1402 27),Z5442,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2414,Z6469,Z2414,Z2414⟩,⟨Z3155,Z7057,Z3155,Z3155⟩⟩,⟨⟨Z883,Z4935,Z883,Z883⟩,⟨Z1547,Z5690,Z1547,Z1547⟩,⟨(R Z2592 u98 98),(R Z6693 u119 119),(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3282,(R Z7168 u119 119),Z3282,Z3282⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3306,Z7337,(R u65 Z32 65)⟩,⟨Z932,Z4999,Z932,Z932⟩,⟨(R u91 Z1590 91),(R (R Z5757 u36 36) u42 42),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2656,Z6728,Z2656,Z2656⟩⟩,⟨⟨(R u72 Z390 72),Z3881,(R (R Z7466 u104 104) u119 119),(R u72 Z390 72)⟩,⟨(R u85 Z1124 85),(R Z5150 u36 36),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u101 Z1896 101),Z6026,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2803,Z6855,Z2803,Z2803⟩⟩,⟨⟨(R Z668 u69 69),Z4352,(R Z7662 u104 104),(R Z668 u69 69)⟩,⟨Z1254,Z5349,Z1254,Z1254⟩,⟨(R u37 Z2291 37),(R Z6285 u119 119),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 Z2951 57),Z6973,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z772,Z4636,(R (R Z7813 u104 104) u119 119),Z772⟩,⟨(R u85 Z1487 85),Z5493,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2445,Z6522,Z2445,Z2445⟩,⟨Z3197,Z7090,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3508,(R Z7374 u104 104),(R u65 Z125 65)⟩,⟨Z1002,Z5057,Z1002,Z1002⟩,⟨Z1635,(R Z5787 u36 36),Z1635,Z1635⟩,⟨Z2684,Z6768,Z2684,Z2684⟩⟩,⟨⟨(R u10 Z460 10),Z4108,(R Z7488 u119 119),(R u10 Z460 10)⟩,⟨Z1140,Z5185,Z1140,Z1140⟩,⟨(R u37 Z1971 37),Z6080,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2865,Z6878,Z2865,Z2865⟩⟩,⟨⟨(R u10 Z684 10),(R Z4436 u42 42),(R Z7685 u119 119),(R u10 Z684 10)⟩,⟨Z1355,(R Z5376 u36 36),Z1355,Z1355⟩,⟨(R (R (R Z2351 u38 38) u42 42) u174 174),Z6336,(R (R (R Z2351 u38 38) u42 42) u174 174),(R (R (R Z2351 u38 38) u42 42) u174 174)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7003,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R (R Z802 u8 8) u144 144),Z4700,(R Z7846 u119 119),(R (R Z802 u8 8) u144 144)⟩,⟨Z1513,Z5571,Z1513,Z1513⟩,⟨(R (R Z2483 u104 104) u108 108),(R Z6607 u104 104),(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,⟨Z3233,Z7122,Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u72 Z185 72),Z3593,Z7405,(R u72 Z185 72)⟩,⟨Z1029,Z5085,Z1029,Z1029⟩,⟨Z1655,Z5857,Z1655,Z1655⟩,⟨(R u37 Z2703 37),Z6789,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u91 Z550 91),Z4204,Z7536,(R u91 Z550 91)⟩,⟨Z1203,Z5221,Z1203,Z1203⟩,⟨(R u121 Z2100 121),Z6124,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2881,Z6900,Z2881,Z2881⟩⟩,⟨⟨Z712,Z4508,(R Z7725 u119 119),Z712⟩,⟨(R u91 Z1389 91),Z5414,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2379,Z6390,Z2379,Z2379⟩,⟨(R Z3103 u108 108),Z7027,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R u72 Z821 72),(R Z4912 u42 42),(R u72 Z821 72),(R u72 Z821 72)⟩,⟨Z1534,(R Z5624 u42 42),Z1534,Z1534⟩,⟨(R u34 Z2560 34),Z6657,(R u34 Z2560 34),(R u34 Z2560 34)⟩,⟨Z3270,(R Z7149 u104 104),Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R (R Z321 u8 8) u135 135),Z3792,Z7438,(R (R Z321 u8 8) u135 135)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z5120,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨Z1854,Z5973,Z1854,Z1854⟩,⟨(R (R Z2778 u38 38) u182 182),(R Z6827 u119 119),(R (R Z2778 u38 38) u182 182),(R (R Z2778 u38 38) u182 182)⟩⟩,⟨⟨(R (R Z613 u74 74) u108 108),Z4288,Z7561,(R (R Z613 u74 74) u108 108)⟩,⟨Z1232,(R Z5317 u36 36),Z1232,Z1232⟩,⟨(R Z2217 u108 108),Z6168,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2932 121),Z6940,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z739,(R Z4572 u36 36),Z7790,Z739⟩,⟨(R u91 Z1422 91),Z5452,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2421,Z6473,Z2421,Z2421⟩,⟨Z3174,(R Z7066 u119 119),Z3174,Z3174⟩⟩,⟨⟨Z896,(R Z4943 u42 42),Z896,Z896⟩,⟨Z1551,(R (R Z5708 u36 36) u42 42),Z1551,Z1551⟩,⟨Z2601,(R Z6701 u119 119),Z2601,Z2601⟩,⟨(R Z3289 u192 192),(R Z7172 u119 119),(R Z3289 u192 192),(R Z3289 u192 192)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3295,Z7301,(R u1 Z10 1)⟩,⟨(R (R Z908 u2 2) u146 146),Z4979,(R (R Z908 u2 2) u146 146),(R (R Z908 u2 2) u146 146)⟩,⟨(R u27 Z1560 27),Z5734,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2641 u119 119),Z6713,(R Z2641 u119 119),(R Z2641 u119 119)⟩⟩,⟨⟨(R u72 Z332 72),Z3858,Z7443,(R u72 Z332 72)⟩,⟨Z1107,Z5127,Z1107,Z1107⟩,⟨(R u37 Z1879 37),Z5986,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2788,Z6834,Z2788,Z2788⟩⟩,⟨⟨Z618,Z4305,(R Z7635 u104 104),Z618⟩,⟨(R u72 Z1237 72),Z5326,(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨(R u44 Z2230 44),Z6248,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 Z2939 121),Z6945,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z753,(R Z4592 u42 42),(R Z7796 u119 119),Z753⟩,⟨(R u91 Z1427 91),Z5463,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2434,Z6482,Z2434,Z2434⟩,⟨Z3182,(R Z7074 u104 104),Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3311,Z7342,(R u65 Z67 65)⟩,⟨(R u27 Z941 27),(R Z5015 u36 36),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u91 Z1598 91),(R Z5770 u36 36),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R (R Z2670 u36 36) u180 180),Z6734,(R (R Z2670 u36 36) u180 180),(R (R Z2670 u36 36) u180 180)⟩⟩,⟨⟨(R (R u72 Z402 72) u104 104),Z4052,(R Z7477 u119 119),(R (R u72 Z402 72) u104 104)⟩,⟨(R u85 Z1129 85),(R Z5161 u42 42),(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u101 Z1939 101),Z6044,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2813,(R (R Z6861 u104 104) u119 119),Z2813,Z2813⟩⟩,⟨⟨Z673,Z4372,Z7673,Z673⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5360,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u101 Z2313 101),Z6302,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z2975 121),Z6979,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z778,Z4656,Z7833,Z778⟩,⟨Z1502,Z5505,Z1502,Z1502⟩,⟨Z2450,(R Z6571 u104 104),Z2450,Z2450⟩,⟨Z3202,Z7107,Z3202,Z3202⟩⟩⟩,⟨⟨⟨Z141,Z3540,Z7385,Z141⟩,⟨Z1013,Z5069,Z1013,Z1013⟩,⟨Z1644,(R Z5812 u42 42),Z1644,Z1644⟩,⟨Z2689,Z6775,Z2689,Z2689⟩⟩,⟨⟨(R (R (R u10 (R Z484 u2 2) 10) u42 42) u138 138),Z4140,Z7508,(R (R (R u10 (R Z484 u2 2) 10) u42 42) u138 138)⟩,⟨(R Z1169 u21 21),Z5191,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u101 Z1997 101),(R Z6094 u119 119),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2870,(R Z6883 u119 119),Z2870,Z2870⟩⟩,⟨⟨(R u10 Z689 10),Z4456,(R Z7703 u119 119),(R u10 Z689 10)⟩,⟨(R u27 Z1377 27),Z5398,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2358,Z6354,Z2358,Z2358⟩,⟨Z3052,(R Z7010 u104 104),Z3052,Z3052⟩⟩,⟨⟨Z810,Z4720,(R Z7852 u119 119),Z810⟩,⟨Z1518,Z5595,Z1518,Z1518⟩,⟨(R (R Z2511 u33 33) u177 177),(R Z6613 u104 104),(R (R Z2511 u33 33) u177 177),(R (R Z2511 u33 33) u177 177)⟩,⟨(R Z3258 u119 119),Z7127,(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3615,Z7423,(R u37 (R u1 Z207 1) 37)⟩,⟨Z1035,Z5091,Z1035,Z1035⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5871,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u101 (R u85 Z2746 85) 101),(R Z6798 u104 104),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨Z560,Z4244,(R Z7542 u104 104),Z560⟩,⟨Z1212,(R Z5273 u36 36),Z1212,Z1212⟩,⟨(R (R Z2164 u98 98) u108 108),(R Z6138 u104 104),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨Z2903,(R Z6924 u104 104),Z2903,Z2903⟩⟩,⟨⟨(R Z720 u74 74),Z4528,(R Z7771 u104 104),(R Z720 u74 74)⟩,⟨Z1394,Z5424,Z1394,Z1394⟩,⟨Z2388,Z6449,Z2388,Z2388⟩,⟨(R u121 Z3132 121),(R Z7032 u119 119),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u1 Z833 1),Z4918,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1540,Z5650,Z1540,Z1540⟩,⟨Z2578,Z6669,Z2578,Z2578⟩,⟨Z3275,Z7160,Z3275,Z3275⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3299,Z7306,(R u65 Z21 65)⟩,⟨Z922,Z4986,Z922,Z922⟩,⟨(R u27 Z1570 27),Z5747,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R Z2646 u119 119),Z6719,(R Z2646 u119 119),(R Z2646 u119 119)⟩⟩,⟨⟨(R Z352 u69 69),Z3862,Z7458,(R Z352 u69 69)⟩,⟨Z1111,(R Z5139 u42 42),Z1111,Z1111⟩,⟨(R (R (R u37 (R Z1888 u33 33) 37) u38 38) u165 165),Z6005,(R (R (R u37 (R Z1888 u33 33) 37) u38 38) u165 165),(R (R (R u37 (R Z1888 u33 33) 37) u38 38) u165 165)⟩,⟨Z2795,Z6838,Z2795,Z2795⟩⟩,⟨⟨(R Z643 u141 141),Z4320,(R Z7641 u119 119),(R Z643 u141 141)⟩,⟨Z1242,(R Z5330 u36 36),Z1242,Z1242⟩,⟨(R (R u44 (R (R Z2247 u36 36) u42 42) 44) u172 172),(R Z6261 u104 104),(R (R u44 (R (R Z2247 u36 36) u42 42) 44) u172 172),(R (R u44 (R (R Z2247 u36 36) u42 42) 44) u172 172)⟩,⟨(R u121 Z2943 121),(R Z6951 u104 104),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z760,(R Z4608 u42 42),(R (R Z7806 u104 104) u119 119),Z760⟩,⟨Z1446,(R Z5469 u36 36),Z1446,Z1446⟩,⟨Z2438,Z6490,Z2438,Z2438⟩,⟨Z3187,Z7079,Z3187,Z3187⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3315,Z7349,(R u1 Z92 1)⟩,⟨(R u91 Z971 91),(R Z5028 u42 42),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1622,(R Z5775 u36 36),Z1622,Z1622⟩,⟨Z2676,Z6742,Z2676,Z2676⟩⟩,⟨⟨Z406,Z4080,(R Z7481 u119 119),Z406⟩,⟨Z1133,Z5174,Z1133,Z1133⟩,⟨Z1958,Z6058,Z1958,Z1958⟩,⟨(R Z2830 u183 183),Z6871,(R Z2830 u183 183),(R Z2830 u183 183)⟩⟩,⟨⟨(R u10 Z677 10),Z4404,Z7677,(R u10 Z677 10)⟩,⟨Z1307,(R Z5364 u42 42),Z1307,Z1307⟩,⟨(R u101 Z2322 101),(R Z6317 u104 104),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z2979 121),Z6986,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z784,Z4672,(R Z7838 u119 119),Z784⟩,⟨Z1506,Z5535,Z1506,Z1506⟩,⟨(R u44 Z2454 44),Z6587,(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨Z3206,Z7113,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R (R (R (R Z167 u2 2) u8 8) u36 36) u132 132),Z3566,(R Z7390 u119 119),(R (R (R (R Z167 u2 2) u8 8) u36 36) u132 132)⟩,⟨Z1018,Z5075,Z1018,Z1018⟩,⟨Z1648,Z5848,Z1648,Z1648⟩,⟨Z2693,Z6779,Z2693,Z2693⟩⟩,⟨⟨(R u27 Z522 27),Z4160,Z7513,(R u27 Z522 27)⟩,⟨(R u85 Z1177 85),Z5202,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R (R (R Z2032 u36 36) u38 38) u168 168),Z6105,(R (R (R Z2032 u36 36) u38 38) u168 168),(R (R (R Z2032 u36 36) u38 38) u168 168)⟩,⟨Z2874,Z6892,Z2874,Z2874⟩⟩,⟨⟨Z699,Z4472,(R (R Z7710 u104 104) u119 119),Z699⟩,⟨(R u91 Z1381 91),Z5402,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2368,Z6366,Z2368,Z2368⟩,⟨Z3089,(R (R Z7014 u104 104) u119 119),Z3089,Z3089⟩⟩,⟨⟨(R u72 Z814 72),Z4904,(R u72 Z814 72),(R u72 Z814 72)⟩,⟨(R Z1526 u158 158),Z5604,(R Z1526 u158 158),(R Z1526 u158 158)⟩,⟨(R u121 Z2525 121),(R Z6620 u104 104),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨(R Z3263 u119 119),Z7141,(R Z3263 u119 119),(R Z3263 u119 119)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z270 u2 2) u8 8) u38 38) u134 134),Z3718,Z7429,(R (R (R (R Z270 u2 2) u8 8) u38 38) u134 134)⟩,⟨Z1039,Z5102,Z1039,Z1039⟩,⟨(R (R (R Z1787 u33 33) u36 36) u163 163),Z5918,(R (R (R Z1787 u33 33) u36 36) u163 163),(R (R (R Z1787 u33 33) u36 36) u163 163)⟩,⟨Z2764,(R Z6804 u119 119),Z2764,Z2764⟩⟩,⟨⟨(R u44 (R u10 Z578 10) 44),Z4260,Z7552,(R u44 (R u10 Z578 10) 44)⟩,⟨(R Z1223 u152 152),Z5295,(R Z1223 u152 152),(R Z1223 u152 152)⟩,⟨(R (R Z2168 u74 74) u98 98),Z6148,(R (R Z2168 u74 74) u98 98),(R (R Z2168 u74 74) u98 98)⟩,⟨(R (R Z2910 u104 104) u119 119),(R Z6930 u119 119),(R (R Z2910 u104 104) u119 119),(R (R Z2910 u104 104) u119 119)⟩⟩,⟨⟨Z726,Z4544,(R Z7775 u104 104),Z726⟩,⟨(R u27 Z1399 27),Z5437,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2401,(R Z6461 u104 104),Z2401,Z2401⟩,⟨(R u121 Z3143 121),Z7053,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u65 Z866 65),Z4930,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1544,(R Z5668 u36 36),Z1544,Z1544⟩,⟨(R Z2588 u98 98),Z6688,(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨Z3279,Z7164,Z3279,Z3279⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3303,Z7316,(R u65 Z26 65)⟩,⟨Z929,Z4991,Z929,Z929⟩,⟨(R u91 Z1584 91),Z5751,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2651,Z6725,Z2651,Z2651⟩⟩,⟨⟨(R u72 Z384 72),Z3875,(R Z7463 u104 104),(R u72 Z384 72)⟩,⟨Z1115,Z5146,Z1115,Z1115⟩,⟨(R u101 Z1892 101),Z6020,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2800,Z6852,Z2800,Z2800⟩⟩,⟨⟨Z660,(R Z4336 u42 42),Z7655,Z660⟩,⟨(R u72 Z1246 72),Z5341,(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨(R u37 Z2281 37),Z6270,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u57 Z2947 57),Z6956,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z768,Z4624,(R (R Z7810 u104 104) u119 119),Z768⟩,⟨(R u85 Z1475 85),Z5490,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R u44 Z2442 44),Z6512,(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3194,Z7084,Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3456,(R Z7371 u104 104),(R u65 Z116 65)⟩,⟨Z989,Z5049,Z989,Z989⟩,⟨Z1629,(R Z5783 u36 36),Z1629,Z1629⟩,⟨Z2681,Z6747,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z447 65),Z4096,Z7485,(R u65 Z447 65)⟩,⟨Z1137,Z5180,Z1137,Z1137⟩,⟨(R u37 Z1962 37),(R Z6071 u104 104),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2862,Z6875,Z2862,Z2862⟩⟩,⟨⟨Z681,Z4424,Z7681,Z681⟩,⟨Z1344,Z5372,Z1344,Z1344⟩,⟨Z2339,Z6326,Z2339,Z2339⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z6990 u119 119),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R (R Z798 u8 8) u144 144),Z4688,Z7843,(R (R Z798 u8 8) u144 144)⟩,⟨Z1510,(R Z5547 u36 36),Z1510,Z1510⟩,⟨Z2471,Z6600,Z2471,Z2471⟩,⟨Z3210,Z7117,Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u72 Z179 72),Z3579,Z7400,(R u72 Z179 72)⟩,⟨Z1026,Z5081,Z1026,Z1026⟩,⟨Z1652,Z5852,Z1652,Z1652⟩,⟨Z2698,(R Z6785 u104 104),Z2698,Z2698⟩⟩,⟨⟨(R u91 Z544 91),Z4180,Z7519,(R u91 Z544 91)⟩,⟨(R Z1199 u119 119),Z5215,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R (R (R Z2036 u8 8) u36 36) u168 168),Z6114,(R (R (R Z2036 u8 8) u36 36) u168 168),(R (R (R Z2036 u8 8) u36 36) u168 168)⟩,⟨Z2878,Z6897,Z2878,Z2878⟩⟩,⟨⟨Z706,Z4496,Z7720,Z706⟩,⟨(R u91 Z1385 91),Z5408,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2376,(R Z6372 u104 104),Z2376,Z2376⟩,⟨Z3100,Z7024,Z3100,Z3100⟩⟩,⟨⟨(R u72 Z818 72),Z4909,(R u72 Z818 72),(R u72 Z818 72)⟩,⟨Z1530,(R Z5612 u36 36),Z1530,Z1530⟩,⟨(R u34 Z2553 34),(R Z6626 u104 104),(R u34 Z2553 34),(R u34 Z2553 34)⟩,⟨Z3267,(R Z7146 u104 104),Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u72 Z287 72),Z3783,Z7433,(R u72 Z287 72)⟩,⟨(R u85 Z1083 85),Z5115,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨Z1814,Z5966,Z1814,Z1814⟩,⟨(R (R Z2774 u38 38) u182 182),Z6823,(R (R Z2774 u38 38) u182 182),(R (R Z2774 u38 38) u182 182)⟩⟩,⟨⟨Z596,(R Z4276 u36 36),Z7557,Z596⟩,⟨(R (R Z1227 u8 8) u152 152),Z5314,(R (R Z1227 u8 8) u152 152),(R (R Z1227 u8 8) u152 152)⟩,⟨Z2196,Z6160,Z2196,Z2196⟩,⟨(R u57 Z2929 57),Z6935,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z733,(R Z4560 u36 36),Z7786,Z733⟩,⟨(R u27 Z1403 27),Z5443,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2415,Z6470,Z2415,Z2415⟩,⟨Z3158,(R Z7060 u104 104),Z3158,Z3158⟩⟩,⟨⟨Z884,Z4939,Z884,Z884⟩,⟨Z1548,Z5691,Z1548,Z1548⟩,⟨(R Z2593 u98 98),(R Z6696 u119 119),(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨Z3283,Z7169,Z3283,Z3283⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3307,Z7338,(R u65 Z33 65)⟩,⟨Z933,Z5000,Z933,Z933⟩,⟨(R u91 Z1591 91),(R (R Z5758 u36 36) u42 42),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2658,(R Z6729 u119 119),Z2658,Z2658⟩⟩,⟨⟨(R u72 Z391 72),Z3882,(R Z7467 u104 104),(R u72 Z391 72)⟩,⟨(R u85 Z1125 85),(R Z5153 u36 36),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u101 Z1898 101),Z6028,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2804,(R Z6857 u104 104),Z2804,Z2804⟩⟩,⟨⟨(R Z669 u69 69),Z4356,(R Z7663 u104 104),(R Z669 u69 69)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5350,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u101 Z2304 101),Z6293,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 Z2953 57),(R Z6974 u104 104),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z773,Z4640,(R Z7814 u104 104),Z773⟩,⟨(R u85 Z1493 85),Z5494,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R u44 Z2446 44),(R Z6525 u119 119),(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3198,Z7091,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3509,(R (R Z7375 u104 104) u119 119),(R u65 Z126 65)⟩,⟨Z1004,Z5060,Z1004,Z1004⟩,⟨Z1640,(R Z5798 u42 42),Z1640,Z1640⟩,⟨Z2685,Z6770,Z2685,Z2685⟩⟩,⟨⟨(R u10 Z471 10),Z4112,Z7503,(R u10 Z471 10)⟩,⟨Z1141,Z5187,Z1141,Z1141⟩,⟨(R u37 Z1972 37),Z6082,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2866,(R Z6879 u119 119),Z2866,Z2866⟩⟩,⟨⟨Z685,Z4440,Z7686,Z685⟩,⟨(R Z1356 u74 74),(R Z5377 u36 36),(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R (R Z2353 u38 38) u174 174),Z6338,(R (R Z2353 u38 38) u174 174),(R (R Z2353 u38 38) u174 174)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7005,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R (R Z803 u8 8) u144 144),Z4704,(R Z7848 u119 119),(R (R Z803 u8 8) u144 144)⟩,⟨Z1514,Z5583,Z1514,Z1514⟩,⟨(R Z2485 u104 104),(R Z6608 u104 104),(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨Z3234,Z7123,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u72 Z186 72),Z3594,Z7406,(R u72 Z186 72)⟩,⟨Z1030,Z5086,Z1030,Z1030⟩,⟨Z1656,Z5859,Z1656,Z1656⟩,⟨(R u101 Z2732 101),Z6790,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u91 Z554 91),Z4212,(R Z7537 u119 119),(R u91 Z554 91)⟩,⟨Z1205,Z5241,Z1205,Z1205⟩,⟨(R u121 Z2102 121),Z6125,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2884,Z6917,Z2884,Z2884⟩⟩,⟨⟨Z713,Z4512,(R Z7728 u119 119),Z713⟩,⟨(R u91 Z1390 91),Z5415,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2380,(R Z6393 u119 119),Z2380,Z2380⟩,⟨Z3105,Z7028,Z3105,Z3105⟩⟩,⟨⟨Z822,Z4913,Z822,Z822⟩,⟨Z1536,Z5636,Z1536,Z1536⟩,⟨Z2563,Z6659,Z2563,Z2563⟩,⟨Z3271,(R (R Z7150 u104 104) u119 119),Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R (R Z322 u8 8) u135 135),Z3826,Z7439,(R (R Z322 u8 8) u135 135)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z5122,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),Z5974,(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,⟨(R (R Z2779 u38 38) u182 182),Z6828,(R (R Z2779 u38 38) u182 182),(R (R Z2779 u38 38) u182 182)⟩⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z4292,(R Z7562 u119 119),(R (R Z614 u74 74) u108 108)⟩,⟨(R u72 Z1233 72),Z5320,(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨(R Z2219 u108 108),Z6233,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2933 121),Z6941,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z747,(R Z4576 u36 36),(R Z7792 u119 119),Z747⟩,⟨(R u91 Z1423 91),Z5453,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2425,Z6474,Z2425,Z2425⟩,⟨Z3178,Z7068,Z3178,Z3178⟩⟩,⟨⟨Z898,(R Z4956 u36 36),Z898,Z898⟩,⟨Z1552,(R Z5710 u36 36),Z1552,Z1552⟩,⟨Z2616,(R Z6702 u119 119),Z2616,Z2616⟩,⟨Z3291,Z7293,Z3291,Z3291⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3296,Z7303,(R u1 Z15 1)⟩,⟨(R (R Z909 u2 2) u146 146),Z4980,(R (R Z909 u2 2) u146 146),(R (R Z909 u2 2) u146 146)⟩,⟨(R u27 Z1564 27),Z5735,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R Z2642 u119 119),Z6715,(R Z2642 u119 119),(R Z2642 u119 119)⟩⟩,⟨⟨(R u72 Z334 72),Z3859,(R Z7453 u104 104),(R u72 Z334 72)⟩,⟨Z1108,Z5131,Z1108,Z1108⟩,⟨(R u37 Z1880 37),(R Z5997 u104 104),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2790,Z6835,Z2790,Z2790⟩⟩,⟨⟨Z621,Z4308,Z7637,Z621⟩,⟨Z1238,Z5327,Z1238,Z1238⟩,⟨(R u44 Z2233 44),Z6249,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z2940 121),Z6947,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z754,(R Z4596 u42 42),(R Z7803 u104 104),Z754⟩,⟨(R u91 Z1428 91),(R (R Z5464 u36 36) u42 42),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2435,(R Z6485 u119 119),Z2435,Z2435⟩,⟨Z3183,Z7076,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u98 98),Z3312,(R Z7345 u104 104),(R (R Z87 u74 74) u98 98)⟩,⟨(R u27 Z945 27),(R Z5017 u36 36),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1606,(R Z5771 u36 36),Z1606,Z1606⟩,⟨(R (R Z2673 u36 36) u180 180),Z6736,(R (R Z2673 u36 36) u180 180),(R (R Z2673 u36 36) u180 180)⟩⟩,⟨⟨(R (R u72 Z403 72) u104 104),Z4060,Z7478,(R (R u72 Z403 72) u104 104)⟩,⟨(R u85 Z1130 85),(R Z5163 u42 42),(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u101 Z1940 101),Z6046,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2815,(R Z6862 u104 104),Z2815,Z2815⟩⟩,⟨⟨Z674,Z4380,Z7674,Z674⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5361,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z2316 101),Z6305,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2976 121),(R Z6980 u119 119),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z780,Z4660,Z7834,Z780⟩,⟨Z1503,Z5507,Z1503,Z1503⟩,⟨Z2451,Z6577,Z2451,Z2451⟩,⟨Z3203,Z7109,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u8 8) u132 132),Z3543,(R Z7386 u119 119),(R (R (R Z162 u2 2) u8 8) u132 132)⟩,⟨Z1014,Z5070,Z1014,Z1014⟩,⟨Z1645,Z5829,Z1645,Z1645⟩,⟨Z2690,Z6776,Z2690,Z2690⟩⟩,⟨⟨(R (R (R u10 (R Z485 u2 2) 10) u42 42) u138 138),Z4148,Z7509,(R (R (R u10 (R Z485 u2 2) 10) u42 42) u138 138)⟩,⟨(R Z1170 u21 21),Z5192,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u101 Z1999 101),(R Z6096 u119 119),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2871,Z6886,Z2871,Z2871⟩⟩,⟨⟨(R u10 Z690 10),Z4460,(R Z7706 u104 104),(R u10 Z690 10)⟩,⟨(R u91 Z1378 91),Z5399,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2359,Z6357,Z2359,Z2359⟩,⟨(R u44 Z3069 44),(R Z7011 u104 104),(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨(R u72 Z811 72),Z4724,(R u72 Z811 72),(R u72 Z811 72)⟩,⟨Z1519,Z5596,Z1519,Z1519⟩,⟨(R u121 Z2516 121),(R Z6614 u104 104),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨(R Z3259 u119 119),(R Z7137 u104 104),(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3616,Z7425,(R u37 (R u1 Z212 1) 37)⟩,⟨Z1036,(R Z5093 u42 42),Z1036,Z1036⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5872,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2753,Z6801,Z2753,Z2753⟩⟩,⟨⟨Z565,Z4248,(R Z7543 u104 104),Z565⟩,⟨Z1214,Z5285,Z1214,Z1214⟩,⟨(R (R (R Z2165 u74 74) u98 98) u108 108),(R Z6140 u104 104),(R (R (R Z2165 u74 74) u98 98) u108 108),(R (R (R Z2165 u74 74) u98 98) u108 108)⟩,⟨(R (R Z2906 u104 104) u119 119),Z6926,(R (R Z2906 u104 104) u119 119),(R (R Z2906 u104 104) u119 119)⟩⟩,⟨⟨(R Z722 u74 74),Z4532,(R Z7772 u104 104),(R Z722 u74 74)⟩,⟨(R u27 Z1395 27),Z5431,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2389,Z6450,Z2389,Z2389⟩,⟨(R u121 Z3136 121),Z7033,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u1 Z840 1),Z4922,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1541,Z5656,Z1541,Z1541⟩,⟨Z2580,Z6672,Z2580,Z2580⟩,⟨Z3276,(R Z7161 u119 119),Z3276,Z3276⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3300,Z7309,(R u65 Z22 65)⟩,⟨Z924,Z4988,Z924,Z924⟩,⟨(R u27 Z1571 27),Z5748,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2647,Z6720,Z2647,Z2647⟩⟩,⟨⟨(R u72 Z380 72),Z3864,(R Z7459 u119 119),(R u72 Z380 72)⟩,⟨Z1112,Z5141,Z1112,Z1112⟩,⟨(R u101 Z1889 101),Z6006,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2796,(R Z6848 u104 104),Z2796,Z2796⟩⟩,⟨⟨(R Z644 u141 141),Z4324,Z7642,(R Z644 u141 141)⟩,⟨(R u72 Z1243 72),Z5333,(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨(R (R u44 (R (R Z2249 u36 36) u42 42) 44) u172 172),(R Z6262 u104 104),(R (R u44 (R (R Z2249 u36 36) u42 42) 44) u172 172),(R (R u44 (R (R Z2249 u36 36) u42 42) 44) u172 172)⟩,⟨(R u121 Z2944 121),Z6953,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z761,(R Z4612 u42 42),(R Z7807 u104 104),Z761⟩,⟨Z1447,(R Z5470 u36 36),Z1447,Z1447⟩,⟨Z2439,Z6497,Z2439,Z2439⟩,⟨Z3188,(R Z7080 u119 119),Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3316,(R Z7351 u119 119),(R u1 Z99 1)⟩,⟨(R u91 Z977 91),Z5037,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1626,(R Z5776 u36 36),Z1626,Z1626⟩,⟨Z2678,Z6743,Z2678,Z2678⟩⟩,⟨⟨(R u10 (R u1 Z408 1) 10),(R Z4084 u36 36),Z7482,(R u10 (R u1 Z408 1) 10)⟩,⟨Z1134,Z5175,Z1134,Z1134⟩,⟨(R u37 Z1959 37),Z6066,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2859,(R Z6872 u119 119),Z2859,Z2859⟩⟩,⟨⟨(R u10 Z678 10),Z4408,Z7678,(R u10 Z678 10)⟩,⟨(R u10 Z1324 10),Z5366,(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨Z2329,(R Z6318 u104 104),Z2329,Z2329⟩,⟨(R u121 Z2980 121),Z6987,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z787,Z4676,Z7839,Z787⟩,⟨Z1507,Z5538,Z1507,Z1507⟩,⟨Z2455,Z6588,Z2455,Z2455⟩,⟨Z3207,Z7114,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),Z3568,(R Z7393 u119 119),(R u72 Z172 72)⟩,⟨Z1019,Z5076,Z1019,Z1019⟩,⟨Z1649,Z5849,Z1649,Z1649⟩,⟨Z2694,Z6781,Z2694,Z2694⟩⟩,⟨⟨(R u27 Z529 27),Z4164,(R Z7514 u104 104),(R u27 Z529 27)⟩,⟨Z1180,Z5206,Z1180,Z1180⟩,⟨(R (R (R (R Z2033 u8 8) u36 36) u38 38) u168 168),Z6109,(R (R (R (R Z2033 u8 8) u36 36) u38 38) u168 168),(R (R (R (R Z2033 u8 8) u36 36) u38 38) u168 168)⟩,⟨Z2875,(R Z6893 u104 104),Z2875,Z2875⟩⟩,⟨⟨Z700,(R Z4476 u36 36),(R Z7711 u104 104),Z700⟩,⟨(R u91 Z1382 91),Z5403,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2369,(R Z6369 u104 104),Z2369,Z2369⟩,⟨Z3091,(R Z7015 u104 104),Z3091,Z3091⟩⟩,⟨⟨Z815,Z4905,Z815,Z815⟩,⟨Z1527,Z5606,Z1527,Z1527⟩,⟨(R u121 Z2529 121),(R (R Z6621 u104 104) u119 119),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3264,Z7142,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R (R (R Z271 u8 8) u38 38) u134 134),Z3763,Z7430,(R (R (R Z271 u8 8) u38 38) u134 134)⟩,⟨Z1041,Z5104,Z1041,Z1041⟩,⟨(R (R (R Z1788 u33 33) u36 36) u163 163),(R Z5922 u104 104),(R (R (R Z1788 u33 33) u36 36) u163 163),(R (R (R Z1788 u33 33) u36 36) u163 163)⟩,⟨Z2766,Z6805,Z2766,Z2766⟩⟩,⟨⟨(R u44 (R u10 Z580 10) 44),Z4264,Z7553,(R u44 (R u10 Z580 10) 44)⟩,⟨(R (R Z1224 u8 8) u152 152),Z5297,(R (R Z1224 u8 8) u152 152),(R (R Z1224 u8 8) u152 152)⟩,⟨(R (R (R Z2169 u74 74) u98 98) u108 108),Z6149,(R (R (R Z2169 u74 74) u98 98) u108 108),(R (R (R Z2169 u74 74) u98 98) u108 108)⟩,⟨(R Z2911 u104 104),Z6931,(R Z2911 u104 104),(R Z2911 u104 104)⟩⟩,⟨⟨Z728,Z4548,Z7782,Z728⟩,⟨(R u27 Z1400 27),Z5439,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R Z2403 u175 175),(R Z6462 u104 104),(R Z2403 u175 175),(R Z2403 u175 175)⟩,⟨(R u121 Z3144 121),Z7054,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4933,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1545,Z5688,Z1545,Z1545⟩,⟨(R Z2590 u98 98),Z6689,(R Z2590 u98 98),(R Z2590 u98 98)⟩,⟨Z3280,(R Z7165 u119 119),Z3280,Z3280⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3304,Z7332,(R u65 Z27 65)⟩,⟨Z930,Z4995,Z930,Z930⟩,⟨(R u91 Z1585 91),Z5752,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2652,Z6726,Z2652,Z2652⟩⟩,⟨⟨(R u72 Z385 72),Z3879,(R Z7464 u104 104),(R u72 Z385 72)⟩,⟨(R u85 Z1122 85),Z5147,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u101 Z1894 101),(R Z6021 u119 119),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2801,Z6853,Z2801,Z2801⟩⟩,⟨⟨(R Z665 u69 69),Z4344,(R Z7658 u119 119),(R Z665 u69 69)⟩,⟨(R u72 Z1247 72),Z5345,(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨(R u37 Z2284 37),Z6273,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u57 Z2948 57),(R Z6957 u119 119),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z770,Z4628,(R Z7811 u104 104),Z770⟩,⟨(R u85 Z1481 85),Z5491,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2443,Z6513,Z2443,Z2443⟩,⟨Z3195,(R Z7087 u104 104),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3463,(R Z7372 u104 104),(R u65 Z117 65)⟩,⟨Z996,Z5053,Z996,Z996⟩,⟨Z1631,(R Z5784 u36 36),Z1631,Z1631⟩,⟨Z2682,Z6764,Z2682,Z2682⟩⟩,⟨⟨(R u65 Z450 65),Z4100,(R Z7486 u119 119),(R u65 Z450 65)⟩,⟨Z1138,Z5183,Z1138,Z1138⟩,⟨(R u37 Z1969 37),(R Z6072 u104 104),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2863,(R Z6876 u119 119),Z2863,Z2863⟩⟩,⟨⟨(R u10 Z682 10),Z4428,Z7682,(R u10 Z682 10)⟩,⟨Z1351,(R (R Z5373 u36 36) u42 42),Z1351,Z1351⟩,⟨Z2345,Z6329,Z2345,Z2345⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6991,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R (R Z799 u8 8) u144 144),Z4692,(R Z7844 u119 119),(R (R Z799 u8 8) u144 144)⟩,⟨Z1511,(R Z5548 u36 36),Z1511,Z1511⟩,⟨Z2477,(R Z6605 u104 104),Z2477,Z2477⟩,⟨Z3211,Z7119,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u72 Z180 72),Z3589,Z7402,(R u72 Z180 72)⟩,⟨Z1027,Z5083,Z1027,Z1027⟩,⟨Z1653,Z5853,Z1653,Z1653⟩,⟨Z2699,Z6787,Z2699,Z2699⟩⟩,⟨⟨(R u91 Z546 91),Z4184,(R Z7531 u104 104),(R u91 Z546 91)⟩,⟨Z1201,Z5216,Z1201,Z1201⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u168 168),Z6121,(R (R (R (R Z2037 u8 8) u36 36) u38 38) u168 168),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u168 168)⟩,⟨Z2879,Z6898,Z2879,Z2879⟩⟩,⟨⟨Z707,Z4500,(R Z7721 u119 119),Z707⟩,⟨(R u91 Z1387 91),Z5409,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2377,Z6377,Z2377,Z2377⟩,⟨(R Z3101 u108 108),(R Z7025 u119 119),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z819,Z4910,Z819,Z819⟩,⟨Z1532,(R Z5613 u36 36),Z1532,Z1532⟩,⟨Z2554,(R Z6628 u104 104),Z2554,Z2554⟩,⟨Z3268,(R Z7147 u104 104),Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3784,Z7435,(R Z298 u69 69)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z5116,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨Z1815,Z5967,Z1815,Z1815⟩,⟨(R (R Z2776 u38 38) u182 182),Z6825,(R (R Z2776 u38 38) u182 182),(R (R Z2776 u38 38) u182 182)⟩⟩,⟨⟨Z608,(R Z4280 u42 42),Z7558,Z608⟩,⟨(R u72 Z1230 72),Z5315,(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨Z2207,(R Z6161 u119 119),Z2207,Z2207⟩,⟨(R u121 Z2930 121),Z6937,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z734,(R Z4564 u36 36),Z7788,Z734⟩,⟨(R u27 Z1404 27),Z5447,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2417,Z6471,Z2417,Z2417⟩,⟨Z3172,Z7062,Z3172,Z3172⟩⟩,⟨⟨Z888,Z4940,Z888,Z888⟩,⟨Z1549,Z5692,Z1549,Z1549⟩,⟨Z2594,Z6698,Z2594,Z2594⟩,⟨Z3284,(R Z7170 u119 119),Z3284,Z3284⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3308,Z7339,(R (R u65 Z34 65) u69 69)⟩,⟨Z934,Z5010,Z934,Z934⟩,⟨(R u91 Z1592 91),(R (R Z5760 u36 36) u42 42),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2660,Z6730,Z2660,Z2660⟩⟩,⟨⟨(R u72 Z393 72),Z3883,Z7474,(R u72 Z393 72)⟩,⟨(R u85 Z1126 85),(R Z5154 u36 36),(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u101 Z1899 101),Z6030,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2805,(R Z6858 u104 104),Z2805,Z2805⟩⟩,⟨⟨(R Z670 u69 69),Z4360,(R Z7664 u104 104),(R Z670 u69 69)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5351,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u101 Z2307 101),Z6294,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 Z2955 57),Z6976,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z774,Z4644,(R (R Z7815 u104 104) u119 119),Z774⟩,⟨Z1496,Z5495,Z1496,Z1496⟩,⟨(R u44 Z2447 44),(R Z6526 u119 119),(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3199,Z7092,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3510,(R Z7376 u104 104),(R u65 Z127 65)⟩,⟨Z1005,Z5062,Z1005,Z1005⟩,⟨Z1641,(R Z5799 u42 42),Z1641,Z1641⟩,⟨Z2686,(R Z6771 u104 104),Z2686,Z2686⟩⟩,⟨⟨(R (R u10 (R Z480 u2 2) 10) u138 138),Z4116,(R Z7504 u104 104),(R (R u10 (R Z480 u2 2) 10) u138 138)⟩,⟨Z1147,Z5188,Z1147,Z1147⟩,⟨(R u37 Z1973 37),Z6086,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2867,Z6880,Z2867,Z2867⟩⟩,⟨⟨Z686,Z4444,(R Z7687 u119 119),Z686⟩,⟨(R Z1357 u74 74),(R Z5378 u36 36),(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R (R (R Z2354 u38 38) u42 42) u174 174),Z6340,(R (R (R Z2354 u38 38) u42 42) u174 174),(R (R (R Z2354 u38 38) u42 42) u174 174)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7006,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u72 Z805 72),Z4708,(R Z7849 u119 119),(R u72 Z805 72)⟩,⟨Z1515,Z5585,Z1515,Z1515⟩,⟨(R (R Z2486 u104 104) u108 108),(R Z6609 u104 104),(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,⟨Z3236,Z7124,Z3236,Z3236⟩⟩⟩,⟨⟨⟨Z187,Z3595,Z7407,Z187⟩,⟨Z1031,Z5087,Z1031,Z1031⟩,⟨Z1657,Z5863,Z1657,Z1657⟩,⟨(R u101 Z2734 101),(R Z6791 u119 119),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u91 Z555 91),(R Z4216 u36 36),Z7538,(R u91 Z555 91)⟩,⟨Z1206,Z5242,Z1206,Z1206⟩,⟨(R u121 Z2106 121),Z6126,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2896,Z6918,Z2896,Z2896⟩⟩,⟨⟨Z717,(R Z4516 u36 36),(R Z7730 u119 119),Z717⟩,⟨(R u91 Z1391 91),Z5416,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2381,(R Z6394 u119 119),Z2381,Z2381⟩,⟨(R u57 Z3106 57),(R Z7029 u119 119),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u72 Z823 72),Z4914,(R u72 Z823 72),(R u72 Z823 72)⟩,⟨Z1537,Z5637,Z1537,Z1537⟩,⟨Z2568,Z6660,Z2568,Z2568⟩,⟨Z3272,(R Z7151 u104 104),Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R (R Z323 u8 8) u135 135),Z3829,Z7440,(R (R Z323 u8 8) u135 135)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z5123,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R (R (R Z1866 u98 98) u104 104) u108 108),Z5982,(R (R (R Z1866 u98 98) u104 104) u108 108),(R (R (R Z1866 u98 98) u104 104) u108 108)⟩,⟨Z2780,Z6830,Z2780,Z2780⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z4296,Z7563,(R (R Z615 u74 74) u108 108)⟩,⟨Z1234,Z5321,Z1234,Z1234⟩,⟨(R Z2220 u108 108),Z6234,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2934 121),Z6942,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z749,(R Z4580 u36 36),Z7793,Z749⟩,⟨(R u91 Z1424 91),Z5457,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2429,Z6476,Z2429,Z2429⟩,⟨Z3179,Z7070,Z3179,Z3179⟩⟩,⟨⟨Z901,(R Z4957 u42 42),Z901,Z901⟩,⟨(R u27 Z1554 27),(R Z5713 u36 36),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2618,(R Z6704 u119 119),Z2618,Z2618⟩,⟨Z3292,Z7295,Z3292,Z3292⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u33 33) u129 129),Z3297,Z7304,(R (R (R (R u1 Z18 1) u2 2) u33 33) u129 129)⟩,⟨Z913,(R Z4981 u36 36),Z913,Z913⟩,⟨(R u27 Z1565 27),Z5736,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2644,Z6716,Z2644,Z2644⟩⟩,⟨⟨(R u72 Z335 72),Z3860,Z7455,(R u72 Z335 72)⟩,⟨Z1109,Z5135,Z1109,Z1109⟩,⟨(R u37 Z1881 37),(R Z5998 u104 104),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2792,Z6836,Z2792,Z2792⟩⟩,⟨⟨Z628,Z4312,Z7638,Z628⟩,⟨(R u72 Z1239 72),Z5328,(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨(R u44 Z2242 44),Z6250,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 Z2941 121),Z6948,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z757,(R Z4600 u42 42),(R Z7804 u104 104),Z757⟩,⟨(R u91 Z1429 91),(R Z5465 u36 36),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u44 Z2436 44),(R Z6486 u119 119),(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3184,Z7077,Z3184,Z3184⟩⟩⟩,⟨⟨⟨Z88,Z3313,Z7347,Z88⟩,⟨(R u27 Z954 27),(R Z5022 u42 42),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1620,(R Z5772 u36 36),Z1620,Z1620⟩,⟨Z2674,Z6737,Z2674,Z2674⟩⟩,⟨⟨(R (R u72 Z404 72) u104 104),Z4064,Z7479,(R (R u72 Z404 72) u104 104)⟩,⟨(R u85 Z1131 85),Z5165,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u101 Z1941 101),Z6054,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2824,Z6869,Z2824,Z2824⟩⟩,⟨⟨Z675,(R Z4384 u36 36),Z7675,Z675⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5362,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u101 Z2317 101),Z6306,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z2977 121),Z6981,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z781,Z4664,(R Z7835 u119 119),Z781⟩,⟨Z1504,Z5508,Z1504,Z1504⟩,⟨(R u44 Z2452 44),Z6578,(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3204,(R Z7110 u104 104),Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R (R (R (R Z163 u2 2) u8 8) u36 36) u132 132),Z3563,Z7387,(R (R (R (R Z163 u2 2) u8 8) u36 36) u132 132)⟩,⟨Z1015,Z5072,Z1015,Z1015⟩,⟨Z1646,Z5844,Z1646,Z1646⟩,⟨Z2691,(R Z6777 u119 119),Z2691,Z2691⟩⟩,⟨⟨Z512,(R Z4152 u36 36),(R Z7510 u119 119),Z512⟩,⟨(R u85 Z1175 85),(R Z5198 u36 36),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R (R Z2009 u104 104) u119 119),Z6098,(R (R Z2009 u104 104) u119 119),(R (R Z2009 u104 104) u119 119)⟩,⟨Z2872,Z6887,Z2872,Z2872⟩⟩,⟨⟨Z691,Z4464,(R Z7707 u104 104),Z691⟩,⟨(R u91 Z1379 91),Z5400,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2365,Z6358,Z2365,Z2365⟩,⟨(R u44 Z3072 44),(R Z7012 u104 104),(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨(R u72 Z812 72),Z4728,(R u72 Z812 72),(R u72 Z812 72)⟩,⟨Z1520,(R Z5598 u36 36),Z1520,Z1520⟩,⟨(R u121 Z2519 121),(R Z6616 u104 104),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3260,Z7139,Z3260,Z3260⟩⟩⟩,⟨⟨⟨Z247,Z3619,(R Z7426 u104 104),Z247⟩,⟨Z1037,Z5098,Z1037,Z1037⟩,⟨Z1765,Z5890,Z1765,Z1765⟩,⟨Z2757,Z6802,Z2757,Z2757⟩⟩,⟨⟨(R u44 (R u10 Z569 10) 44),Z4252,(R (R Z7544 u104 104) u119 119),(R u44 (R u10 Z569 10) 44)⟩,⟨Z1216,Z5293,Z1216,Z1216⟩,⟨(R (R Z2166 u74 74) u108 108),Z6145,(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,⟨(R (R Z2908 u104 104) u119 119),Z6927,(R (R Z2908 u104 104) u119 119),(R (R Z2908 u104 104) u119 119)⟩⟩,⟨⟨(R Z723 u74 74),Z4536,(R Z7773 u104 104),(R Z723 u74 74)⟩,⟨(R u27 Z1396 27),Z5432,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2392,Z6457,Z2392,Z2392⟩,⟨(R u121 Z3138 121),(R Z7034 u119 119),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u65 Z859 65),Z4924,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1542,Z5659,Z1542,Z1542⟩,⟨Z2582,Z6677,Z2582,Z2582⟩,⟨Z3277,Z7162,Z3277,Z3277⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3301,(R Z7312 u104 104),(R u65 Z23 65)⟩,⟨Z925,Z4989,Z925,Z925⟩,⟨(R u27 Z1572 27),Z5749,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2648,Z6722,Z2648,Z2648⟩⟩,⟨⟨(R u72 Z381 72),Z3873,Z7460,(R u72 Z381 72)⟩,⟨Z1113,Z5142,Z1113,Z1113⟩,⟨(R u101 Z1890 101),Z6008,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2797,Z6850,Z2797,Z2797⟩⟩,⟨⟨Z647,Z4328,(R Z7652 u104 104),Z647⟩,⟨(R u72 Z1244 72),Z5338,(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨Z2276,(R Z6264 u104 104),Z2276,Z2276⟩,⟨(R u121 Z2945 121),Z6954,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z764,(R Z4616 u42 42),(R Z7808 u104 104),Z764⟩,⟨(R Z1469 u21 21),(R Z5472 u36 36),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R u44 Z2440 44),Z6509,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3192,Z7081,Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3339,(R Z7362 u104 104),(R u1 Z101 1)⟩,⟨(R u91 Z980 91),Z5039,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1627,(R Z5779 u36 36),Z1627,Z1627⟩,⟨Z2679,Z6745,Z2679,Z2679⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),(R Z4088 u42 42),Z7483,(R u10 (R u1 Z411 1) 10)⟩,⟨Z1135,Z5176,Z1135,Z1135⟩,⟨(R u37 Z1960 37),(R Z6069 u104 104),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2860,Z6873,Z2860,Z2860⟩⟩,⟨⟨Z679,Z4412,Z7679,Z679⟩,⟨(R u10 Z1327 10),Z5370,(R u10 Z1327 10),(R u10 Z1327 10)⟩,⟨Z2332,(R Z6320 u104 104),Z2332,Z2332⟩,⟨(R u121 Z2981 121),Z6988,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z789,Z4680,(R Z7840 u119 119),Z789⟩,⟨Z1508,(R (R Z5542 u36 36) u42 42),Z1508,Z1508⟩,⟨Z2464,(R Z6596 u119 119),Z2464,Z2464⟩,⟨Z3208,Z7115,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),Z3572,(R Z7395 u119 119),(R u72 Z174 72)⟩,⟨Z1022,Z5077,Z1022,Z1022⟩,⟨Z1650,Z5850,Z1650,Z1650⟩,⟨Z2695,Z6782,Z2695,Z2695⟩⟩,⟨⟨(R u27 Z531 27),Z4168,Z7516,(R u27 Z531 27)⟩,⟨(R u85 Z1186 85),Z5209,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u168 168),Z6110,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u168 168),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u168 168)⟩,⟨Z2876,Z6895,Z2876,Z2876⟩⟩,⟨⟨Z701,Z4484,Z7718,Z701⟩,⟨(R u91 Z1383 91),Z5404,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2371,(R Z6370 u104 104),Z2371,Z2371⟩,⟨Z3096,Z7022,Z3096,Z3096⟩⟩,⟨⟨Z816,Z4906,Z816,Z816⟩,⟨Z1528,Z5607,Z1528,Z1528⟩,⟨Z2537,(R (R Z6622 u104 104) u119 119),Z2537,Z2537⟩,⟨Z3265,(R Z7143 u119 119),Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u38 38) u134 134),Z3776,Z7431,(R (R (R Z272 u2 2) u38 38) u134 134)⟩,⟨(R u85 Z1070 85),(R Z5106 u42 42),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1812,Z5954,Z1812,Z1812⟩,⟨Z2768,Z6818,Z2768,Z2768⟩⟩,⟨⟨(R u44 (R u10 Z581 10) 44),Z4268,Z7554,(R u44 (R u10 Z581 10) 44)⟩,⟨(R (R Z1225 u8 8) u152 152),Z5309,(R (R Z1225 u8 8) u152 152),(R (R Z1225 u8 8) u152 152)⟩,⟨Z2170,Z6153,Z2170,Z2170⟩,⟨(R u57 Z2915 57),Z6932,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z729,Z4552,Z7784,Z729⟩,⟨(R u27 Z1401 27),Z5441,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R Z2406 u175 175),(R Z6464 u104 104),(R Z2406 u175 175),(R Z2406 u175 175)⟩,⟨(R u121 Z3150 121),Z7056,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4934,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1546,Z5689,Z1546,Z1546⟩,⟨(R Z2591 u98 98),Z6691,(R Z2591 u98 98),(R Z2591 u98 98)⟩,⟨Z3281,Z7167,Z3281,Z3281⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3305,(R Z7335 u104 104),(R u65 Z31 65)⟩,⟨Z931,Z4997,Z931,Z931⟩,⟨(R u91 Z1586 91),(R (R Z5754 u36 36) u42 42),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2654,Z6727,Z2654,Z2654⟩⟩,⟨⟨(R u72 Z387 72),Z3880,(R Z7465 u104 104),(R u72 Z387 72)⟩,⟨(R u85 Z1123 85),(R Z5149 u36 36),(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R u101 Z1895 101),(R Z6024 u119 119),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2802,(R Z6854 u119 119),Z2802,Z2802⟩⟩,⟨⟨(R Z666 u69 69),Z4348,(R Z7661 u104 104),(R Z666 u69 69)⟩,⟨Z1249,Z5347,Z1249,Z1249⟩,⟨(R u37 Z2285 37),Z6277,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 Z2950 57),Z6971,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z771,Z4632,(R Z7812 u104 104),Z771⟩,⟨(R u85 Z1482 85),Z5492,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2444,Z6517,Z2444,Z2444⟩,⟨Z3196,Z7089,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3465,(R Z7373 u104 104),(R u65 Z118 65)⟩,⟨Z1001,Z5055,Z1001,Z1001⟩,⟨Z1634,(R Z5785 u36 36),Z1634,Z1634⟩,⟨Z2683,Z6767,Z2683,Z2683⟩⟩,⟨⟨(R Z455 u74 74),Z4104,Z7487,(R Z455 u74 74)⟩,⟨Z1139,Z5184,Z1139,Z1139⟩,⟨(R u37 Z1970 37),Z6078,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2864,Z6877,Z2864,Z2864⟩⟩,⟨⟨(R u10 Z683 10),(R Z4432 u36 36),(R Z7683 u119 119),(R u10 Z683 10)⟩,⟨(R Z1354 u74 74),(R Z5375 u36 36),(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R (R (R Z2350 u38 38) u42 42) u174 174),Z6333,(R (R (R Z2350 u38 38) u42 42) u174 174),(R (R (R Z2350 u38 38) u42 42) u174 174)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7001 u104 104),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R (R Z801 u8 8) u144 144),Z4696,Z7845,(R (R Z801 u8 8) u144 144)⟩,⟨Z1512,Z5567,Z1512,Z1512⟩,⟨(R (R Z2482 u104 104) u108 108),(R Z6606 u104 104),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3219,(R Z7120 u104 104),Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u72 Z184 72),Z3591,(R Z7403 u104 104),(R u72 Z184 72)⟩,⟨Z1028,Z5084,Z1028,Z1028⟩,⟨Z1654,Z5854,Z1654,Z1654⟩,⟨Z2700,Z6788,Z2700,Z2700⟩⟩,⟨⟨(R u91 Z548 91),Z4188,Z7533,(R u91 Z548 91)⟩,⟨Z1202,Z5218,Z1202,Z1202⟩,⟨(R u121 Z2093 121),Z6122,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2880,(R Z6899 u119 119),Z2880,Z2880⟩⟩,⟨⟨Z711,Z4504,Z7724,Z711⟩,⟨(R u91 Z1388 91),Z5412,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2378,Z6381,Z2378,Z2378⟩,⟨(R Z3102 u108 108),Z7026,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u72 Z820 72),(R Z4911 u36 36),(R u72 Z820 72),(R u72 Z820 72)⟩,⟨Z1533,(R Z5621 u42 42),Z1533,Z1533⟩,⟨(R u34 Z2557 34),Z6654,(R u34 Z2557 34),(R u34 Z2557 34)⟩,⟨Z3269,(R Z7148 u104 104),Z3269,Z3269⟩⟩⟩,⟨⟨⟨Z300,Z3786,(R Z7436 u104 104),Z300⟩,⟨(R u85 (R Z1091 u69 69) 85),(R Z5117 u36 36),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨Z1817,Z5970,Z1817,Z1817⟩,⟨(R (R Z2777 u38 38) u182 182),Z6826,(R (R Z2777 u38 38) u182 182),(R (R Z2777 u38 38) u182 182)⟩⟩,⟨⟨(R Z612 u74 74),Z4284,(R Z7559 u119 119),(R Z612 u74 74)⟩,⟨Z1231,Z5316,Z1231,Z1231⟩,⟨Z2214,(R Z6162 u119 119),Z2214,Z2214⟩,⟨(R u121 Z2931 121),(R Z6938 u104 104),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z738,(R Z4568 u36 36),(R Z7789 u119 119),Z738⟩,⟨(R u91 Z1421 91),Z5450,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2418,Z6472,Z2418,Z2418⟩,⟨Z3173,Z7065,Z3173,Z3173⟩⟩,⟨⟨Z894,(R Z4942 u36 36),Z894,Z894⟩,⟨Z1550,Z5699,Z1550,Z1550⟩,⟨Z2600,Z6700,Z2600,Z2600⟩,⟨(R Z3288 u192 192),Z7171,(R Z3288 u192 192),(R Z3288 u192 192)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3309,Z7340,(R u65 Z62 65)⟩,⟨Z935,(R (R Z5012 u36 36) u42 42),Z935,Z935⟩,⟨(R u91 Z1596 91),(R Z5764 u36 36),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2662,Z6732,Z2662,Z2662⟩⟩,⟨⟨(R u72 Z396 72),Z3884,Z7475,(R u72 Z396 72)⟩,⟨(R u85 Z1127 85),(R Z5156 u36 36),(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u101 Z1901 101),Z6038,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2810,(R Z6859 u104 104),Z2810,Z2810⟩⟩,⟨⟨Z671,Z4364,(R (R Z7665 u104 104) u119 119),Z671⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5352,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u101 Z2310 101),Z6296,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2973 121),Z6977,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z775,Z4648,(R Z7816 u104 104),Z775⟩,⟨Z1500,Z5496,Z1500,Z1500⟩,⟨(R u44 Z2448 44),(R Z6569 u104 104),(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3200,(R Z7093 u119 119),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3512,Z7383,(R u65 Z129 65)⟩,⟨Z1008,Z5066,Z1008,Z1008⟩,⟨Z1642,(R Z5800 u42 42),Z1642,Z1642⟩,⟨Z2687,Z6773,Z2687,Z2687⟩⟩,⟨⟨(R (R (R u10 (R Z481 u2 2) 10) u42 42) u138 138),Z4120,Z7506,(R (R (R u10 (R Z481 u2 2) 10) u42 42) u138 138)⟩,⟨Z1148,Z5189,Z1148,Z1148⟩,⟨(R u37 Z1974 37),Z6090,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2868,(R Z6881 u119 119),Z2868,Z2868⟩⟩,⟨⟨Z687,Z4448,(R Z7697 u104 104),Z687⟩,⟨(R Z1358 u74 74),(R Z5379 u36 36),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R (R (R Z2355 u38 38) u42 42) u174 174),(R Z6341 u119 119),(R (R (R Z2355 u38 38) u42 42) u174 174),(R (R (R Z2355 u38 38) u42 42) u174 174)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7007 u119 119),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z806,Z4712,Z7850,Z806⟩,⟨Z1516,Z5587,Z1516,Z1516⟩,⟨(R (R Z2487 u104 104) u108 108),(R Z6610 u104 104),(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,⟨Z3240,Z7125,Z3240,Z3240⟩⟩⟩,⟨⟨⟨Z191,Z3596,Z7408,Z191⟩,⟨Z1033,Z5089,Z1033,Z1033⟩,⟨Z1658,Z5869,Z1658,Z1658⟩,⟨(R u101 (R u85 Z2736 85) 101),Z6792,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨(R u91 Z557 91),Z4228,(R Z7540 u104 104),(R u91 Z557 91)⟩,⟨Z1208,Z5244,Z1208,Z1208⟩,⟨(R u121 Z2109 121),Z6128,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2898,Z6920,Z2898,Z2898⟩⟩,⟨⟨(R Z718 u74 74),(R Z4520 u42 42),(R Z7732 u119 119),(R Z718 u74 74)⟩,⟨(R u91 Z1392 91),Z5417,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2382,Z6398,Z2382,Z2382⟩,⟨(R u57 Z3112 57),Z7030,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z826,Z4915,Z826,Z826⟩,⟨Z1538,Z5644,Z1538,Z1538⟩,⟨Z2571,(R Z6665 u119 119),Z2571,Z2571⟩,⟨Z3273,Z7158,Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R (R Z324 u8 8) u135 135),Z3830,Z7441,(R (R Z324 u8 8) u135 135)⟩,⟨Z1095,Z5124,Z1095,Z1095⟩,⟨(R (R Z1867 u98 98) u104 104),Z5984,(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨Z2781,(R Z6831 u104 104),Z2781,Z2781⟩⟩,⟨⟨(R Z616 u108 108),Z4300,(R Z7564 u119 119),(R Z616 u108 108)⟩,⟨(R u72 Z1235 72),Z5324,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨Z2222,Z6237,Z2222,Z2222⟩,⟨(R u121 Z2937 121),Z6943,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z751,(R Z4584 u36 36),(R Z7794 u119 119),Z751⟩,⟨(R u91 Z1425 91),Z5460,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2430,Z6477,Z2430,Z2430⟩,⟨Z3180,Z7071,Z3180,Z3180⟩⟩,⟨⟨(R (R Z906 u2 2) u146 146),Z4960,(R (R Z906 u2 2) u146 146),(R (R Z906 u2 2) u146 146)⟩,⟨(R u27 Z1558 27),(R Z5721 u42 42),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2623,(R Z6709 u119 119),Z2623,Z2623⟩,⟨Z3293,Z7296,Z3293,Z3293⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37439 ok37439)
