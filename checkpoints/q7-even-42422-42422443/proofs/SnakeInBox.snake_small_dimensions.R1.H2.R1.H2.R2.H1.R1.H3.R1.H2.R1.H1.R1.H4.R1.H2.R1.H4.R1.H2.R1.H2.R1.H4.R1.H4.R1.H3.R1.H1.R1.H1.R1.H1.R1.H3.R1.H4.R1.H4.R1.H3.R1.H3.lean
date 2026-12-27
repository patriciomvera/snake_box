import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H3_R1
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
private def s39227 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227941) (lf 1044957166320730126) (lf 57349)) (node (lf 15973343398) (lf 837768496066019380) (lf 15973343398) (lf 15973343398)) (node (lf 14832804051) (lf 9371783751342576058408) (lf 14832804051) (lf 14832804051)) (node (lf 61030076833839) (lf 1044933530176258074) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1728659) (lf 3293533) (lf 8707854084876131860516) (lf 1728659)) (node (lf 3825541145) (lf 1026937272601968724) (lf 3825541145) (lf 3825541145)) (node (lf 139103322218653) (lf 900825490267832366) (lf 139103322218653) (lf 139103322218653)) (node (lf 8121131061) (lf 1071978769118249054) (lf 8121131061) (lf 8121131061))) (node (node (lf 10551960982613777399830) (lf 878294296514854936) (lf 8707863110767084290118) (lf 10551960982613777399830)) (node (lf 139101174472861) (lf 8486258962213521129496) (lf 139101174472861) (lf 139101174472861)) (node (lf 107598678076773038304280612) (lf 1117024662405972080) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 114852675792889672658419772) (lf 999907975236206600) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 15503581351) (lf 878297596123529256) (lf 15503581351) (lf 15503581351)) (node (lf 127008023060679) (lf 8264979100320919928860) (lf 127008023060679) (lf 127008023060679)) (node (lf 136904835915977) (lf 130849266098184) (lf 136904835915977) (lf 136904835915977)) (node (lf 116061638510494949099438144) (lf 999907975236206604) (lf 116061638510494949099438144) (lf 116061638510494949099438144)))) (node (node (node (lf 1138823) (lf 3424565) (lf 7231970438291049119770) (lf 1138823)) (node (lf 1369155863667130408) (lf 109963646165050) (lf 1369155863667130408) (lf 1369155863667130408)) (node (lf 1108007568553951382) (lf 8412724196293774934056) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9372026984762365821102) (lf 1062947929356861476) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 2080579607) (lf 3457383) (lf 8781532987974186729532) (lf 2080579607)) (node (lf 4228341787) (lf 1026943869671735392) (lf 4228341787) (lf 4228341787)) (node (lf 140202833862875) (lf 9150620984139798331438) (lf 140202833862875) (lf 140202833862875)) (node (lf 16443416757) (lf 127550328242184) (lf 16443416757) (lf 16443416757))) (node (node (lf 12953297049) (lf 1026904287253135384) (lf 8707908159957497610334) (lf 12953297049)) (node (lf 4228243487) (lf 963880281621315608) (lf 4228243487) (lf 4228243487)) (node (lf 134706081079493) (lf 9150593984532266614870) (lf 134706081079493) (lf 134706081079493)) (node (lf 139104664527037) (lf 1153049056546455560) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 127555698237606) (lf 1080956278874701864) (lf 127555698237606) (lf 127555698237606)) (node (lf 876611) (lf 8486511165991677591580) (lf 876611) (lf 876611)) (node (lf 9150634525732254580904) (lf 120954265763852) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 141303956250817) (lf 1153049056546455564) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 4630814725) (lf 3350935) (lf 8781541976481743814682) (lf 4630814725)) (node (lf 12685090997) (lf 954870336271843392) (lf 12685090997) (lf 12685090997)) (node (lf 1549304248285167640) (lf 8264925065921484406828) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 141303419363565) (lf 1153057306910392380) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 50031738707987) (lf 3342703) (lf 8707908141265799938108) (lf 50031738707987)) (node (lf 33539064504349) (lf 1117018065000661092) (lf 33539064504349) (lf 33539064504349)) (node (lf 8657838175) (lf 8412724206189379584058) (lf 8657838175) (lf 8657838175)) (node (lf 141303956185273) (lf 846761396367736840) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 29140078370853) (lf 878307490923020316) (lf 29140078370853) (lf 29140078370853)) (node (lf 11806492703664705601592) (lf 9298194924635115274264) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 131407277777095) (lf 9298276037806919712880) (lf 131407277777095) (lf 131407277777095)) (node (lf 141304358887615) (lf 882790193923571724) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 7315234853) (lf 954870334929666092) (lf 7315234853) (lf 7315234853)) (node (lf 5302181903) (lf 8264952079822667284510) (lf 5302181903) (lf 5302181903)) (node (lf 16846282987) (lf 103366105989134) (lf 16846282987) (lf 16846282987)) (node (lf 3178761) (lf 990882084149297166) (lf 3178761) (lf 3178761)))) (node (node (node (lf 9740061028098481635332) (lf 3293511) (lf 8560136017098110894116) (lf 9740061028098481635332)) (node (lf 1466519) (lf 117661167542358) (lf 1466519) (lf 1466519)) (node (lf 1810525) (lf 963880282963492908) (lf 1810525) (lf 1810525)) (node (lf 2007267) (lf 1153057307447263300) (lf 2007267) (lf 2007267))) (node (node (lf 1279072875734867980) (lf 3219847) (lf 8560289157077627813956) (lf 1279072875734867980)) (node (lf 95509714830349899919687724) (lf 1144050657881211000) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 7181492323) (lf 9298239982621621616704) (lf 7181492323) (lf 7181492323)) (node (lf 17114816747) (lf 1153011673150554120) (lf 17114816747) (lf 17114816747))) (node (node (lf 125905692565637) (lf 1144021518205829148) (lf 125905692565637) (lf 125905692565637)) (node (lf 1459221260487139394) (lf 9150341751067296202780) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 62129454243881) (lf 90167939727368) (lf 62129454243881) (lf 62129454243881)) (node (lf 70927023808609) (lf 882808885621522444) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 15839109284) (lf 878307492130979886) (lf 15839109284) (lf 15839109284)) (node (lf 1974473) (lf 9150359772062875484200) (lf 1974473) (lf 1974473)) (node (lf 139104127639781) (lf 127550328561678) (lf 139104127639781) (lf 139104127639781)) (node (lf 3326223) (lf 999906875724562446) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 155655) (lf 3195179) (lf 1062977062656868366) (lf 155655)) (node (lf 4362461229) (lf 954870335466537012) (lf 4362461229) (lf 4362461229)) (node (lf 16443482325) (lf 1008916278968844328) (lf 16443482325) (lf 16443482325)) (node (lf 110620845065368920025317422) (lf 846775147242684452) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 14295474329) (lf 3318163) (lf 8707863092075386617892) (lf 14295474329)) (node (lf 12416622761) (lf 1117009265149542484) (lf 12416622761) (lf 12416622761)) (node (lf 1135030266232520860) (lf 1008916279371497518) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 7852564565) (lf 1153049059969204328) (lf 7852564565) (lf 7852564565))) (node (node (lf 14966579355) (lf 878300893584719896) (lf 9445777909713082318918) (lf 14966579355)) (node (lf 139100905906333) (lf 9150359763266782461976) (lf 139100905906333) (lf 139100905906333)) (node (lf 130307766132963) (lf 8265105231896812109908) (lf 130307766132963) (lf 130307766132963)) (node (lf 141304224768221) (lf 1153030364848504840) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 2751782921) (lf 864783496760524840) (lf 2751782921) (lf 2751782921)) (node (lf 7896134315035445444742) (lf 900825489059872796) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 132506789388489) (lf 140749501890568) (lf 132506789388489) (lf 132506789388489)) (node (lf 141304359002337) (lf 1153030364848504844) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 1335435) (lf 3359031) (lf 8781496940485470027802) (lf 1335435)) (node (lf 483379) (lf 1026922978950807610) (lf 483379) (lf 483379)) (node (lf 6510272597) (lf 9298167911833444024360) (lf 6510272597) (lf 6510272597)) (node (lf 62129856946281) (lf 1153019921904435236) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 14429659287) (lf 3178861) (lf 8707755018878469062716) (lf 14429659287)) (node (lf 138001394393243) (lf 1080987063388209219) (lf 138001394393243) (lf 138001394393243)) (node (lf 140202699612375) (lf 7084387492795500675124) (lf 140202699612375) (lf 140202699612375)) (node (lf 974951) (lf 84664140283912) (lf 974951) (lf 974951))) (node (node (lf 1581209) (lf 1116976279800709144) (lf 9445795937305731367006) (lf 1581209)) (node (lf 12953575599) (lf 7896161310237346398232) (lf 12953575599) (lf 12953575599)) (node (lf 9003074085041039229124) (lf 8855464099248444571744) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 9445872513900345131196) (lf 84664140283916) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1342104577880981538) (lf 1135014319756378152) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 1794255) (lf 8855464061865049227292) (lf 1794255) (lf 1794255)) (node (lf 7315742819) (lf 135805256138764) (lf 7315742819) (lf 7315742819)) (node (lf 9482770506747171569856) (lf 846761396367736846) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 1105927) (lf 3522881) (lf 8781641055673546145818) (lf 1105927)) (node (lf 16443220149) (lf 1026926277485690944) (lf 16443220149) (lf 16443220149)) (node (lf 6241869851) (lf 9371729710346070769708) (lf 6241869851) (lf 6241869851)) (node (lf 17248952559) (lf 999906881429028932) (lf 17248952559) (lf 17248952559))) (node (node (lf 6862900449933387776138) (lf 3391859) (lf 9445804925813288452156) (lf 6862900449933387776138)) (node (lf 68723570860061) (lf 1144039662764933220) (lf 68723570860061) (lf 68723570860061)) (node (lf 141302345490653) (lf 9150620990736868098106) (lf 141302345490653) (lf 141302345490653)) (node (lf 1121531563521933496) (lf 999883785980035080) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 88253503491431971867082756) (lf 954870333855924252) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 17248559293) (lf 8412426952121298173980) (lf 17248559293) (lf 17248559293)) (node (lf 131407143526567) (lf 16576307214) (lf 131407143526567) (lf 131407143526567)) (node (lf 140203773386943) (lf 1044919782924828684) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 4094009381) (lf 1026927928967725100) (lf 4094009381) (lf 4094009381)) (node (lf 1695943) (lf 8412553054010376405022) (lf 1695943) (lf 1695943)) (node (lf 68727060930661) (lf 135802839924750) (lf 68727060930661) (lf 68727060930661)) (node (lf 3326217) (lf 1071946878649925646) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1188972293469052932) (lf 3244363) (lf 8117450188125295378468) (lf 1188972293469052932)) (node (lf 1368215) (lf 126457260105830) (lf 1368215) (lf 1368215)) (node (lf 53332555767837) (lf 9150539918246993887276) (lf 53332555767837) (lf 53332555767837)) (node (lf 2023603) (lf 1071965570347876403) (lf 2023603) (lf 2023603))) (node (node (lf 12684861595) (lf 3473789) (lf 8707908145663846449220) (lf 12684861595)) (node (lf 106115557187765) (lf 6862891440528599253016) (lf 106115557187765) (lf 106115557187765)) (node (lf 8634112179769926238370) (lf 9372081002112122585152) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 16846119099) (lf 1044938474622779400) (lf 16846119099) (lf 16846119099))) (node (node (lf 8412526037914533249156) (lf 109964250300446) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 125908377215173) (lf 7084324429206577840156) (lf 125908377215173) (lf 125908377215173)) (node (lf 66527500738601) (lf 107760126033928) (lf 66527500738601) (lf 66527500738601)) (node (lf 70927023611969) (lf 1044938474622779404) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 1433647) (lf 1008901983371526190) (lf 1433647) (lf 1433647)) (node (lf 102157552558725185994768402) (lf 8264925063722461151272) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 132507057823917) (lf 129749620252686) (lf 132507057823917) (lf 132507057823917)) (node (lf 3277083) (lf 1153029265336860686) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 548883) (lf 3178801) (lf 1153051255569743886) (lf 548883)) (node (lf 7583834159) (lf 1026927929504596020) (lf 7583834159) (lf 7583834159)) (node (lf 6376054867) (lf 7896161319033439420456) (lf 6376054867) (lf 6376054867)) (node (lf 140203907735783) (lf 1112496871106445348) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 14295670917) (lf 3375461) (lf 9445777891021384646692) (lf 14295670917)) (node (lf 12953526425) (lf 1008923973604081750) (lf 12953526425) (lf 12953526425)) (node (lf 69825498701911) (lf 1117002670428586030) (lf 69825498701911) (lf 69825498701911)) (node (lf 16712114405) (lf 939622408) (lf 16712114405) (lf 16712114405))) (node (node (lf 1302685) (lf 878307490654584856) (lf 8707863122861712195676) (lf 1302685)) (node (lf 9298010295745849426076) (lf 8412526029114077249560) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 130307497681061) (lf 9150593983432754987092) (lf 130307497681061) (lf 130307497681061)) (node (lf 139105067049149) (lf 1071977664975962120) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 3825541129) (lf 954855489308098600) (lf 3825541129) (lf 3825541129)) (node (lf 128106595147973) (lf 9150449837458353291292) (lf 128106595147973) (lf 128106595147973)) (node (lf 128108474212521) (lf 98417296834572) (lf 128108474212521) (lf 128108474212521)) (node (lf 141304358969537) (lf 1071977664975962124) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 1597603) (lf 3506487) (lf 8191237158922709663770) (lf 1597603)) (node (lf 1532083) (lf 1080971125435793466) (lf 1532083) (lf 1532083)) (node (lf 6510272537) (lf 9150611973642008690728) (lf 6510272537) (lf 6510272537)) (node (lf 7584211049) (lf 999902483382517820) (lf 7584211049) (lf 7584211049))) (node (node (lf 7895918115861830975622) (lf 3309933) (lf 8560280145480326545468) (lf 7895918115861830975622)) (node (lf 1126003273486450842) (lf 1135030260728823904) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 9371954918371161194702) (lf 8265006135112823734324) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 2023655) (lf 108856348885000) (lf 2023655) (lf 2023655))) (node (node (lf 1008911880251736216) (lf 878294296783290396) (lf 9445804952201567518828) (lf 1008911880251736216)) (node (lf 12819325087) (lf 9150548914451132366872) (lf 12819325087) (lf 12819325087)) (node (lf 9003074083391570215076) (lf 9372026976508780085344) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 9445872510601273245884) (lf 108856348885004) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1342130966965370914) (lf 810742500255236140) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 1925315) (lf 9150666010240467468316) (lf 1925315) (lf 1925315)) (node (lf 8255299691) (lf 130849870561292) (lf 8255299691) (lf 8255299691)) (node (lf 3162371) (lf 999883785980035086) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4764803079) (lf 3227973) (lf 9445777885523826507802) (lf 4764803079)) (node (lf 93696104730989123072213014) (lf 1080971125838446656) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 16846135515) (lf 8264979109117012951084) (lf 16846135515) (lf 16846135515)) (node (lf 17248952553) (lf 1044942873676283972) (lf 17248952553) (lf 17248952553))) (node (node (lf 8043618172539877081226) (lf 3539315) (lf 8707755023276515573828) (lf 8043618172539877081226)) (node (lf 35738221912093) (lf 1144040762276560998) (lf 35738221912093) (lf 35738221912093)) (node (lf 17248821471) (lf 9371900858127027437632) (lf 17248821471) (lf 17248821471)) (node (lf 8389615675) (lf 1153006175592333320) (lf 8389615675) (lf 8389615675))) (node (node (lf 99517413499043) (lf 1008913529384468508) (lf 99517413499043) (lf 99517413499043)) (node (lf 565315) (lf 6641584557038233780252) (lf 565315) (lf 565315)) (node (lf 9076843046387410583718) (lf 3422666760) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 9445881518900173848766) (lf 882795691481792524) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 7315365933) (lf 1116987274916986924) (lf 7315365933) (lf 7315365933)) (node (lf 16040714439) (lf 9150611968144450551838) (lf 16040714439) (lf 16040714439)) (node (lf 13429788193594314408036) (lf 135802974158862) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3260685) (lf 990895278289027086) (lf 3260685) (lf 3260685)))) (node (node (node (lf 147337511141389) (lf 3162451) (lf 8781532974780047196196) (lf 147337511141389)) (node (lf 1515577) (lf 136352864755832) (lf 1515577) (lf 1515577)) (node (lf 12839366271999406669852) (lf 9150666019036560490540) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 1859795) (lf 1044956071842349148) (lf 1859795) (lf 1859795))) (node (node (lf 1810589) (lf 3408255) (lf 9445795923012080205892) (lf 1810589)) (node (lf 139100906021045) (lf 6641539518842936737816) (lf 139100906021045) (lf 139100906021045)) (node (lf 64328745951333) (lf 1117010368754810966) (lf 64328745951333) (lf 64328745951333)) (node (lf 68727732019293) (lf 891820483057057800) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 3154452519) (lf 1080971123556745246) (lf 3154452519) (lf 3154452519)) (node (lf 954873085387358340) (lf 8855220867485170778140) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 13282196226605860028456) (lf 120952453488648) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 70926889525345) (lf 891820483057057804) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 909359) (lf 1080959577409585198) (lf 909359) (lf 909359)) (node (lf 14430134419) (lf 9371729708147047514152) (lf 14430134419) (lf 14430134419)) (node (lf 1080994218402152620) (lf 130849266098190) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3391773) (lf 1062958370958917646) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1138821) (lf 3309873) (lf 8560027925209495666714) (lf 1138821)) (node (lf 7583834153) (lf 1135014320561684532) (lf 7583834153) (lf 7583834153)) (node (lf 52232641470535) (lf 9298113868637915480104) (lf 52232641470535) (lf 52232641470535)) (node (lf 140203773452463) (lf 1044933530847346724) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 954862087250788484) (lf 3539301) (lf 8117450201319434911804) (lf 954862087250788484)) (node (lf 16711622809) (lf 1080981571400237142) (lf 16711622809) (lf 16711622809)) (node (lf 105785658228184424664186958) (lf 8486511175887282241582) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 16980549845) (lf 107756703023112) (lf 16980549845) (lf 16980549845))) (node (node (lf 15100797081) (lf 954870333587488792) (lf 8781695135152958406748) (lf 15100797081)) (node (lf 4362592287) (lf 8412553050711841521688) (lf 4362592287) (lf 4362592287)) (node (lf 130307766132901) (lf 9372026969911710318676) (lf 130307766132901) (lf 130307766132901)) (node (lf 141304224653533) (lf 1071978764487606280) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 128105521160357) (lf 1008913530189774888) (lf 128105521160357) (lf 128105521160357)) (node (lf 647235) (lf 8855392004271011168284) (lf 647235) (lf 647235)) (node (lf 136904835670185) (lf 108863664209932) (lf 136904835670185) (lf 136904835670185)) (node (lf 141304224751841) (lf 1071978764487606284) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 2483101701) (lf 3440955) (lf 9445615755937240875034) (lf 2483101701)) (node (lf 11363464596172608782372) (lf 1135014320964337722) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 8120868889) (lf 9150666016837537234984) (lf 8120868889) (lf 8120868889)) (node (lf 8657969261) (lf 1071960072789655603) (lf 8657969261) (lf 8657969261))) (node (node (lf 1253527) (lf 3244399) (lf 8560289152679581302844) (lf 1253527)) (node (lf 35738222026797) (lf 1035953271707844708) (lf 35738222026797) (lf 35738222026797)) (node (lf 9371954918370892693662) (lf 8265006138411358617658) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 8658034793) (lf 129749619949576) (lf 8658034793) (lf 8658034793))) (node (node (lf 811043) (lf 878300893853155356) (lf 811043) (lf 811043)) (node (lf 17114325151) (lf 8486529178191163850776) (lf 17114325151) (lf 17114325151)) (node (lf 108203214782563847118798886) (lf 9150621013826612281444) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 115457138711704186634616894) (lf 129749619949580) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 368653) (lf 864785695783780396) (lf 368653) (lf 368653)) (node (lf 1053962173398139018) (lf 6862945487022662680606) (lf 1053962173398139018) (lf 1053962173398139018)) (node (lf 16040960235) (lf 84665818103822) (lf 16040960235) (lf 16040960235)) (node (lf 3318163) (lf 1153006175592333326) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4765048839) (lf 3162439) (lf 7231970443788607258660) (lf 4765048839)) (node (lf 1515671) (lf 1135014321366990912) (lf 1515671) (lf 1515671)) (node (lf 14967070875) (lf 9150449846254446313516) (lf 14967070875) (lf 14967070875)) (node (lf 1007715) (lf 1071964470836232243) (lf 1007715) (lf 1007715))) (node (node (lf 51131384569883) (lf 3424633) (lf 8560280149878373056580) (lf 51131384569883)) (node (lf 68723570810925) (lf 1135039060579942512) (lf 68723570810925) (lf 68723570810925)) (node (lf 2105569) (lf 9298167925027583557696) (lf 2105569) (lf 2105569)) (node (lf 17114833147) (lf 999889283538255880) (lf 17114833147) (lf 17114833147))) (node (node (lf 125905692598437) (lf 1116978478823964700) (lf 125905692598437) (lf 125905692598437)) (node (lf 1630403) (lf 7822176177757792567324) (lf 1630403) (lf 1630403)) (node (lf 62129454243941) (lf 98416625664008) (lf 62129454243941) (lf 62129454243941)) (node (lf 70927023841393) (lf 1044925280483049484) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 59927477723149) (lf 810743599766863918) (lf 59927477723149) (lf 59927477723149)) (node (lf 1843407) (lf 900814494748737576) (lf 1843407) (lf 1843407)) (node (lf 13429788193594314358828) (lf 135804450734094) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3211535) (lf 1071960072789655566) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1216014783430647814) (lf 3178845) (lf 8560181053094384680996) (lf 1216014783430647814)) (node (lf 8120639541) (lf 139651400097918) (lf 8120639541) (lf 8120639541)) (node (lf 139103322218715) (lf 9372080991117006307372) (lf 139103322218715) (lf 139103322218715)) (node (lf 2007157) (lf 1071977665580089436) (lf 2007157) (lf 2007157))) (node (node (lf 17044242358287) (lf 3277185) (lf 8707854103567829532742) (lf 17044242358287)) (node (lf 106115557138589) (lf 6346436649659320827928) (lf 106115557138589) (lf 106115557138589)) (node (lf 57731139018789) (lf 1144037464077221984) (lf 57731139018789) (lf 57731139018789)) (node (lf 68727329366109) (lf 1062957271447273480) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 15503532199) (lf 1135014319085289502) (lf 15503532199) (lf 15503532199)) (node (lf 12027736550504854511682) (lf 8264952078723155656732) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 128108608659625) (lf 127555362160648) (lf 128108608659625) (lf 128108608659625)) (node (lf 70926621089857) (lf 1062957271447273484) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 7449468943) (lf 1135002772938129454) (lf 7449468943) (lf 7449468943)) (node (lf 5704933445) (lf 7896044225443127574568) (lf 5704933445) (lf 5704933445)) (node (lf 1957999) (lf 140749501890574) (lf 1957999) (lf 1957999)) (node (lf 3440927) (lf 1044956066809085966) (lf 3440927) (lf 3440927)))))) (node (node (node (node (node (lf 155653) (lf 3309861) (lf 1062971565098647566) (lf 155653)) (node (lf 15973466287) (lf 878304193998700596) (lf 15973466287) (lf 15973466287)) (node (lf 14295916741) (lf 8265006128515753967656) (lf 14295916741) (lf 14295916741)) (node (lf 69826438291503) (lf 1071941381091909658) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10403111059) (lf 3342685) (lf 8781641061171104284708) (lf 10403111059)) (node (lf 8120639529) (lf 1026937276360065108) (lf 8120639529) (lf 8120639529)) (node (lf 139103053717661) (lf 8265006131814288850990) (lf 139103053717661) (lf 139103053717661)) (node (lf 8389566565) (lf 1062977067421630568) (lf 8389566565) (lf 8389566565))) (node (node (lf 10551960982613777367054) (lf 774702708119928856) (lf 8781650087062056714310) (lf 10551960982613777367054)) (node (lf 103915996946589) (lf 9150341748868272947224) (lf 103915996946589) (lf 103915996946589)) (node (lf 107598382910851810972958756) (lf 1135039060915486832) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 114852675792889672658288700) (lf 1044943972181000200) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 15503515783) (lf 878300894658461736) (lf 15503515783) (lf 15503515783)) (node (lf 127007083520135) (lf 9150422815860589019164) (lf 127007083520135) (lf 127007083520135)) (node (lf 136904835915945) (lf 130853897093128) (lf 136904835915945) (lf 136904835915945)) (node (lf 116061638501487749844697152) (lf 1044943972181000204) (lf 116061638501487749844697152) (lf 116061638501487749844697152)))) (node (node (node (lf 1335431) (lf 3473717) (lf 8117414153830718210074) (lf 1335431)) (node (lf 1369155863667114024) (lf 109964250529850) (lf 1369155863667114024) (lf 1369155863667114024)) (node (lf 1108003719927611542) (lf 8486511172588747358248) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 9372026984762097385646) (lf 1071946878650048548) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 5838675991) (lf 3539303) (lf 9445615774628938547260) (lf 5838675991)) (node (lf 8254873627) (lf 1026943873429831776) (lf 8254873627) (lf 8254873627)) (node (lf 140202833862871) (lf 9298194936729743179822) (lf 140202833862871) (lf 140202833862871)) (node (lf 9298276040562678857908) (lf 129749619933192) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1581213) (lf 1026927927625547800) (lf 8781695136252470034526) (lf 1581213)) (node (lf 8523341871) (lf 1008916277895102488) (lf 8523341871) (lf 8523341871)) (node (lf 134706081079461) (lf 9298167937122211463254) (lf 134706081079461) (lf 134706081079461)) (node (lf 139104664395965) (lf 1071986461069115400) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 127555698237604) (lf 1080971124227833896) (lf 127555698237604) (lf 127555698237604)) (node (lf 876635) (lf 8855446047466539712540) (lf 876635) (lf 876635)) (node (lf 9150666052578913616040) (lf 122057803939852) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 141303956119745) (lf 1071986461069115404) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 1351813) (lf 3375425) (lf 8191345245313766752282) (lf 1351813)) (node (lf 12416622757) (lf 963877535526600768) (lf 12416622757) (lf 12416622757)) (node (lf 1549304248956256280) (lf 8855220876281263800364) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 16175194349) (lf 891820490371940420) (lf 16175194349) (lf 16175194349))) (node (node (lf 10404368998033204142098) (lf 3457393) (lf 9445777904215524180028) (lf 10404368998033204142098)) (node (lf 68723570860085) (lf 1135032459752079460) (lf 68723570860085) (lf 68723570860085)) (node (lf 8657838173) (lf 8486511182484352008250) (lf 8657838173) (lf 8657838173)) (node (lf 1153058410315284712) (lf 882790193923571720) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 55528357437477) (lf 109961632899100) (lf 55528357437477) (lf 55528357437477)) (node (lf 12953575613) (lf 6641539521041959993372) (lf 12953575613) (lf 12953575613)) (node (lf 131407277777063) (lf 9372063014101892137072) (lf 131407277777063) (lf 131407277777063)) (node (lf 141304358756543) (lf 891797393312530444) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 4094009357) (lf 1008900883859898412) (lf 4094009357) (lf 4094009357)) (node (lf 7449862223) (lf 8412526032412612132894) (lf 7449862223) (lf 7449862223)) (node (lf 1941613) (lf 107756703342606) (lf 1941613) (lf 1941613)) (node (lf 3211529) (lf 999889283538255886) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1188963496369373188) (lf 3342663) (lf 8707709969688055742500) (lf 1188963496369373188)) (node (lf 1564839) (lf 123158725681248) (lf 1564839) (lf 1564839)) (node (lf 68725987057755) (lf 1008916279237279788) (lf 68725987057755) (lf 68725987057755)) (node (lf 2007251) (lf 990900781685899334) (lf 2007251) (lf 2007251))) (node (node (lf 1286299) (lf 3391869) (lf 8707863109667572662340) (lf 1286299)) (node (lf 95509714830349899919622172) (lf 1144052856904466556) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 15504023779) (lf 9372026958916594040896) (lf 15504023779) (lf 15504023779)) (node (lf 17114816731) (lf 882808885621522440) (lf 17114816731) (lf 17114816731))) (node (node (lf 6641602578041397330052) (lf 878294296917508126) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1459212463387459588) (lf 9297915703657241051164) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 66527500754985) (lf 103366105989128) (lf 66527500754985) (lf 66527500754985)) (node (lf 70927023808577) (lf 891816085010481164) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 15839232173) (lf 109962840858670) (lf 15839232173) (lf 15839232173)) (node (lf 1974497) (lf 9297933724652820332584) (lf 1974497) (lf 1974497)) (node (lf 130307900350637) (lf 127555362160654) (lf 130307900350637) (lf 130307900350637)) (node (lf 3162395) (lf 1044942872669356046) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 286727) (lf 3244331) (lf 1071984262045827086) (lf 286727)) (node (lf 7583686701) (lf 963877534721294388) (lf 7583686701) (lf 7583686701)) (node (lf 16443416773) (lf 1026930677478359080) (lf 16443416773) (lf 16443416773)) (node (lf 110621361578709332567638062) (lf 882795691481915428) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 12147957893) (lf 3342687) (lf 8781650068370359042084) (lf 12147957893)) (node (lf 12416622745) (lf 1117009268907638868) (lf 12416622745) (lf 12416622745)) (node (lf 1135028616763703452) (lf 1026930677881012270) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 7852564533) (lf 1071986465699643500) (lf 7852564533) (lf 7852564533))) (node (node (lf 14966579351) (lf 837753102903230488) (lf 8781713137456840015942) (lf 14966579351)) (node (lf 7084401006900703232156) (lf 6862972505321892069400) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 128108474425541) (lf 9150548947436481200212) (lf 128108474425541) (lf 128108474425541)) (node (lf 141304224768189) (lf 999920069864292360) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 2751766537) (lf 878307491728326696) (lf 2751766537) (lf 2751766537)) (node (lf 8486430125394151096454) (lf 7822284264148849655836) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 132506789388457) (lf 140754065293320) (lf 132506789388457) (lf 132506789388457)) (node (lf 141304359002305) (lf 999920069864292364) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 1597579) (lf 3408183) (lf 9445579727140221845530) (lf 1597579)) (node (lf 417827) (lf 1026927929907249210) (lf 417827) (lf 417827)) (node (lf 8120885333) (lf 9371954888128416448552) (lf 8120885333) (lf 8120885333)) (node (lf 70926084202605) (lf 882808893070671932) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 14429642899) (lf 3195245) (lf 8781541995173441486908) (lf 14429642899)) (node (lf 855787295844221082) (lf 1080987068958376032) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 122610245099679) (lf 900822192135553076) (lf 122610245099679) (lf 122610245099679)) (node (lf 974935) (lf 90162369511432) (lf 974935) (lf 974935))) (node (node (lf 1843353) (lf 1116999920173121560) (lf 9445804944504986124382) (lf 1843353)) (node (lf 12953575583) (lf 8265096191712208519192) (lf 12953575583) (lf 12953575583)) (node (lf 9003074085041039229092) (lf 9150621011627589025888) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 9445872513900345000124) (lf 90162369511436) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1342130966160048162) (lf 1144021519011135528) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 1925327) (lf 9150611967044938924060) (lf 1925327) (lf 1925327)) (node (lf 8255283307) (lf 129754385448972) (lf 8255283307) (lf 8255283307)) (node (lf 9482770506746634698944) (lf 882790193923571726) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 1006706695) (lf 3547567) (lf 9445723842328297963546) (lf 1006706695)) (node (lf 16443154597) (lf 1026927930309902400) (lf 16443154597) (lf 16443154597)) (node (lf 6376087579) (lf 6862999537914772619308) (lf 6376087579) (lf 6376087579)) (node (lf 141303419347177) (lf 1112511166905303108) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 8043492070650799079562) (lf 3424627) (lf 8117459212916736180292) (lf 8043492070650799079562)) (node (lf 35738221977645) (lf 1080990367493259366) (lf 35738221977645) (lf 35738221977645)) (node (lf 15101321437) (lf 954873085050912832) (lf 15101321437) (lf 15101321437)) (node (lf 1153058410315186360) (lf 1044919782924828680) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 88255274378863047984037892) (lf 963856091493089308) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 17248559289) (lf 9150296715071022415900) (lf 17248559289) (lf 17248559289)) (node (lf 131407143297191) (lf 135805658841139) (lf 131407143297191) (lf 131407143297191)) (node (lf 9445881521099734106334) (lf 1071941381091704844) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 3020201997) (lf 1035935128222482476) (lf 3020201997) (lf 3020201997)) (node (lf 1827023) (lf 9150422816960100646942) (lf 1827023) (lf 1827023)) (node (lf 62129722662957) (lf 108856349188110) (lf 62129722662957) (lf 62129722662957)) (node (lf 3178765) (lf 1153011673150554126) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1269899) (lf 3260747) (lf 8191237164420267802660) (lf 1269899)) (node (lf 2023591) (lf 126457260564582) (lf 2023591) (lf 2023591)) (node (lf 68725987057693) (lf 8855446056262632734764) (lf 68725987057693) (lf 68725987057693)) (node (lf 2056419) (lf 1071965574978715718) (lf 2056419) (lf 2056419))) (node (node (lf 14832345243) (lf 3539325) (lf 8781695121958818873412) (lf 14832345243)) (node (lf 106115557187757) (lf 8412417942723020161048) (lf 106115557187757) (lf 106115557187757)) (node (lf 1876069) (lf 1008922878186094676) (lf 1876069) (lf 1876069)) (node (lf 9372081034554964132026) (lf 1062952873400696840) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 8412526040113556504708) (lf 963877533244899358) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 117111478853765) (lf 6862972507520915324956) (lf 117111478853765) (lf 117111478853765)) (node (lf 66528037642281) (lf 135802839924744) (lf 66528037642281) (lf 66528037642281)) (node (lf 70926889590897) (lf 1062952873400696844) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 385063) (lf 1008913530592428078) (lf 385063) (lf 385063)) (node (lf 14430150867) (lf 8855220874082240544808) (lf 14430150867) (lf 14430150867)) (node (lf 139104396091565) (lf 129754385448974) (lf 139104396091565) (lf 139104396091565)) (node (lf 3293467) (lf 990900775847247886) (lf 3293467) (lf 3293467))))) (node (node (node (node (lf 548899) (lf 3211569) (lf 1153052355081388046) (lf 548899)) (node (lf 4362444841) (lf 1035935128759353396) (lf 4362444841) (lf 4362444841)) (node (lf 5839151175) (lf 8265096200508301541416) (lf 5839151175) (lf 5839151175)) (node (lf 132507192058031) (lf 990882084149420068) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 810733705035399300) (lf 3391845) (lf 8781713118765142343716) (lf 810733705035399300)) (node (lf 16711688377) (lf 1008923977362178134) (lf 16711688377) (lf 16711688377)) (node (lf 53332690001951) (lf 1144024268192858158) (lf 53332690001951) (lf 53332690001951)) (node (lf 16712114389) (lf 84664140267528) (lf 16712114389) (lf 16712114389))) (node (node (lf 12953313437) (lf 109961364463640) (lf 8781650099156684619868) (lf 12953313437)) (node (lf 9298023808193998979228) (lf 8486313005409049673752) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 125909316706469) (lf 9298167936022699835476) (lf 125909316706469) (lf 125909316706469)) (node (lf 141304224719085) (lf 1153042459476590600) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 7046897705) (lf 954870334661230632) (lf 7046897705) (lf 7046897705)) (node (lf 15638012103) (lf 9298023790048298139676) (lf 15638012103) (lf 15638012103)) (node (lf 136905372803273) (lf 135800692178956) (lf 136905372803273) (lf 136905372803273)) (node (lf 141304358904001) (lf 1153042459476590604) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 7158066364012550996100) (lf 3522871) (lf 8560172040397571784730) (lf 7158066364012550996100)) (node (lf 1466531) (lf 1116994971498381370) (lf 1466531) (lf 1466531)) (node (lf 8120885273) (lf 9298185926231953539112) (lf 8120885273) (lf 8120885273)) (node (lf 8657969263) (lf 999902479355985980) (lf 8657969263) (lf 8657969263))) (node (node (lf 1253401) (lf 3342701) (lf 8707854098070271393852) (lf 1253401)) (node (lf 1126004372998078618) (lf 1135030264486920288) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 8265145767599913156766) (lf 8855401024664405458996) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 2023639) (lf 120952453185544) (lf 2023639) (lf 2023639))) (node (node (lf 1335331) (lf 878296495806578716) (lf 1335331) (lf 1335331)) (node (lf 17114325179) (lf 8412724187497681911832) (lf 17114325179) (lf 17114325179)) (node (lf 9003074085041038983332) (lf 9298276029010826690656) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 2089087) (lf 120952453185548) (lf 2089087) (lf 2089087))) (node (node (lf 1417261) (lf 878300894926897196) (lf 1417261) (lf 1417261)) (node (lf 1925339) (lf 9298239962830412316700) (lf 1925339) (lf 1925339)) (node (lf 909419) (lf 135805658841100) (lf 909419) (lf 909419)) (node (lf 3195139) (lf 1044919782924828686) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1543626759) (lf 3260741) (lf 8781713113267584204826) (lf 1543626759)) (node (lf 1515699) (lf 1116998270033264704) (lf 1515699) (lf 1515699)) (node (lf 14832853147) (lf 8855274919476792344620) (lf 14832853147) (lf 14832853147)) (node (lf 1153054011731837160) (lf 1112516664463523908) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1286173) (lf 3252619) (lf 8781541999571487998020) (lf 1286173)) (node (lf 68723839311917) (lf 1117024658312331376) (lf 68723839311917) (lf 68723839311917)) (node (lf 17248821469) (lf 8855401031261475225664) (lf 17248821469) (lf 17248821469)) (node (lf 8523833451) (lf 882795691481792520) (lf 8523833451) (lf 8523833451))) (node (node (lf 125905692565667) (lf 1026906486276390940) (lf 125905692565667) (lf 125905692565667)) (node (lf 581699) (lf 6862945485923151052828) (lf 581699) (lf 581699)) (node (lf 9076870068535266164902) (lf 12012601352) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 9408965512754617893054) (lf 891802890870751244) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 7315234829) (lf 1116999921515298860) (lf 7315234829) (lf 7315234829)) (node (lf 16040845519) (lf 9150620975343705309214) (lf 16040845519) (lf 16040845519)) (node (lf 13429734148749317144620) (lf 120952453488654) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3293453) (lf 999902477677985806) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1206988891270258692) (lf 3195219) (lf 9445615761434799013924) (lf 1206988891270258692)) (node (lf 4362543157) (lf 136352865214584) (lf 4362543157) (lf 4362543157)) (node (lf 12839492374438441861148) (lf 9372026947921477763116) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 1859763) (lf 1062970470351863900) (lf 1859763) (lf 1859763))) (node (node (lf 14832607389) (lf 3473791) (lf 9445804930211334963268) (lf 14832607389)) (node (lf 139100906021037) (lf 8412426949922274918424) (lf 139100906021037) (lf 139100906021037)) (node (lf 59930430971973) (lf 1080987069293920352) (lf 59930430971973) (lf 59930430971973)) (node (lf 70926889492573) (lf 990899676335603720) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 6912548903) (lf 1116979578335592478) (lf 6912548903) (lf 6912548903)) (node (lf 1026930679425286276) (lf 6862999529118679597084) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 132506789404901) (lf 120958292295688) (lf 132506789404901) (lf 132506789404901)) (node (lf 70926889525313) (lf 990899676335603724) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 3154436111) (lf 1080971124630487086) (lf 3154436111) (lf 3154436111)) (node (lf 14698569875) (lf 8486313014205142695976) (lf 14698569875) (lf 14698569875)) (node (lf 1135039063399415980) (lf 130853897093134) (lf 1135039063399415980) (lf 1135039063399415980)) (node (lf 3440925) (lf 1071965570347876366) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1204357) (lf 3326257) (lf 8707601877799440515098) (lf 1204357)) (node (lf 11216124835161132335144) (lf 1144021519816441908) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 47834326425623) (lf 8265105207707556298792) (lf 47834326425623) (lf 47834326425623)) (node (lf 9372026984762366017742) (lf 1044925281490239524) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 954862087519223940) (lf 3359079) (lf 8191237177614407335996) (lf 954862087519223940)) (node (lf 9150449853405299277976) (lf 1117010368419266646) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 105784551419033653416149022) (lf 8855446057362144362542) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 16980549813) (lf 108856348868616) (lf 16980549813) (lf 16980549813))) (node (node (lf 1581215) (lf 963877532842246168) (lf 8781713149551467921500) (lf 1581215)) (node (lf 8523358271) (lf 8486340027006813945880) (lf 8523358271) (lf 8523358271)) (node (lf 134705812644037) (lf 9372081013107238862932) (lf 134705812644037) (lf 134705812644037)) (node (lf 141304224653501) (lf 1153043558988234760) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 101166412513444) (lf 1026913083346157608) (lf 101166412513444) (lf 101166412513444)) (node (lf 745551) (lf 8265105201110486532124) (lf 745551) (lf 745551)) (node (lf 9150666052579048063176) (lf 135802974158860) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 141304224751809) (lf 1153043558988234764) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 4630585349) (lf 3506491) (lf 8117459189826991996954) (lf 4630585349)) (node (lf 93091568025198314593337380) (lf 1144021520219095098) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8120967193) (lf 9372062974519473537064) (lf 8120967193) (lf 8120967193)) (node (lf 8657969257) (lf 1153024867290284083) (lf 8657969257) (lf 8657969257))) (node (node (lf 1515673) (lf 3260783) (lf 8707863105269526151228) (lf 1515673)) (node (lf 35738222026781) (lf 1080989264223535204) (lf 35738222026781) (lf 35738222026781)) (node (lf 1843297) (lf 1008916280176803898) (lf 1843297) (lf 1843297)) (node (lf 8121032761) (lf 130849265795080) (lf 8121032761) (lf 8121032761))) (node (node (lf 11208532131) (lf 837755301926486044) (lf 11208532131) (lf 11208532131)) (node (lf 1581121) (lf 9150611964845915668504) (lf 1581121) (lf 1581121)) (node (lf 108203214755541699262988326) (lf 9150666049822886068324) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 141304358985967) (lf 130849265795084) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 892973) (lf 878307491996762156) (lf 892973) (lf 892973)) (node (lf 1695823) (lf 8264898036627138740254) (lf 1695823) (lf 1695823)) (node (lf 15906726115) (lf 90163376324622) (lf 15906726115) (lf 15906726115)) (node (lf 3326211) (lf 846766893925957646) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13355901063) (lf 3211591) (lf 7305757420083579682852) (lf 13355901063)) (node (lf 2023609) (lf 1144021520621748288) (lf 2023609) (lf 2023609)) (node (lf 14698569883) (lf 9298023798844391161900) (lf 14698569883) (lf 14698569883)) (node (lf 111830139851395718072385586) (lf 1071964475467087940) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 51131384569869) (lf 3449251) (lf 8707854102468317904964) (lf 51131384569869)) (node (lf 68723570810909) (lf 1144046259834699888) (lf 68723570810909) (lf 68723570810909)) (node (lf 6913040483) (lf 9371954901322555981888) (lf 6913040483) (lf 6913040483)) (node (lf 16980599019) (lf 1044925280483049480) (lf 16980599019) (lf 16980599019))) (node (node (lf 125906229469349) (lf 1116999920441557020) (lf 125906229469349) (lf 125906229469349)) (node (lf 1728707) (lf 8264898035527627112476) (lf 1728707) (lf 1728707)) (node (lf 66527500755045) (lf 135800021008392) (lf 66527500755045) (lf 66527500755045)) (node (lf 70927023841377) (lf 1062939679260966924) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 130304812884133) (lf 837765197531136046) (lf 130304812884133) (lf 130304812884133)) (node (lf 1974479) (lf 8264916056523206393896) (lf 1974479) (lf 1974479)) (node (lf 132507057873125) (lf 122057803939854) (lf 132507057873125) (lf 132507057873125)) (node (lf 3244303) (lf 1153024867290284046) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1216014783430770703) (lf 3195229) (lf 8707755005684329529380) (lf 1216014783430770703)) (node (lf 4362543145) (lf 963886881576763476) (lf 4362543145) (lf 4362543145)) (node (lf 139103053766869) (lf 8486313017503677579310) (lf 139103053766869) (lf 139103053766869)) (node (lf 8389599349) (lf 1044957171353976926) (lf 8389599349) (lf 8389599349))) (node (node (lf 34636696870927) (lf 3309953) (lf 8781641079862801956934) (lf 34636696870927)) (node (lf 139101174472885) (lf 6641584554839210524696) (lf 139101174472885) (lf 139101174472885)) (node (lf 64328745918533) (lf 1080989268317175908) (lf 64328745918533) (lf 64328745918533)) (node (lf 68727329366077) (lf 1071964470836232200) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 11745419427) (lf 1144021518340046878) (lf 11745419427) (lf 11745419427)) (node (lf 12027664488512300269574) (lf 8486313007608072929308) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 136905372803303) (lf 135805256138760) (lf 136905372803303) (lf 136905372803303)) (node (lf 70926620958785) (lf 1071964470836232204) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 7449468943) (lf 1135014320159031342) (lf 7449468943) (lf 7449468943)) (node (lf 6241820741) (lf 8264979106917989695528) (lf 6241820741) (lf 6241820741)) (node (lf 69826572574823) (lf 140746079264782) (lf 69826572574823) (lf 69826572574823)) (node (lf 3490079) (lf 1062970465587003406) (lf 3490079) (lf 3490079)))))) (node (node (node (node (node (lf 286725) (lf 3326245) (lf 1071978764487606286) (lf 286725)) (node (lf 130854635823270) (lf 878307492533633076) (lf 130854635823270) (lf 130854635823270)) (node (lf 134705007206597) (lf 8855301938875533361192) (lf 134705007206597) (lf 134705007206597)) (node (lf 110621361578709332567834702) (lf 1153019921233346586) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 14295441555) (lf 3162463) (lf 9445723847825856102436) (lf 14295441555)) (node (lf 8120639513) (lf 1035944475614822484) (lf 8120639513) (lf 8120639513)) (node (lf 1135030266232520916) (lf 8855301942174068244526) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 8389566549) (lf 1071984262045827123) (lf 8389566549) (lf 8389566549))) (node (node (lf 10671579287) (lf 878296495538143256) (lf 8707908146763358076998) (lf 10671579287)) (node (lf 139100905971885) (lf 7822194189957278826520) (lf 139100905971885) (lf 139100905971885)) (node (lf 107598678058756990325784612) (lf 1144046260170244208) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 114852565098911132447113276) (lf 1062958370958917640) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 8486285992611741450374) (lf 837761898996252712) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 127008023044231) (lf 9297996768450533867548) (lf 127008023044231) (lf 127008023044231)) (node (lf 128108608430249) (lf 130849870561288) (lf 128108608430249) (lf 128108608430249)) (node (lf 141304359002361) (lf 1062958370958917644) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 1597575) (lf 3506485) (lf 8560136011600552755226) (lf 1597575)) (node (lf 1466419) (lf 1008908580441292858) (lf 1466419) (lf 1466419)) (node (lf 1108007568553853078) (lf 8855446054063609479208) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 9372022478413690945710) (lf 1071955128611618852) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 5838725143) (lf 3228009) (lf 8191246184813662093372) (lf 5838725143)) (node (lf 94905178124558541550665754) (lf 1035951072684589152) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123710025162911) (lf 9150666020136072118318) (lf 123710025162911) (lf 123710025162911)) (node (lf 991351) (lf 130849265778696) (lf 991351) (lf 991351))) (node (node (lf 1843357) (lf 1035935126880305176) (lf 9445777922907221852254) (lf 1843357)) (node (lf 8523341855) (lf 1080973871933161496) (lf 8523341855) (lf 8523341855)) (node (lf 130307497435301) (lf 9371954913417183887446) (lf 130307497435301) (lf 130307497435301)) (node (lf 139104127525053) (lf 1153051255569743880) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 3959808045) (lf 1116985075893731368) (lf 3959808045) (lf 3959808045)) (node (lf 1486246157188972610) (lf 9150593952646429409308) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 1925227) (lf 135804584968204) (lf 1925227) (lf 1925227)) (node (lf 9482770506747171700960) (lf 1153051255569743884) (lf 9482770506747171700960) (lf 9482770506747171700960)))) (node (node (node (lf 1613957) (lf 3408193) (lf 8560280126788628873242) (lf 1613957)) (node (lf 12685058213) (lf 1008911878976176192) (lf 12685058213) (lf 12685058213)) (node (lf 1794139) (lf 9150368781461153497132) (lf 1794139) (lf 1794139)) (node (lf 141303419363561) (lf 1112497972765573188) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10404369013426366930962) (lf 3482023) (lf 8781713131959281877052) (lf 10404369013426366930962)) (node (lf 33539064438813) (lf 1135032463510175844) (lf 33539064438813) (lf 33539064438813)) (node (lf 1585337444088922204) (lf 9298167921729048674362) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 9445854497302812360888) (lf 891797393312530440) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 55528894308389) (lf 109964250284060) (lf 55528894308389) (lf 55528894308389)) (node (lf 17248559295) (lf 6862900449926877265948) (lf 17248559295) (lf 17248559295)) (node (lf 128108608413863) (lf 9372081028500401651824) (lf 128108608413863) (lf 128108608413863)) (node (lf 140204578824415) (lf 990876586591076364) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 7315365933) (lf 1008913530458210348) (lf 7315365933) (lf 7315365933)) (node (lf 6375989263) (lf 9150395795362336374814) (lf 6375989263) (lf 6375989263)) (node (lf 68727060930667) (lf 107764152565774) (lf 68727060930667) (lf 68727060930667)) (node (lf 3227913) (lf 1044925280483049486) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1188972292462395396) (lf 3162443) (lf 9445579732637779984420) (lf 1188972292462395396)) (node (lf 1564823) (lf 125357748478052) (lf 1564823) (lf 1564823)) (node (lf 53332555816989) (lf 1117002670294368300) (lf 53332555816989) (lf 53332555816989)) (node (lf 2007219) (lf 990900777659367494) (lf 2007219) (lf 2007219))) (node (node (lf 12684861595) (lf 3416479) (lf 8781650085962545086532) (lf 12684861595)) (node (lf 95509714816837451367415836) (lf 5829873772398985314328) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 15772475619) (lf 9298276011418640646208) (lf 15772475619) (lf 15772475619)) (node (lf 17114816699) (lf 990895278289027080) (lf 17114816699) (lf 17114816699))) (node (node (lf 8412526040113757855906) (lf 864777999202385950) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1459221259480481796) (lf 6641602571436743295004) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 66528037642341) (lf 107756703342600) (lf 66528037642341) (lf 66528037642341)) (node (lf 70927023743073) (lf 990895278289027084) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 129754989961380) (lf 109964250431534) (lf 129754989961380) (lf 129754989961380)) (node (lf 131956429406408) (lf 6641611585233067819048) (lf 131956429406408) (lf 131956429406408)) (node (lf 139104127639725) (lf 127551335628814) (lf 139104127639725) (lf 139104127639725)) (node (lf 3195163) (lf 1062957271447273486) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 548871) (lf 3309867) (lf 1153049056546455566) (lf 548871)) (node (lf 4362461225) (lf 1008913530995081268) (lf 4362461225) (lf 4362461225)) (node (lf 1098999269653364932) (lf 1080973873006903336) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 110621361578709332299202606) (lf 882803944261713956) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 14295670937) (lf 3408225) (lf 8707908128071660404772) (lf 14295670937)) (node (lf 16711622837) (lf 1135023663659057236) (lf 16711622837) (lf 16711622837)) (node (lf 1135030266232471708) (lf 1035937877135769646) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 7852433461) (lf 1112519965682810988) (lf 7852433461) (lf 7852433461))) (node (node (lf 14966841503) (lf 878304192119652376) (lf 9445795924111591833670) (lf 14966841503)) (node (lf 9298023808194401697964) (lf 6862999526919656341528) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 128108474425509) (lf 8486511196778003169364) (lf 128108474425509) (lf 128108474425509)) (node (lf 139105067180253) (lf 1044956066809085960) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 7046766629) (lf 109962438205480) (lf 7046766629) (lf 7046766629)) (node (lf 8486466157489704943750) (lf 8265006121918684200988) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136904835899593) (lf 12012601356) (lf 136904835899593) (lf 136904835899593)) (node (lf 141304358969585) (lf 1044956066809085964) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 1335443) (lf 3424567) (lf 7305793443383040573466) (lf 1335443)) (node (lf 417811) (lf 1035935129162006586) (lf 417811) (lf 417811)) (node (lf 5839167513) (lf 8486529186987256873000) (lf 5839167513) (lf 5839167513)) (node (lf 7584211053) (lf 1112496872717058108) (lf 7584211053) (lf 7584211053))) (node (node (lf 14429708439) (lf 3244397) (lf 9445624781828193304636) (lf 14429708439)) (node (lf 1126004373065261234) (lf 1117015862219309152) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 140202699612319) (lf 8264979113515059462196) (lf 140202699612319) (lf 140202699612319)) (node (lf 2040055) (lf 103358119657480) (lf 2040055) (lf 2040055))) (node (node (lf 15101075609) (lf 1134990678310223896) (lf 8781713156148537688168) (lf 15101075609)) (node (lf 17114341567) (lf 9150539907251877609496) (lf 17114341567) (lf 17114341567)) (node (lf 8707908163813707907236) (lf 9150666047623862812768) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 9445872513899808129212) (lf 103358119657484) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1342130966965370924) (lf 783720902490964012) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 1695883) (lf 9150620974244193681436) (lf 1695883) (lf 1695883)) (node (lf 893035) (lf 130849266098188) (lf 893035) (lf 893035)) (node (lf 9482770504547611443392) (lf 891797393312530446) (lf 9482770504547611443392) (lf 9482770504547611443392)))) (node (node (node (lf 1543577607) (lf 3178821) (lf 8560289133987883630618) (lf 1543577607)) (node (lf 9002857885867424759972) (lf 1035935129564659776) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14967087323) (lf 7084360466799689891884) (lf 14967087323) (lf 14967087323)) (node (lf 16175177961) (lf 1044942872669356083) (lf 16175177961) (lf 16175177961))) (node (node (lf 8043618172539944263818) (lf 3473779) (lf 8191246189211708604484) (lf 8043618172539944263818)) (node (lf 35738221977629) (lf 1117019164512288870) (lf 35738221977629) (lf 35738221977629)) (node (lf 17248821471) (lf 8855392024062220468288) (lf 17248821471) (lf 17248821471)) (node (lf 2056315) (lf 1062934181702746120) (lf 2056315) (lf 2056315))) (node (node (lf 88255274414891845003001860) (lf 963877533110681628) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1153027620231151800) (lf 9297870667660967264284) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 9076870068535266394310) (lf 12012584968) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 9445881521099734106302) (lf 1153006175592333324) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 7315234853) (lf 1080958477897957420) (lf 7315234853) (lf 7315234853)) (node (lf 1958095) (lf 8412724190796216795166) (lf 1958095) (lf 1958095)) (node (lf 68727060930605) (lf 108863664209934) (lf 68727060930605) (lf 68727060930605)) (node (lf 3195149) (lf 882808885621522446) (lf 3195149) (lf 3195149)))) (node (node (node (lf 147336437276676) (lf 3293515) (lf 8560172045895129923620) (lf 147336437276676)) (node (lf 2023575) (lf 131954818244720) (lf 2023575) (lf 2023575)) (node (lf 68725718556701) (lf 9150593961442522431532) (lf 68725718556701) (lf 68725718556701)) (node (lf 2056403) (lf 1112519963132674118) (lf 2056403) (lf 2056403))) (node (node (lf 121508719730843) (lf 3359103) (lf 9445777908613570691140) (lf 121508719730843)) (node (lf 106115557187741) (lf 8486204919017992585240) (lf 106115557187741) (lf 106115557187741)) (node (lf 59930430972003) (lf 1080980472224153684) (lf 59930430972003) (lf 59930430972003)) (node (lf 2072701) (lf 1071960072789655560) (lf 2072701) (lf 2072701))) (node (node (lf 8412526040113757855876) (lf 1008913529518686238) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 125907571875973) (lf 7084333436405832597532) (lf 125907571875973) (lf 125907571875973)) (node (lf 13282160193960349040680) (lf 108856349188104) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 70926889590881) (lf 1071960072789655564) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 516143) (lf 1026916381881040942) (lf 516143) (lf 516143)) (node (lf 14698586323) (lf 9150368779262130241576) (lf 14698586323) (lf 14698586323)) (node (lf 139104127590573) (lf 129750358917134) (lf 139104127590573) (lf 139104127590573)) (node (lf 3326235) (lf 999907975236206606) (lf 3326235) (lf 3326235))))) (node (node (node (node (lf 9518817198302440767492) (lf 3244337) (lf 7231862351899992031258) (lf 9518817198302440767492)) (node (lf 7583670313) (lf 1080971125033140276) (lf 7583670313) (lf 7583670313)) (node (lf 6376054855) (lf 8855392010868080934952) (lf 6376054855) (lf 6376054855)) (node (lf 140203907735759) (lf 990882085961695268) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 954848893111255172) (lf 3424613) (lf 9445795905419894161444) (lf 954848893111255172)) (node (lf 12416524441) (lf 1026938375871692886) (lf 12416524441) (lf 12416524441)) (node (lf 69825498701855) (lf 8265096203806836424750) (lf 69825498701855) (lf 69825498701855)) (node (lf 16712114357) (lf 90162369495048) (lf 16712114357) (lf 16712114357))) (node (node (lf 1302681) (lf 109964250251288) (lf 9445732885811436437596) (lf 1302681)) (node (lf 4362592315) (lf 7896044216647034552344) (lf 4362592315) (lf 4362592315)) (node (lf 134706081112293) (lf 9150666041026793046100) (lf 134706081112293) (lf 134706081112293)) (node (lf 141304224719069) (lf 1044957166320730120) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 7046766601) (lf 963877533915988008) (lf 7046766601) (lf 7046766601)) (node (lf 15638012101) (lf 1080973872201596956) (lf 15638012101) (lf 15638012101)) (node (lf 136905372803241) (lf 107764152565772) (lf 136905372803241) (lf 136905372803241)) (node (lf 141304358772929) (lf 1044957166320730124) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 1089541) (lf 3359035) (lf 8707745992987516633114) (lf 1089541)) (node (lf 1466515) (lf 1116999922454822970) (lf 1466515) (lf 1466515)) (node (lf 8120967253) (lf 8855473075661373751336) (lf 8120967253) (lf 8120967253)) (node (lf 70926084186217) (lf 1112511166368432188) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1677910025) (lf 3162479) (lf 8781641074365243818044) (lf 1677910025)) (node (lf 1548349) (lf 1144037463741677664) (lf 1548349) (lf 1548349)) (node (lf 9371954918371161194654) (lf 9298167918430513791028) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 2039929) (lf 122052099031048) (lf 2039929) (lf 2039929))) (node (node (lf 303139) (lf 783712106397941788) (lf 303139) (lf 303139)) (node (lf 12819226783) (lf 8855446045267516456984) (lf 12819226783) (lf 12819226783)) (node (lf 1892455) (lf 9372063005305799114848) (lf 1892455) (lf 1892455)) (node (lf 70927023726687) (lf 122052099031052) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 368677) (lf 837764098019508268) (lf 368677) (lf 368677)) (node (lf 1794187) (lf 9372026939125384740892) (lf 1794187) (lf 1794187)) (node (lf 876643) (lf 140749501890572) (lf 876643) (lf 876643)) (node (lf 3227907) (lf 1062934181702746126) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4764852231) (lf 3293509) (lf 9445795899922336022554) (lf 4764852231)) (node (lf 1564857) (lf 1116999922857476160) (lf 1564857) (lf 1564857)) (node (lf 14967070931) (lf 9297996777246626889772) (lf 14967070931) (lf 14967070931)) (node (lf 1007733) (lf 1062957276212330564) (lf 1007733) (lf 1007733))) (node (node (lf 33537051025421) (lf 3375481) (lf 9445624786226239815748) (lf 33537051025421)) (node (lf 68723839311901) (lf 1117024657037197379) (lf 68723839311901) (lf 68723839311901)) (node (lf 1843421) (lf 8855446067257749012544) (lf 1843421) (lf 1843421)) (node (lf 8523833435) (lf 891802890870751240) (lf 8523833435) (lf 8523833435))) (node (node (lf 99517413531813) (lf 1026927927893983260) (lf 99517413531813) (lf 99517413531813)) (node (lf 680003) (lf 7084306414808068325404) (lf 680003) (lf 680003)) (node (lf 9076870067985174806694) (lf 7986069512) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 2105473) (lf 990882084149297164) (lf 2105473) (lf 2105473))) (node (node (lf 33538124849165) (lf 1135014320024813612) (lf 33538124849165) (lf 33538124849165)) (node (lf 16174932169) (lf 9298194927933650157598) (lf 16174932169) (lf 16174932169)) (node (lf 13429788193594314407980) (lf 120958292295694) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3326221) (lf 1044938474622779406) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1215997190170861574) (lf 3227993) (lf 8117459195324550135844) (lf 1215997190170861574)) (node (lf 3825639465) (lf 138551888011388) (lf 3825639465) (lf 3825639465)) (node (lf 12839492372788973043740) (lf 9298276000423524368428) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 1728691) (lf 1071977664975962163) (lf 1728691) (lf 1728691))) (node (node (lf 14832607389) (lf 3539327) (lf 8191345269503022563398) (lf 14832607389)) (node (lf 139100906021021) (lf 8486213926217247342616) (lf 139100906021021) (lf 139100906021021)) (node (lf 59930430971941) (lf 1117015866312949856) (lf 59930430971941) (lf 59930430971941)) (node (lf 70926889492541) (lf 999906875724562440) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 6912598055) (lf 1116999920575774750) (lf 6912598055) (lf 6912598055)) (node (lf 1026937276495052932) (lf 7084360458003596869660) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 136904835916005) (lf 120954265763848) (lf 136904835916005) (lf 136904835916005)) (node (lf 70926889394241) (lf 999906875724562444) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 7449468967) (lf 1116988374428614702) (lf 7449468967) (lf 7449468967)) (node (lf 8043744303020015894674) (lf 8855247895680004816936) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1135037413930598572) (lf 135805658841102) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3490077) (lf 1153030364848504846) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1335429) (lf 3375413) (lf 8781388854094412939290) (lf 1335429)) (node (lf 1369155862459154472) (lf 864793392365174842) (lf 1369155862459154472) (lf 1369155862459154472)) (node (lf 122609976631495) (lf 8855401018067335692328) (lf 122609976631495) (lf 122609976631495)) (node (lf 9372026984762366017710) (lf 1112516662316040228) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 954862087519273092) (lf 3408231) (lf 8560172059089269456956) (lf 954862087519273092)) (node (lf 1531963) (lf 1135024766928781398) (lf 1531963) (lf 1531963)) (node (lf 105785658228184424664121374) (lf 9150593962542034059310) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 16443547861) (lf 120952453169160) (lf 16443547861) (lf 16443547861))) (node (node (lf 1843359) (lf 1008889888743620632) (lf 9445795936206219739228) (lf 1843359)) (node (lf 4228341791) (lf 9150422813661565763608) (lf 4228341791) (lf 4228341791)) (node (lf 134705812644005) (lf 8412724221582542372950) (lf 134705812644005) (lf 134705812644005)) (node (lf 141304224522429) (lf 1062977062656868360) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1044936279962468516) (lf 1026927928699289640) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 876623) (lf 8412679153700431380508) (lf 876623) (lf 876623)) (node (lf 9150666052579048063144) (lf 120952453488652) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 141304224686273) (lf 1062977062656868364) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 2483134469) (lf 3309885) (lf 8560181047596826542106) (lf 2483134469)) (node (lf 11363716799950966136882) (lf 109964048818240) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1549304248956272724) (lf 7084333445201925619756) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 13577380161132323242088) (lf 1153024870713393212) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 32437673631771) (lf 3285391) (lf 8781650081564498575420) (lf 32437673631771)) (node (lf 68723839311931) (lf 1080989267981631588) (lf 68723839311931) (lf 68723839311931)) (node (lf 6510338141) (lf 1117002671233892410) (lf 6510338141) (lf 6510338141)) (node (lf 113643749955258445950943288) (lf 140746078404616) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 15235063971) (lf 878304192388087836) (lf 15235063971) (lf 15235063971)) (node (lf 8657575999) (lf 9298185917435860516888) (lf 8657575999) (lf 8657575999)) (node (lf 131407277777123) (lf 9150666050922397696102) (lf 131407277777123) (lf 131407277777123)) (node (lf 141304358985951) (lf 140746078404620) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 4094009381) (lf 109962706640940) (lf 4094009381) (lf 4094009381)) (node (lf 6375989319) (lf 9150341752166807830558) (lf 6375989319) (lf 6375989319)) (node (lf 16846266603) (lf 98417296834574) (lf 16846266603) (lf 16846266603)) (node (lf 3547567) (lf 882795691481792526) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13356032135) (lf 3227975) (lf 8117414159328276348964) (lf 13356032135)) (node (lf 1564851) (lf 116561655914580) (lf 1564851) (lf 1564851)) (node (lf 16846119067) (lf 9371810775139363586092) (lf 16846119067) (lf 16846119067)) (node (lf 2023669) (lf 1112519962998456388) (lf 2023669) (lf 2023669))) (node (node (lf 1279055281468424204) (lf 3473785) (lf 8781641078763290329156) (lf 1279055281468424204)) (node (lf 68723570745373) (lf 1135043454868357240) (lf 68723570745373) (lf 68723570745373)) (node (lf 7181475939) (lf 8855464081656258527296) (lf 7181475939) (lf 7181475939)) (node (lf 16980599003) (lf 1062939679260966920) (lf 16980599003) (lf 16980599003))) (node (node (lf 99517413499013) (lf 1134992877333479452) (lf 99517413499013) (lf 99517413499013)) (node (lf 1859779) (lf 8412471988117571960860) (lf 1859779) (lf 1859779)) (node (lf 57731273498665) (lf 90163376324616) (lf 57731273498665) (lf 57731273498665)) (node (lf 70927023841345) (lf 1071946878649925644) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 12617883812) (lf 878304193596047406) (lf 12617883812) (lf 12617883812)) (node (lf 16175079625) (lf 8412490009113151242280) (lf 16175079625) (lf 16175079625)) (node (lf 139104396091627) (lf 122053777408014) (lf 139104396091627) (lf 139104396091627)) (node (lf 3260687) (lf 891820483057057806) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1237139) (lf 3244381) (lf 8781541981979301953572) (lf 1237139)) (node (lf 4362543129) (lf 1008922874092453972) (lf 4362543129) (lf 4362543129)) (node (lf 139103322218709) (lf 8264979110216524578862) (lf 139103322218709) (lf 139103322218709)) (node (lf 8121131109) (lf 1062971569863491678) (lf 8121131109) (lf 8121131109))) (node (node (lf 52228882915343) (lf 702645114081869848) (lf 9445723866517553774662) (lf 52228882915343)) (node (lf 106115557073053) (lf 6862945483724127797272) (lf 106115557073053) (lf 106115557073053)) (node (lf 59930162274341) (lf 1117018065336205412) (lf 59930162274341) (lf 59930162274341)) (node (lf 68726792364093) (lf 1153029265336860680) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 15503515811) (lf 774711504212951080) (lf 15503515811) (lf 15503515811)) (node (lf 12027736546106338197510) (lf 9297969746852769595420) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 132506789404873) (lf 129754385448968) (lf 132506789404873) (lf 132506789404873)) (node (lf 70926084087873) (lf 1153029265336860684) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 12752117926) (lf 1144009972192886830) (lf 12752117926) (lf 12752117926)) (node (lf 7852433477) (lf 8855274917277769089064) (lf 7852433477) (lf 7852433477)) (node (lf 62129856897071) (lf 140754065293326) (lf 62129856897071) (lf 62129856897071)) (node (lf 3178789) (lf 1071977664975962126) (lf 3178789) (lf 3178789)))))) (node (node (node (node (node (lf 548869) (lf 3162411) (lf 1153043558988234766) (lf 548869)) (node (lf 3154485289) (lf 109964250480692) (lf 3154485289) (lf 3154485289)) (node (lf 14832804037) (lf 963880282695057448) (lf 14832804037) (lf 14832804037)) (node (lf 110621361578709332567834670) (lf 1153057304628690970) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 12147990681) (lf 3277151) (lf 8560289139485441769508) (lf 12147990681)) (node (lf 12953526453) (lf 1080980471888609364) (lf 12953526453) (lf 12953526453)) (node (lf 1008927827197329564) (lf 9150449847353957941294) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 8389566517) (lf 1071984266676387944) (lf 8389566517) (lf 8389566517))) (node (node (lf 12819095707) (lf 783709907374686232) (lf 8781695123058330501190) (lf 12819095707)) (node (lf 139100905971869) (lf 8264916047727113371672) (lf 139100905971869) (lf 139100905971869)) (node (lf 107598678076773038304034852) (lf 1135043458961997944) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 141304224768237) (lf 1071965570347876360) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 1384489) (lf 878304193193394216) (lf 1384489) (lf 1384489)) (node (lf 8486466157489772093634) (lf 9371783744745506291740) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 136905372803301) (lf 135805658841096) (lf 136905372803301) (lf 136905372803301)) (node (lf 141304359002353) (lf 1071965570347876364) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 1204363) (lf 3522869) (lf 8707709964190497603610) (lf 1204363)) (node (lf 434227) (lf 1008913531397734458) (lf 434227) (lf 434227)) (node (lf 9076798001593970114710) (lf 9150593959243499175976) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1974385) (lf 1112519960850972708) (lf 1974385) (lf 1974385))) (node (node (lf 10268893319) (lf 3309929) (lf 8560181066288524214332) (lf 10268893319)) (node (lf 105016045559963) (lf 1080987065200279648) (lf 105016045559963) (lf 105016045559963)) (node (lf 140202833862815) (lf 9298239972726016966702) (lf 140202833862815) (lf 140202833862815)) (node (lf 1040503) (lf 140746078388232) (lf 1040503) (lf 1040503))) (node (node (lf 15101075613) (lf 1080971123154092056) (lf 8781713150650979549278) (lf 15101075613)) (node (lf 12953575611) (lf 1117002668952191000) (lf 12953575611) (lf 12953575611)) (node (lf 134705543946405) (lf 8855473100950141190230) (lf 134705543946405) (lf 134705543946405)) (node (lf 9445872513900345131228) (lf 1153052355081388040) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 7181033517) (lf 1116999921246863400) (lf 7181033517) (lf 7181033517)) (node (lf 1695939) (lf 8486529180390187106332) (lf 1695939) (lf 1695939)) (node (lf 7449976939) (lf 127555362160652) (lf 7449976939) (lf 7449976939)) (node (lf 9482770506747171700928) (lf 1153052355081388044) (lf 9482770506747171700928) (lf 9482770506747171700928)))) (node (node (node (lf 13221798021) (lf 3440961) (lf 8707854079378573721626) (lf 13221798021)) (node (lf 134702859460773) (lf 1008913531800387648) (lf 134702859460773) (lf 134702859460773)) (node (lf 6376104027) (lf 9297942734051098345516) (lf 6376104027) (lf 6376104027)) (node (lf 16175194345) (lf 990899682174271556) (lf 16175194345) (lf 16175194345))) (node (node (lf 10404369013426501148690) (lf 3359091) (lf 9445795918614033694780) (lf 10404369013426501148690)) (node (lf 68723570860077) (lf 1144039659006836836) (lf 68723570860077) (lf 68723570860077)) (node (lf 15101321437) (lf 9150611983537613340730) (lf 15101321437) (lf 15101321437)) (node (lf 1153058410315284664) (lf 990876586591076360) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 55528894341157) (lf 954848892238331932) (lf 55528894341157) (lf 55528894341157)) (node (lf 12953559225) (lf 8264852999531353325596) (lf 12953559225) (lf 12953559225)) (node (lf 131407143526599) (lf 9372081032898448162936) (lf 131407143526599) (lf 131407143526599)) (node (lf 140204578824383) (lf 999883785980035084) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 7315234829) (lf 1026915282369413164) (lf 7315234829) (lf 7315234829)) (node (lf 7449731087) (lf 9297969747952281223198) (lf 7449731087) (lf 7449731087)) (node (lf 68726792478821) (lf 107760126033934) (lf 68726792478821) (lf 68726792478821)) (node (lf 3293449) (lf 1062939679260966926) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1188972293469052934) (lf 3195211) (lf 7305793448880598712356) (lf 1188972293469052934)) (node (lf 2023615) (lf 125357748936804) (lf 2023615) (lf 2023615)) (node (lf 68725987057749) (lf 8265096202707324796972) (lf 68725987057749) (lf 68725987057749)) (node (lf 2056439) (lf 1062958375723958342) (lf 2056439) (lf 2056439))) (node (node (lf 14832345243) (lf 3441021) (lf 9445732872617296904260) (lf 14832345243)) (node (lf 95509714830349899516968988) (lf 6198808653873847435288) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 15504007331) (lf 9372062987713613070400) (lf 15504007331) (lf 15504007331)) (node (lf 16846250171) (lf 999902477677985800) (lf 16846250171) (lf 16846250171))) (node (node (lf 8412490009117514285188) (lf 878307491057238046) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 11953940565910645915652) (lf 6862963500321660567580) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 62129454227497) (lf 107764152565768) (lf 62129454227497) (lf 62129454227497)) (node (lf 70927023743041) (lf 999902477677985804) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 129754989961380) (lf 963865987097739310) (lf 129754989961380) (lf 129754989961380)) (node (lf 5839167571) (lf 900815594260381736) (lf 5839167571) (lf 5839167571)) (node (lf 139104396091621) (lf 135805256138766) (lf 139104396091621) (lf 139104396091621)) (node (lf 3244315) (lf 1071964470836232206) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 286739) (lf 3326251) (lf 1071986461069115406) (lf 286739)) (node (lf 7583686697) (lf 1026919680415924276) (lf 7583686697) (lf 7583686697)) (node (lf 1761367) (lf 1117002670025932840) (lf 1761367) (lf 1761367)) (node (lf 140203907735787) (lf 882795694904606756) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 14295670941) (lf 3514795) (lf 8781695104366632828964) (lf 14295670941)) (node (lf 12953526441) (lf 1135023667417153620) (lf 12953526441) (lf 12953526441)) (node (lf 1826911) (lf 1080973873409556526) (lf 1826911) (lf 1826911)) (node (lf 16980582645) (lf 1153052358504087662) (lf 16980582645) (lf 16980582645))) (node (node (lf 999903581552459926) (lf 864774700667502616) (lf 8560289170271767347292) (lf 999903581552459926)) (node (lf 9298023808194401697948) (lf 7896017195049270280216) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 130307497681093) (lf 8855446078252865290324) (lf 130307497681093) (lf 130307497681093)) (node (lf 139105067180221) (lf 1062970465587003400) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 57727112224777) (lf 109964250382376) (lf 57727112224777) (lf 57727112224777)) (node (lf 13490512069) (lf 8855301932278463594524) (lf 13490512069) (lf 13490512069)) (node (lf 136904835899561) (lf 16576004108) (lf 136904835899561) (lf 136904835899561)) (node (lf 141304358969569) (lf 1062970465587003404) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 1597587) (lf 3473719) (lf 8117450182627737239578) (lf 1597587)) (node (lf 1482931) (lf 1080966174479351866) (lf 1482931) (lf 1482931)) (node (lf 8120967255) (lf 8855464068462118993960) (lf 8120967255) (lf 8120967255)) (node (lf 70926084202601) (lf 999902477677985843) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 14429642887) (lf 3260781) (lf 8191345264005464424508) (lf 14429642887)) (node (lf 9224227824150620029082) (lf 1117015865977405536) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 140202699579551) (lf 9150422829054728552500) (lf 140202699579551) (lf 140202699579551)) (node (lf 2089207) (lf 107756703039496) (lf 2089207) (lf 2089207))) (node (node (lf 1843393) (lf 1135014318682636312) (lf 9445795942803289505896) (lf 1843393)) (node (lf 12819325103) (lf 8265105198911463276568) (lf 12819325103) (lf 12819325103)) (node (lf 9003056068993060733092) (lf 9298240000213807661152) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 9335178535360133824700) (lf 107756703039500) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1342130966965354530) (lf 878297596391964716) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 1794243) (lf 9298194926834138529820) (lf 1794243) (lf 1794243)) (node (lf 7449960547) (lf 130853897093132) (lf 7449960547) (lf 7449960547)) (node (lf 9482761497348356702400) (lf 990876586591076366) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 2617319431) (lf 3195205) (lf 8707908122574102265882) (lf 2617319431)) (node (lf 417831) (lf 1080969473014235200) (lf 417831) (lf 417831)) (node (lf 14832853203) (lf 7084387488397454164012) (lf 14832853203) (lf 14832853203)) (node (lf 17248952557) (lf 1044942877702815812) (lf 17248952557) (lf 17248952557))) (node (node (lf 8043618171440365453450) (lf 3506547) (lf 8560181070686570725444) (lf 8043618171440365453450)) (node (lf 68723839311925) (lf 1135033563021803622) (lf 68723839311925) (lf 68723839311925)) (node (lf 1843423) (lf 9298113881832055013440) (lf 1843423) (lf 1843423)) (node (lf 8523849851) (lf 1071941381091704840) (lf 8523849851) (lf 8523849851))) (node (node (lf 88255274414894044026257412) (lf 1008892087766876188) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1597507) (lf 6420223628153316507676) (lf 1597507) (lf 1597507)) (node (lf 9076870068535266394278) (lf 16575987720) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 9445881521099733975230) (lf 846766893925957644) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 4094009357) (lf 1080971124496269356) (lf 4094009357) (lf 4094009357)) (node (lf 14966972615) (lf 8486511167091189219358) (lf 14966972615) (lf 14966972615)) (node (lf 68726792429613) (lf 108859637678094) (lf 68726792429613) (lf 68726792429613)) (node (lf 3244301) (lf 891816085010481166) (lf 3244301) (lf 3244301)))) (node (node (node (lf 147337511018500) (lf 3342667) (lf 8707745998485074772004) (lf 147337511018500)) (node (lf 9076653869361316282518) (lf 131954818703472) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 12839492374438441861204) (lf 9371954890327439704108) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 2056371) (lf 1153030368271532102) (lf 2056371) (lf 2056371))) (node (node (lf 1548445) (lf 3383707) (lf 8781713136357328388164) (lf 1548445)) (node (lf 103916399665325) (lf 6198817661073102192664) (lf 103916399665325) (lf 103916399665325)) (node (lf 59930162520133) (lf 1008923977697722454) (lf 59930162520133) (lf 59930162520133)) (node (lf 70926889607277) (lf 1153024867290284040) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 1368103) (lf 1026907585788018718) (lf 1368103) (lf 1368103)) (node (lf 1026937276696404162) (lf 900815593455075356) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 13282196226605860044840) (lf 108859637678088) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 70926889590849) (lf 1153024867290284044) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 385039) (lf 1035935128356700206) (lf 385039) (lf 385039)) (node (lf 14698602707) (lf 9297942731852075089960) (lf 14698602707) (lf 14698602707)) (node (lf 1135039063399416036) (lf 135805524606990) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3375389) (lf 1044943972181000206) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1106053) (lf 3260721) (lf 7305649328194964455450) (lf 1106053)) (node (lf 7583834157) (lf 1116999922052169780) (lf 7583834157) (lf 7583834157)) (node (lf 5839052823) (lf 9150539916047970631720) (lf 5839052823) (lf 5839052823)) (node (lf 140203907735727) (lf 1044925280483172388) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 954862087519273106) (lf 3457381) (lf 7305793462074738245692) (lf 954862087519273106)) (node (lf 16711622825) (lf 1035945575126450262) (lf 16711622825) (lf 16711622825)) (node (lf 69825364418591) (lf 8855392014166615818286) (lf 69825364418591) (lf 69825364418591)) (node (lf 16980549861) (lf 103358119641096) (lf 16980549861) (lf 16980549861))) (node (node (lf 12953313433) (lf 954846693215076376) (lf 8707908158857985982556) (lf 12953313433)) (node (lf 4362592303) (lf 8264979098121896673304) (lf 4362592303) (lf 4362592303)) (node (lf 130307766132933) (lf 9298239993616737894484) (lf 130307766132933) (lf 130307766132933)) (node (lf 141304224719037) (lf 1062971565098647560) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 128104447402149) (lf 1008898684836642856) (lf 128104447402149) (lf 128104447402149)) (node (lf 127556839325892) (lf 1117002669220626460) (lf 127556839325892) (lf 127556839325892)) (node (lf 132506789159081) (lf 135802839924748) (lf 132506789159081) (lf 132506789159081)) (node (lf 141304224751857) (lf 1062971565098647564) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 872488965) (lf 3391803) (lf 8781532969282489057306) (lf 872488965)) (node (lf 1482805) (lf 1135009370007896122) (lf 1482805) (lf 1482805)) (node (lf 6510256153) (lf 9150620980841263448104) (lf 6510256153) (lf 6510256153)) (node (lf 7584194665) (lf 1044938479656304700) (lf 7584194665) (lf 7584194665))) (node (node (lf 3825410057) (lf 3211631) (lf 9445723861019995635772) (lf 3825410057)) (node (lf 35738222026805) (lf 1035953267949748324) (lf 35738222026805) (lf 35738222026805)) (node (lf 9371954918371161129118) (lf 9150620987438333214772) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 8121131113) (lf 127550328258568) (lf 8121131113) (lf 8121131113))) (node (node (lf 319523) (lf 878297595318222876) (lf 319523) (lf 319523)) (node (lf 17114325167) (lf 9150593950447406153752) (lf 17114325167) (lf 17114325167)) (node (lf 61029942616135) (lf 8855473108646722584676) (lf 61029942616135) (lf 61029942616135)) (node (lf 115457138711704186634747966) (lf 127550328258572) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 499757) (lf 878304193461829676) (lf 499757) (lf 499757)) (node (lf 1925259) (lf 9372062967922403770396) (lf 1925259) (lf 1925259)) (node (lf 1007723) (lf 140754065293324) (lf 1007723) (lf 1007723)) (node (lf 3252619) (lf 1071941381091704846) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4764917767) (lf 3342661) (lf 9445804907121590779930) (lf 4764917767)) (node (lf 1515687) (lf 1135012668542779456) (lf 1515687) (lf 1515687)) (node (lf 16846151899) (lf 8265006130714777223212) (lf 16846151899) (lf 16846151899)) (node (lf 958563) (lf 1112518863486812228) (lf 958563) (lf 958563))) (node (node (lf 51129237069837) (lf 3408249) (lf 8191345268403510935620) (lf 51129237069837)) (node (lf 33538661785629) (lf 1117024662070427760) (lf 33538661785629) (lf 33538661785629)) (node (lf 17248821469) (lf 9150593972437638709312) (lf 17248821469) (lf 17248821469)) (node (lf 8523833403) (lf 990882084149297160) (lf 8523833403) (lf 8523833403))) (node (node (lf 95119098552453) (lf 1080971123422527516) (lf 95119098552453) (lf 95119098552453)) (node (lf 1614019) (lf 900812294920142876) (lf 1614019) (lf 1614019)) (node (lf 1908841) (lf 16576004104) (lf 1908841) (lf 1908841)) (node (lf 70927023841401) (lf 999889283538255884) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 59926403915789) (lf 1144021519279570988) (lf 59926403915789) (lf 59926403915789)) (node (lf 1695945) (lf 6862963506918730334248) (lf 1695945) (lf 1695945)) (node (lf 13429788191944845590572) (lf 120954265763854) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3162383) (lf 1062952873400696846) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1216014782356905990) (lf 3277145) (lf 8191246171619522560036) (lf 1216014782356905990)) (node (lf 3825639449) (lf 138551888470140) (lf 3825639449) (lf 3825639449)) (node (lf 123709890978005) (lf 9372062976718496792620) (lf 123709890978005) (lf 123709890978005)) (node (lf 9224480056518695862450) (lf 1071977669606621276) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1302559) (lf 3178881) (lf 8560280150977884684358) (lf 1302559)) (node (lf 106115557138605) (lf 9297870665461944008728) (lf 106115557138605) (lf 106115557138605)) (node (lf 64328477483077) (lf 1135030264822464608) (lf 64328477483077) (lf 64328477483077)) (node (lf 70926889361469) (lf 1044942872669356040) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 11745435815) (lf 1134993976845107230) (lf 11745435815) (lf 11745435815)) (node (lf 1630279) (lf 7896017197248293535772) (lf 1630279) (lf 1630279)) (node (lf 128108608659657) (lf 122057803939848) (lf 128108608659657) (lf 128108608659657)) (node (lf 70926621089889) (lf 1044942872669356044) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 7449600047) (lf 1116999921649516590) (lf 7449600047) (lf 7449600047)) (node (lf 1744981) (lf 9150395800859894513704) (lf 1744981) (lf 1744981)) (node (lf 1135039063399366828) (lf 140746078707726) (lf 1135039063399366828) (lf 1135039063399366828)) (node (lf 3359007) (lf 999920069864292366) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1597573) (lf 3391797) (lf 9445471640749164757018) (lf 1597573)) (node (lf 1369155863667130412) (lf 878307492936286266) (lf 1369155863667130412) (lf 1369155863667130412)) (node (lf 1108007568553951430) (lf 9150548923247225389096) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8855513644349823500462) (lf 1062939679261089828) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1237015) (lf 3424615) (lf 8707746011679214305340) (lf 1237015)) (node (lf 4094124059) (lf 1144031966183538774) (lf 4094124059) (lf 4094124059)) (node (lf 105785658223678075989245982) (lf 8486529190285791756334) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 16443547829) (lf 122052099014664) (lf 16443547829) (lf 16443547829))) (node (node (lf 1286297) (lf 1008913529116033048) (lf 9445804943405474496604) (lf 1286297)) (node (lf 8523341883) (lf 9297996766251510611992) (lf 8523341883) (lf 8523341883)) (node (lf 128108474179749) (lf 8855446079352376918102) (lf 128108474179749) (lf 128108474179749)) (node (lf 139104664527069) (lf 1071984262045827080) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 127554691580068) (lf 1035935127954047016) (lf 127554691580068) (lf 127554691580068)) (node (lf 745539) (lf 8412724189696705167388) (lf 745539) (lf 745539)) (node (lf 8855486620552901755048) (lf 120958292295692) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 141304224555201) (lf 1071984262045827084) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 4630618117) (lf 3326269) (lf 8707755000186771390490) (lf 4630618117)) (node (lf 11363716797751741530148) (lf 109964250579008) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1549291054145634328) (lf 900815594528817196) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 132507192107241) (lf 1153024867290767420) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 50031738724379) (lf 3309935) (lf 9445732868219250393148) (lf 50031738724379)) (node (lf 33539064504365) (lf 1117018061242564708) (lf 33539064504365) (lf 33539064504365)) (node (lf 70925010329693) (lf 8855401027962940342330) (lf 70925010329693) (lf 70925010329693)) (node (lf 141303956283625) (lf 738675003700232200) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1351717) (lf 864776899690758172) (lf 1351717) (lf 1351717)) (node (lf 8657575997) (lf 9150620972045170425880) (lf 8657575997) (lf 8657575997)) (node (lf 128108608643271) (lf 9298276032309361573990) (lf 128108608643271) (lf 128108608643271)) (node (lf 141304358887647) (lf 738675003700232204) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 3020201997) (lf 109964250415148) (lf 3020201997) (lf 3020201997)) (node (lf 7449731143) (lf 6862999530218191224862) (lf 7449731143) (lf 7449731143)) (node (lf 16040943843) (lf 103358119960590) (lf 16040943843) (lf 16040943843)) (node (lf 3383707) (lf 891802890870751246) (lf 3383707) (lf 3383707)))) (node (node (node (lf 108862792450183) (lf 3260743) (lf 8191201135623248773156) (lf 108862792450183)) (node (lf 1466535) (lf 117661167083606) (lf 1466535) (lf 1466535)) (node (lf 9224371956933029675162) (lf 954873083708735532) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056437) (lf 1153029268759904324) (lf 2056437) (lf 2056437))) (node (node (lf 1279072875734867994) (lf 3187075) (lf 9445723865418042146884) (lf 1279072875734867994)) (node (lf 95507501207548606221221916) (lf 1135043458626453624) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 6778806307) (lf 9150666030031676768320) (lf 6778806307) (lf 6778806307)) (node (lf 16980598971) (lf 1071946878649925640) (lf 16980598971) (lf 16980598971))) (node (node (lf 125906229502117) (lf 1135014318951071772) (lf 125906229502117) (lf 125906229502117)) (node (lf 1613893) (lf 8855193845887406506012) (lf 1613893) (lf 1613893)) (node (lf 66528037642343) (lf 98417296834568) (lf 66528037642343) (lf 66528037642343)) (node (lf 70927023808625) (lf 1153011673150554124) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 129754989961380) (lf 864786795295408174) (lf 129754989961380) (lf 129754989961380)) (node (lf 1843401) (lf 8855211866882985787432) (lf 1843401) (lf 1843401)) (node (lf 132507057873069) (lf 135804584968206) (lf 132507057873069) (lf 132507057873069)) (node (lf 3293455) (lf 990899676335603726) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1269907) (lf 3277149) (lf 8560280132286187012132) (lf 1269907)) (node (lf 8120705081) (lf 1008922877850550356) (lf 8120705081) (lf 8120705081)) (node (lf 123709890928797) (lf 9150422825756193669166) (lf 123709890928797) (lf 123709890928797)) (node (lf 8121131093) (lf 1071978764487606323) (lf 8121131093) (lf 8121131093))) (node (node (lf 52228882882575) (lf 878287699444989976) (lf 8560289158177139441734) (lf 52228882882575)) (node (lf 139101174472877) (lf 8264898033328603856920) (lf 139101174472877) (lf 139101174472877)) (node (lf 107598678076773038304280644) (lf 1080990367828803686) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 114852675792889672658419804) (lf 990900775847247880) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 11745419399) (lf 878296496611885096) (lf 11745419399) (lf 11745419399)) (node (lf 12027736550504384708614) (lf 7084387479601361141788) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 132506789404841) (lf 135805524606984) (lf 132506789404841) (lf 132506789404841)) (node (lf 116061638510497148659695680) (lf 990900775847247884) (lf 116061638510497148659695680) (lf 116061638510497148659695680))) (node (node (lf 130854635823270) (lf 1144021519413788718) (lf 130854635823270) (lf 130854635823270)) (node (lf 121510330785989) (lf 9150422822457658785832) (lf 121510330785989) (lf 121510330785989)) (node (lf 69826572574767) (lf 846761400327438362) (lf 69826572574767) (lf 69826572574767)) (node (lf 3195173) (lf 1153042459476590606) (lf 3195173) (lf 3195173)))))))
set_option maxRecDepth 524288 in
private def p39227 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x238443d52918d66108a947c29f03594a3622684b6a517113439f84c9096d4a2634c8728a50f01ac03f8730a50700dc9415285806e01ba941c39d24e94a0635986af096149fe12f86730a9d1f8e03687cb0f9a237c47087e30f86030c0048064a4fb00dc03247e9917a1fa293dc73f096d1c5e38587170ced49e60c6919ea4ef074c93ad26b00dd49ce37e81d901b61754938d14900e149be1a2834b04dd49b611a8233006549ae8a485d4a4d3062c0a4519d806e06548ce52678a820e441c552658f5e185c3d4481991122062931c045080e0dc2458c173226512e644488b0896b12e41d484b4a4c30eac1d984b2a4bf185430783b8a4bb02ac21051d38d5e0ccc8e9474f8d5e1d3a56ec6df0e51295e14b81a094a704d48a3497780ee25ce03187d78fae237c3e0496592ca294c52b8add1559043e12c8255021d259608e896512ee1dbc4b9525b8996122292cc06f24af1f3447087c300c521be43783a4906b0a3404946c78d5a1b1a152c2290da20c7405e82a50fdf20d447787ef01bd495617b8092a4a70a7c06a893a98371ab460d52518f9e493e032924d91a61f12365c6ad0526164c365524b8d5a1b2a924c1fd0302186a923c7d9248b238445551698d5a45a2921c29922d148ee2ca923aa48308a405e82a4a47f08a415248ed91de23b291ec16903c1294e52b8a52a4771ab414b86c4a473112c07e80c2a46f489403752358fb2213e470884ea4671c942445231a29e1f2a917c351244f00fc913806c9837166460d522d815a48ae1f58422a4530d44037922786c648963ea884110ad240e4e189d10876240a911c85d11a61f6a475d15300ed2126424884b11d5208646d8820a44323bc41a521f82ee07f412a819ca43b0cd40fe51e18b16478290dc57f2421486626d84fea42f0bc48e152158d36026a909c289034148460bc8550a41f0ca4901520d8a1219da905d1e304794746356829723a14826356858f0d89481e35691d0a40b08a418e80bd0d4a0a1405091a2a40705dc0fe52018d5a0a5c34785950d8947fe336872aa3fb0cdc30f51cba3962a9c569877b149d472e8e591fd0eee29128fec7790ef62a9a8f2c69723c947ee14791f7865a0d328d1c1010ff309448d187f8904f0ccc8fb47bd8f7a209a11ec227047947e635786d90e9547de03591f584621b9415951f383c600a400c85e923e305a40ee51ef8bd61cb246cc8db11b147b634b872a855701ac11882aaa3d71b6439451e983ba17b40b451e78bd6078a8f2c5e70e51478e40f88d694af295c558876f1489295e3b6877b14ad478634b85e70a52477e3358726a3bb1a6c39551db8f7a2122155c3270555228646288a0a3b31ab434891d704ae1b12463c6ad0d2a0a3436247bf8f7e231c32d51d789c615428eac845103f239440f51d38dca1d3a414c7bf1052094244dc8ef1135474634786c49187231446151cf8db219da8e6c54304dd472e529877d1559450e1189142a39308c435786e50ced26c64d881430282283a4d8c9c7028a26c2126c22f0499471e014801902d2059c18281e2a2871b948a14add8eea2b728e2c1e105ee05a2584c1c70b5a1752101c6d90e990806100826304052c1658484351609061609d81848e63114c065472d8e62197c39651c384621b7c15851c18d6602a41f58420a37f1a5c39791bd8cd614aa8ddc231055546e635691b8934b1a643974991932e269421a899098231ab460845338d6205f4273854e8a5b14b43308532a3730a5c34986c8a36f336c69887791a6946d666f8d410eba350a8d9cf351fee036c7e951b181e2101c24351af8d3a14a2453c29503411ee63dc88a6a35b46448c991ab915a21464698850a3530a3c0d091a784c60d328d2c2930d95468e46d882c87170d641c54c1f8d5a306e14b86ca8aa7154c1328750966f197c336840c96631cfc2668621076612c22a9c6af084219b43a541a382f2154a0cfc19f04ae068a596c2970d912cae5958b2d166210a459b4c1785321b2a608c2990d912cbe5978c1f184e10a460b4b2f965e306c2158c12965f10bc21a8c1096572ca4597842b16552ca621784351651468634886c294d326342b18a68a33f00f40e5919d80de466e10e91998f9a238440951978c6e46428cac8df100d464e1a884f300760d923dbc06f0f9e1edc4288364a32313cc2e9518f8fa2463645e887ea3170d4427e804106c946261f68676a30f05f40bd861ea30b00e40c78064901b1ee44065183806200a41e685b90771460642a88039112200a8bfc4550ced45f606d8472a2f7190c2dc85f090132384404517980aa45de0fc8078a297452c404517588b20ee28a3c03d228e01ba8b9c64d0be145c6020916f831645b60288064a2d716cc0f881aaa2d31a3c3635167852e066a8b2c8e51191216646f8858a2c723843e151618c5a174a8afc5ad0ba52f8e37e8be2a2bb094440e88ef1051456e40388df0f95456602a8078a28b0ce436c9144a2af01e48aac39d0355454e3e5915191be1f5a8a7c8df0fc545363f2914b91c21f628a4c8b111121f4a8a3c14b0f9e200646988008e07119c3428702a28b1abc25387890e9d450e19982b2a2830ccc37282aea27f1abc30c913d8302155269ed13d1a7a159c61b513d8ab2157461c513b82f2153a89cc1790b0a0e042a851378ab2136c280513581521082899c4db0a71) (ReplayFast.packedGroup 6 0x7bc9a18864a6ff1f0442c837aa6fb20bc454537b86a213f498c53798356203c43753778766186a99dc13d26754dd6464889ca6e7038c9a85371888e21ba9b7c03f26db0fec1b1536b827600ca9b4c4030ced4d9e1d18472a59b038c96653658a26149c33b536388b223429b0c73f0f554cc60219330a6bf22fc304535d87ee11c29adc0d7229e11240628011105d4d6629b837ca6af18249aac8bf10c14d4e0258062a6a301fc065534f806e01b29a6c045080e4a629a5c03f06c54d2620a8b30a68f16b441753458722498a9a1c01303554d060258076a67f074c942533d817202ec137533b8a1a14f42745339809645da99bc04b00f14cd635c8c70a59b01fc04a52ab889e11442898676a55316b4951c1ef03594a2e372833305594a0e0fc9158a4ff03f491c800900ed49ee0168092a4cf169c0fc860aa26715041c54b3180aa0dea594c04b0f96454403c48fb80f2002c0d548f9a2a223be0f7915891cb012c471c1ef00f123861a892cc91bf074c94148db87a62cc23dbc3510f6d234e1e992a891a30f4c93d48cf87a64aaa458c6a91161154e3578552919b10ec59448cb8d5244ca29dc6a90a7514e6354853886c70d441b1436786a20d9a1b0c35106c10d961a883648d7b1a9435e47398d4e1ce239bc6a70e6d0de61a9837886ff0d4c1bf437d86a60df211cc227047108ee113823a847f089c11f437b86a60dea462c231254522561e89266911f0f4c945486d91b621b2415c8db1055210646d88948f7721043dd483f908220fa407c841101d201642088048fdb21043f647e190821f821f4c8e107d121964708864802b238400a47ff91c21ffa3fac88f0fe9225e46288969193239446448bd91ca238a449c8e5112520de47288368fe323943f847f791de1fda444c88911f520f6444883c916b22f447c4877917a21da3dac8d30f69229646988a490eb234c43a485d91a62172434c8df10d120be46f882e8f63237c3d8488591be22d2439c8df1109196e468865a90e3233c32d486d9196196a435c8cd0cb50fa643983e890d321c41f443a590d60e92433c8690749219643383a4906321b41d2482f90ca0e92128c83104a120b64178250905720b412847b39056094200ac7b300291eee3dd80148f6b1ed400a47b18f6200528acc3c122b1490e35692428d971e8436552118d62484290dc6b1243549761f8925c84071abc1015209852e48228ecc57523b1475e35891d6a3f71e4c8fd473180d61cc260bc6ad182d468635691a0a34b1ab48d24b2d8d5a2cb20d1c6b10345033603580cc819301ac06440cf80d6033a068c06b01a10e361ac838c870f0d641c3474b8d5e1d2a159c23105650ac611882b08ea71abc3a9474d8d5e1d32065c06b01950fd61ad83f48d931ab436446c58d5a1b12361c6ad0d851d4635787508aa31ac42a8513d8d6244f22aac6b10aa91536358854ca2771ac489d454f8d62153a1c4c359071113a61ae84e886df0d5c1b7437386ae0dca89cc6b3227144d63599134883f1acc20f44278d66109a210c6b308411096359842486eb0d5c1ba46698cd249fa900c79724014cce1fb8486917722ec443c8bd110d4cc613780bb0486024a997c84f0f850dd602384050a4e0dd2996c3d107714c162289304a65710541d2837b10ce238442d53298752121a45fc889117d4c9e285851b0ced4c9639a860aa647010c0b347b7807e075c27e87b6a643071c037531f8b4e182a98ec1c700e54c6e1e9844d099612ca98cc365262f46ac2e95315885a018a931c35724c54c4e03187c990821f22988c6b919e94c3e34b8728a61b1bf4239516580a249f20ccc2510cb64594415416d833209ba0b2c16d003a0592985c6970e5d4c26143829101254c1e1f6845ea60b113c33b5303801e0312980c03f0f6d4bfe95c861a909720343f5483384a2212c41947e591c21f9297ec6bf0f5d4bee2008676a5f3078c0b6437186ae0dc297bc19500cd4bd63e187cd91c21f32979c159033d4bc61ad83b8a5df0d5c0238372a5db00dc96852eba1321bcc851514184624502974ca4714b61d8452a487f90fe22f44295043886e11d27a3d0431f1603647a3504381aa036c82152e78dc61d3a972c6fd0ba9466601b819500de466411147e3806e1f8a971c6b91f290abe1188331055d4b864bf89bb25bf08344d752dd84620aba96dc29f18a54b6637a86fd1ffd4b5e33b92b906ba0ee296ac0050355227e46d889e9037210440d52d389d615c2968c19522d92326464865aa59f4b3c06247fb911e1fea967c00f035d4b3601f84f30f6d4a661ab83748f8b1eac94c862080d3234c3e2806780d2000403352cb872a4af2964c3fb245d4b0e1ab92c309094b1e20283ff25714b161ab804506e94b0e20283ff257548b6359922ca583191c1f2442389621acc0568422a57f05dc0ff42ad84620ab295ec65107c9496e226925aa5774ae41dc522b8d6648aa95cc5c10b7e19da95bc6ed256b113426592b381e21222958c1bb0ba94abe261846ea2c703c424348aba2c622aa956c0b3012949ee268927aa5571d2425b52a98c924a9e39f8620a54b132c8d852a38dbe0ab2950c35d0ced4a7e0f7821e95bb102456e529d897e11ca947c39d251d4a6e8ca88a8a53307a419d821ea52f0a7c17147d590821f5294ac0d500e14a4e409821e900f201c46f881090f7)) (q (ReplayFast.packedGroup 6 0x553e8c78470aa9b1124239554b87f611baaa4c05506f9551ea9f9284893b1cd424e526ba4d601caaa2c459021212caaa1c87f08e920fe41f8882aa830d8c43f8470aa7f012c99b820724f909061208092aa7b16b40d7553b80a20deaa9cc0d72a6f00fc036553582c6059c2c388c6aa671664596553188b203320bdc03324da05ec13746db8db61b741dc432386461cdaa97c1f1035954b63d687ab0d1e2cb2a76c03d09ea53b2980c351260154ae36c87890e4d54a636b923eaa4f1b3c39b5525859e08f2a91c787066e185c10155218eba0c6c1a0551f8cbe198c251842104ca1d3aa8ec6110ea1546e92f874caa3316e42f955178db21d3aa8ac64d07c94a76223929ca9bf03f422594df00ed544e22683d30771544601e81d700dd543e27a9146aa1b20bc45485d4a4c30eac93084b106721d32a5ad4b526a1542e1d985f0aa13039c2298486aa0f0ecc243550589924e629b4c40b26d14e661e99398a72f4e5c3e0550381ae11242385501874a53fe8c6846ea9fb038c0849350a9f71ab42ce54618bee17c436d9460a95f4e2422394aea9f31c6426b8489076617baa7bc5bd0b7610141ff8676a9eb03dc25b4805900a22caa79c18f037e451aa78c719090953be09a814aa9db174ca75d14900dd53a68a88810a9cf07bc8a8919522ee002ca6052bb86b24aeaa72c3cf07154c661a884f30c6e4c62a71c03b26d953862dc8620a9bf1f8443754c78d3e531aa6ec07d04dd4d7e9af8830a9b7002c03254c980765322a6cc63723594b7636f92dca9af105424d5181a302052aa52c1bb294950ee1df943aa9ab1f2403254c9a99245c2a69c45708aa52c2a68d37d0ba5533e02084fd06cd533602a83c100ed532e42e8866a55b00ec1b1806307ee4ab2a64c7c309fa213c1b254c782be093295dc3d1257553160fc807aa98707bc0d454c18b5a06ec0d554bf83de52f62d681aaa2ef0f1c8bb54bb84f21af2a5cc489090e1a6436d8676a96f1b94199874ca96b0cc406754b388ba116ca58c50f0a4219daa57d18d074952b630488bf0fbd52ae214837aa95313f48b054a7815a10928b0c5a722c114ae34b852aa94b16b48cb54a3889652861e1882ea93f1004a3143f187e24a42a4ec0eb00fe033a9bfc3bd082a4dfaa4dc3b9019e1b9c1565499889a12129a7c7c30f9a4d3aa4bc081083a0fd2a4ac44b0185524e2d981aaa6b30efc9ac547986a651e2a48d2b922e94cb61ac932ca91f0174137548d80ee454c036548b8e3e102424554898b7245d60359174a90f0cc44625485831e45b2a41d46700d944ce1e89132a90312fc23742a383de04d48ab42a185420a8c0cc547f8a82167a996c5b9265950c634a9430a8fb114ca3dc731019e122408388c4a8cb51948ac546d882a51b2a3cc3fb244d51de1e280fd00f551d604986a1012951ce0e5818d14a551c620a938928a651b2a37c4d7091151b61df853706f151ae01f81cb09f251a60379467a44a0d92a32c7d90f9a01baa31c5bd28c316ec33b545f90ae1f54a08545d807e516e0f7941522b1516604980950d420932a2bc37d03d214d430f54558dda11baa29c85d10f951463dc8570a89f10541bd544d804e0252a25c1b90b664a143ea886ea89311749a85447a60a19dc2de83b8a88b099410154218c7e16e428c9420a887145c9a65427806e509aa20c4eb06c950fe1ab83b8a87b0efc29b837d10b650ee2d98864a7ff4ffc9765439878a4cdaa1bc3fb277150d60228372a7cf0f149f35433827a14fc2745431851a1b1aa17c08107e950b629292eea8574fac8b2542986fa488c8ac542787f60d8c42b94258faa4fbaa11c0370396062c94287d30f9e200c926885124fa019c1b1800b01660fdc04ec149046e025e04e801b012d508699d93f6a83f069c99b541d8396506e0c59419a50a4bd493e5417806e50563ec94138f9a50460dc806ea81f06fc037540d8016451aa05c037031e4ea4997927ca81307c49e254078a1e14841b49305091650162f083b8a807116c33b540180ca4ffe3e193fd8f9a4fba9fdd2f500dd4fe644e88930a014fde2f793f58e3e4bc6386930525e219da9f9c32f11894e160229384a7e34fac97653ef83724a129f6c1cb22e24fae97a9284a7d31f3494253e781fa01da9f2c1bf250a4f8e3e593e1a2a24ce29efc8f90f954f76292934ca7b710c42384c07882a301a9ecc7cd00e54f5e005837c91f71f4c3e5880d22a223ea9eac03d026a01cc9e9d15b22d54f4647787d90f9a01c29e7c3ef095210829e6c7cb00e54f2e216837ea793011c29292988ea71b643a953c786661b943a9520d8a2a48329e2c63123394f0e271854e90d7140444b886aa2ab455499b53c18f0a1caa450c8a110594efe3768474a77b0fac2105339878e4ce29ddc5b90c7e17c29dcc19500ca4ede9978362a76b11240625389888e4e229d9c7d500d94ec63e5806ca75f0dec9d6c3632757216442653a989f20d929d3c7cf249a45b29d2c49b110e217a9d1c85b0f9a01b29d0c6990e554e7e42c87c0a73b00ec428936ca7371914468873f26ed4e6639f84b0a72f454403b5395888a4e4e24383f706c54e4637986390bb14e3e09a81aaa71b19c4298538b8a820e1a9c4c4bd08e145d61e99174a70f1a74295538587ee4a629c1c3b311a14e0637986390ba94d0e0f793430fb201e29a1c8090b5a) (q (ReplayFast.packedGroup 6 0x307ab2fc68104755976143965b8d360932b2cc79b052645a2540c2b7141e589c55f82b70576283c4a98087011e248421c8a80acaf0b3c5148a371585595635c8f9caca703ccb1956518d1e1b0ab27c5ff0ece1b5c191561d80d65872b26c6d1247d592e19b8750ac931d74b23c6cf0e7159161879643865e0aca596d641157e1a545965641886a10ec540808d124158fe340963d847647541a0563b9fb603f485f5639865e1882b1bc029003258d6a188c1f02d14c0e0f1816a946f01ac17991c29403287450082cf146d06b68ca914f035a06a41d193028a670f1c2995231899604c2061c449018648c403856338e3a12229a7c03700964d3c0325631824a0f92b17c4eb290558b61c99132ac571a54b1451558f9645443e9880d22a958a614686c8ac4f0a3434a824ca8af0f04a2b5625873601dab11c15503b92ac617482aa951b2a34558846d14f958861da961f89aa121ab0ec32f2375586e39285f2a46703cc91953d183724f42546d61b08d211ac546561b928e119c4ae561986b20d6cacf56178f0a45a2b0ac2930f2247daad2d5a51df1584e3498c10ac231d0c08684b6ac1f488c9ac48bb8c1a22ec24c488b8fc2222a425c449053e5784425952ea9af111ca6b560d843a09ec10f560b826a45aa2a2c03d281d06160cb8545030958263918676ac0711341e59602ac0f062c0e58222ab4b3de4ad2909f039e4a143e591512c0e43bc99c8fe4ac0f3de4ad2909f039e189c323864921d243c4afbc33f233156967bc960b03664a143e591512b4a06548748fe5267257daad2c1b32c0e189cb04404d809a5692b05cf792c0e189c0dc960b20de0914021960d2c13582410e560d9ef200dca0887d3101a06e40c3819502c643a4099916b2bed582e7bc86270316467cb04c1ef1fc9581e40987cd27de3de2b02c489090e0ee4391871108024a82b01c4c7096d53a699c81f929d1563e1e2958eac0307bcaffc8e329d353a410e55fd8cee4ae41ae9512abf707bc10e55f987621892171c33f05c554be2d9952eabef191c87745338a6601e2afac05526b157ce23e809aabe33de40e1909e8e6301fc9b9845b0e6251d42068094abdf218c3f09282abdb1ae42618cf48a671f7c45f860a8047008c299838aabd700e4a4255e9877e570a9abc3bf26ae570a460c609101e2302af3c4e30a9945b6028916d273e4d62af2d19b00e10b8e37b82e2873f06e47bc4011873e00441d095e1053e1facaf1c80d035d578614f80d90189020e04181050195577e1228162abbb03bc1a483128187035c06155dba31e01c2aecc5230a2219daaebc279047d57561e48396a4d71bf42d3926aaba708a418e8832aba305ccae655cf808609140b4802d046604ec99855cd89b614ea598c3c11661572e1c983e509464e2aae4c72509aa03cc2fa84890a46144498254d98b5a53622d8c5a70b6221aaa2bc05522a22164a2b8078ab8f16b40e2829f074a20c43f4880d018a003ca9e5557871e0dba598c85922a201545988077081e555aa05c04b281557161d985dd0915570e028837cab83062c03255bfa60a1212999c0d3266521fe1b1887f08dd56f642a84b90ba156ee0568420ab7314642fb55b7871e0dc2adac47327674ecc44155b3899a193c1f255b1833e2f62ad7c0d72591484e0b3816b02f2484aaa7c85106c153c622684c929e1523eaa7807080b7016ca4755ad853e313aad3c11509652e2e5c595a7171956ae22683cf096156a606a927eab4f10d45c855a5809e20a2ad1c02d003a0262633cc6d0872319aad0c4db03314e2e1e8938aab3f02a4948529f90324a7aacec89311ad4966025803724b1566e02180992b3300b40b455978b2e067aacac40f2b270f04598559180d21f3aac7c0fd2681563639287230a51562e07a8096ab0311f434c8726a9cb129c19c8750a72f4e5c7de8fc509e63f1a9cbd39709f213f480453979fca13d47f14ca9a52253942104b698d4a0a14050882a96cf108459542d7a6ca0b460239298858b0b4416b82c519512d965b38c4d16ca0adc5b44c4d96ce0aec1608c4c9897012c9cb806496cf2d9c62582cd189d55ce118822f2b0133c6ab98cf0a5fb1c5497e558981e2101c022809aab0f00ec0315585807e01ba4b9c04b12e601e2ac1c0f30e3a1232ac0c0f306921c74187557f831a30baab9c1d32ae549fe8a79151078a49faabec6412a314f6628493049a1751dc68587d900064f62abdc04b00aa3a6aabcd32f22d9520e01f9482aaef02ac01955758a8e0e32ab9c1cf0396418a678d56d1ed607247ad4b27809601d2590cb2119e22c8c2178b2699e310cc2188cf4964333bc590843b19e155c60e79228aadf06540c68edcaadb074c0e681d11e9d55ae1d986410bdd52ee34094baa45300fc914556987660ea4ab3c6b10d5e186aab2c04b00c9558e02d838aaac3010c049555f80fa024a9dcc03b277153761d783b504c2017c93652398b021b225a2cb4d16860b0c5a2514d843e53a48ac4d0ba8ee453491c4b2b96562334684cd09086210b46884d099a1610dc69048cd887223342198d0899fb15dc8eb4cfb8086025c04a822f29b9302e6058cfd19f615a46804cfd8ace15ac67e4c0b981a303c2b28c0aaabb1f2c037555b879a19241f2555983a618b42ea555781ee12caaaac0ef069204c2aa9c7cb2641554606b84490185) (ReplayFast.packedGroup 6 0x5c441587f329c6214c42b918d0faa02cc81590a301c60fec398938900860374a079064965b06548614ac7a17e58ec561c3c500ed2aee0c5803b009601943e187c1109e45448c59339218e43242dc863f158606cc55d4ac38076062c0258abf8546019255dd4410be10a8e3e091510f8620241514ab783de455a558d4d510ad26c67b78eef136200dc025806f0f9645448bb90c9079a191c1f284cf217e2a861e288e295030e549314a6987d6107a524c447294128a62d386290ba527b69d3806e938f075c09f85c303ce271c1ca8eef033e430c0c5863707c22f7a4e3ca2913da42dc1e681d7007a0d5c7208e3d138e035c815804500d60dc41b9869d08064ae41dc845d0cee142c861818d29de200c3e9940e938f28a44f690b703ae00f403987d30fa212e4401880d231a271c52490c3031a53ba524c3cd0c8e0f9425d847107ee28de0228370945313ac27a90c3141f0e54a1a49ed83ae00f4777818b250a1f4c40194ef09d64d324e3c3a30ba604d4a77820f297926c60e981cb218e50b4832499b839601ca311c2f327e5187631183ab0c3925beb2f91e32975254e03f80c892430d6402e936a91b30ef4a2748458d061b442e48700906f1a2c11e473782ea17f446546d78cfa15a414186bc875b0edc1d69249040119563e9806e848f09140b5420b848e0edc105896f0be1082e1058abf0caa59a452442398252024a105c6551492091c4e3823900520064b2c829328621b1c0b5865f19e21cdc4f6820704161b5a39bc06b0652048c15983108daf266cb308aba8cab091c4e382170e6d091e32a89211492091c55f827f0dae2b0c3b78837156228a418a8845108e0d02422c655124229241238abf0dae2b0c3b7883703c607845588a29062a21144f68201027e19ec13f882111b22a04b2f86bd1576283c309815507c229a2422c13f04fe08344cd81552c7e283a41bc6d7076e25bc2f746d7924229241238abf04fe28dc5148837108a07840ee85eb060a2aec50787790d0208444f68177243e07f42ab83370d7a2b1c46a88ed0dad211632a8247157e2484524827f027e20dc0aa8a0f2cbe207c4228a3714520c544a98abb0ef20d024a9c9211492091c55f883702aa195413f813f141e597c40f8845146e28a418a83410ef626c241bc99b04322aec2f591c703c1091e11c8019004e50c44a9824724860c2404942479242292411c94310052006441b9661133605a40f0864d2496095c12a81fd048d20de561823912a650c44908a49076e00a400c83ad157617bc3b981e1156205a441b8c1b2c61254ea1883b7005200640f181dd02d258dc14b859522d217ba490c239076e00a400c89212cd22afcb2c8293234a1b1c349895303c607742f7859502d1254e00c802705fa026a490c239286259a455f465584720ad432a8a4902460aac097812912a628a455089210582283ca188ab68cab0ad45968a0f2c4619544cd4b2d856e595a32ac2b503c6086455d85eb15860af4514961d048f08344f642398eaa195411c8a29048e2ac64138ac7146e2b0c0f181e1056a0bac177813f1492283c18d82730d0e58f2123c2391452271c12382ab2c3a2cb45244247847228a44e38ab11336084c1038a49048e27b2558c0290032271c558816b2c520d245245629842e082455d89ed0402191490f4ab1956229241098209133627b40bb8a65865e07f24d8c3e3154108e611c8a490caa26c41a481e2936308e452489c7048e27b4105873792de2aea123d20f0402266c3248215157508e612389c705721cdc18a8a0f04e61d541a08847104208f411c86790d0226c455f899b2a6629928e1c6932a652cb610489ec8e6f091c4e387370426266a55bc43b157d1cde39b8aa107be29924b7c3e114c91cde5329641165a166455f4247862a19543aa87371576078c0f082b5048e211c1a0827304f65992123c65503c204fc0f182b50eaa208446c8247157e09fcb2f8a0f060a0554561899b0cf6083435e89ed0ac608043098ab6848f19540f0813f03c60ad43cb8ac3048e266c0aa896e848f19540f081e3005200640c38169041a091c4f696290c8a080239bc65503c6195439b96632c9e211c410829d23860782b31c2bd056e0aec5618a0f12a61e243c280871542598c55f564f862a0a74014801903c60784b278837060605a410889ed066e480ab27c75503c60c1450782730681470e09f8a81060a1e145078abf04e6597a540c13f158620dc181896f941e09cc343823a906f0cec187821902aa266a39cc68704791cde3aa8ac70dae23d48ed88f1106e189c19d873712a6049455087ab06121ce239bc31505761cda32ac755076e01ac3278abb0bde17c438d91c31452195455f96590f0a1e645248ac715420c5439c895305761b5c47888f5106e476c39bd529068202f413e896f022a248236bc6d7062a593c39b89ed0bf2080239cc06b238628a436b8315023e0444490896f04fa125439c88f523b60d0410c82b7150259964cd8155141d195603583b70c9e17bc38d91c3145217c455d87552cce292432a8953024a047cb324655862a09fc15d8341108e210c41088d9244259ac91f8655047a1af4507856b2c46266ab35c0bd12de047408a9664accf0edc32785ef0f3e599ab34c12f2ccf04a4b32caa12cc710ec490484984fe19ec15e86d10682212438056618b2a)))) (q (q (ReplayFast.packedGroup 6 0x236e32488da8e6f156439b541f84f2597aa07c31b2c914d8e1e09548a6b71574ae853518d02575a99dc3cb2b654c5e1e89574a4731a4c91c528789ae560a18fc31f2a5149760849362916315744585209a62e0d928fec2fb2cb9430e3cc9242a17f02a491550a38b7e4cea742c6b324b939fe34892089be300546f84e69875617ca72cc24502c938e6114822b0b6606ba0a7c03f029d388e1ac83b89c0701bc8ad81ae9b5b1f4c2d995e29b0308a411581c3035d352e38c84888ffb114c24447e788a6039c24447bb807e430c8ad94108f6b06e491444598e4a428a0a7d40f03961f4c401814e8733111c24d422d837258ea0a6c22d04524ed202dd1fd0c35005600a8e591b5a016ca9b87d3101a430a02dcdad002a396401f8351045a08ac02d87b50fb60534701839901ee01dc1e281091cfd0e660a68e031b5a005472c803f06a208b4115805b0f621f2c03787b50fb61eec0699351088a116473f83c510de069c03c414d9b5a005472c803f06a208b4115805b0f6a1f9c3ed87b1109a1f2ca9c8e7509aa053407e8e7f089a49a20a6c22d04525894063405b8096360200acd81008a36b4a1b8e75006e012c116822b002a0e641e083c50f6239a473f87cb0ffa56dc1c7806d0806102c1b980d700b6380c22b94fc802b0114a1b8e751b5a00dc025822d045208ac00a87d30f96200c3d890bf07420d4c07b8e692b6e0e3c201840b06e6016c9ad8e0301c6512202dc4eb1a96089411582270cee4d942858e231d0a063c0a64015808a36b4a1b8e75006e352c112806d250a034c06b80db1c0638e403f8eef054e39fc223801506a639a41e495b7071e100c1b99287020a10841c4805d00b64cf4120528780fe352c112935101921ba49b29286802b36b401b804b045a08ac00a87bb10de1f64a0f54379b5a00dc025822d0456101c02292632b6e0e547348e8506a61ec43e092eca8271134a05c4cb090d4cce02195dea50f06fc711414f8456089c01e814ea18706e48615269a6964ccca9b52278c9e17ca909c0eb250d45e64068654a19308ac1139268a18f18dc2e950c3845208aca6150bf845a08ac8a887b1073201da85bc0512b0d42b60e694a8a147114c076848a854f0394153810701913bbe084845901ca032a07fc0ff1ddd419602a83c12c1e45e2815c51902cd3f6e14c86c69edf00fca084e41807e504a405c801101538f6421834095774c541bd40ff81fe3dba4d8c3fb271103fe4d890a300762aec26a84cf216e42fc9b6884d22a203fc7ed4abb9362428c1a88abb216e3f6c71e83c9079a0f2c85690c9217e111c07f943b0fb138f655d90b71fb638f44d890a300760f9472090c3072642b41fd936d078248a4426885722a21f24a9f4e41957642dc7ed804b1362428c01d94369c7b012c863864d0c86430c864819526721f5c93e4abb9fb603c471e90651362428ca058abb218538f686389b1214600ec7208e3d244e1234243870d0e3e0ecc226844f08a64c14aec90bf205604f427492132a1606cc7ed806f22a6563a909c0430c9a17ac90952279362428c1fb934b10ae1f544d890a300765042863c9b1214600ec86387b720ca489c06996412c9e42dcb1f8043091a121c22887290d2e1a6c04b809b016600b40b581690366061cac8806eac9f431c4d8963d214559064d890a309aa42dcb1ec3fb2c79489e4d890a306a254dc913964109aa593ab20c7cb1362428cb20964f87f642dab20c3f701e2121c2268453217e40ac93f8fdaac7f0fdcb1ec1c7245111e623c83b8a73b4e743e7563b87ee48a2a79c13509f253cab18c1d311c158a61dc92a186b64a82960c3cd2581587632185f0ab630654558919299e301fc9564b2d8d261b0a4e3c4eb25dd26c67b7803719e2431c99087cf249a271c856838f1fb6012c4d88b2d24f953560f8919ea90b13ac8b049c799e2431c7b7803703a64c8497a87d3218612e41ca851f20ca271c8649161289f13aca1a451f872a147c97752f5806e4bb497a9320a8830d4c22383bd105d50f6253874ea7e713ac1b753a788b253f29b5c7330c3533c66788f6ea4931f048f1d15111c538fe9d085ee99e338fc85b8cf1215a478c85f924910c61f2454092ed2185492667890ad243f014446c51e39c7e42dc01b8cf1215a11341e584c72302430c9ee9065290a1f045988fdaa3030e54a8a4e3f808a460485f913b2186478c8648e3f088a1124a7e902aa3c700dc67890ad06ae16e48ba902b01ae01b43e7924d25d9460667890ad00a2011489d90c311b2455e43187c925d944ee1ca851706e538fe67890ad00a20d4ca1e4e3b80a21f2c42c88d899e333c485b83c9071e50b48328e3b1c7e0f9425d81b522ae44ec00c806b06e23dbc81583f70892035ca475157826a00e42fb951909d6145c86490c3031e53bc3fe919522d544ee1e483570db61cac9d086972aad38fe1c7942d20ca06d471d838f0c9a50b4832818b2b6138ee1c7942d03b933c6203934d19e2390471e85210a1e518c98283c92b6e0064a1f4cf186ae19c41ff844f2792419467890c3031e0f241c795b72aae005c00c838b265a0ee47b7913b0bc606fc5ec4cf187222b1e28b836e957f46041b247f3831606d40258039157d03fe851803b01fe1f0c427936c81ff0f14025807900ee03fc19080f7091e2b1c851803b1c7638fc03280630502) (q (ReplayFast.packedGroup 6 0x5c4e2a0938b2ac6186c02d84210cda1d3ab88c3c5105d5c3e379966cae1b231c0b4570b8faa4a12a75d4eb0bb10e961d2918d08e95c2639a8532acaf1a5c3934d7bacae0d926bccd7b1af209bab83c6ed2e055c162d3862b0ba15c0e26a8488ae03169c31485d092ef012c4bb56ff8d5e1872b3fc2452cfd5bf6016801d01355bee3e187d92a7d5be6117823106155bde1d1846ea8ff0e4ca3f533180fe4cc2b3fd67f26655bd62268b30ade750c40b4566d8c5659b2083c4530106041ab78d4312b35041e078804300d6114c9b9807f020d5bbe1b183f7259951a62759468addb0e0459556eb8d5a1abc3d656e98b4e18a48d656e78e661eaab72c3c72dc707ec47dc8fb00dd5aae03787d30f9620348a896aaadc31f6c42e9348ad575aac03c526b81b649aa082c10526615b7e28e869b02c95b76b45884c835b0a7c06a81ad27995b6e3e6884f24d15b66269955aadaf0fec78956d5807e121424483f701a636fa591cb2507c62c8ab69c45301da1222ae8c2452ba12aee0288abaa57b134c95e55df81d6577aa4cc4c729315a7eb4f8420813b002c04e56d18c764672b66c7cb2d9a1f3ab67d43119e9573e07795cead9b216492696caab23062cac885448c0f4d6ca078606ad971eec0289314a2b7456ca9e56c98b5e528ab63c29f03594a36265928cad8b169c3149190819b039c066448d81e21232b61c19522d95b0645996bf8faa4c82b5ec35d027a00ca5d4c56917515aee34b8530ad731bb458456b7a3364c82b5ac0f309195acea358f1c8b63072c83d45af8b5e16c224fc733093d202e405961caa870fecaa156b187f6112406c86fd2a87550ca7156af966e2692b56c84d29c55aae00594bcad4f538c22496a6ad53020420656a7acfa2132b52c16d02d15a8e14f952eaaf300ec8c981952af15a8630b86190b394d7e2d3935ead3f0fac04a569d8486025ab4dc1d10dfa17629bcc1f10b6604d49bc4d8189f206d46c0569990ca22dab4bc6f325615a563c58202ad2705dc0ce569186520d32b47d65b012d5a361b291ab0bad5a2e42c921ead13169c52456878dda1232b42c0f724255a0e1f5913501255a0634e840cacff00b4ab0567d8b4e0efc41754db8b4e0efc4324abf8076462c27e81cd0316215c55f87c929b559ee1968750abfb1c2438a95fcacf31b9c158438d8a960e32b3bc84f29c507ae46481eaaceb04f42745673a3564ac2b38c6ed256316b4958566f830e05a2b36c5a70ba959ae0b4802d013559a62758360accf026c016816aa7f3136c9fc8538accb232444e88b0abc7578c42a529b8c6e4a6ab31c30302d1597e2d39648acbb103404c565790aa593e25c85d8ac93010427e81cd24115906117823302d158de11a822f01314dd629b958683db0fe49ba41eb83d607b43d940e981d2033ab12c4eb22bd4d6642c9358ac3b16b40e0938ea53713cc2d681bb2536001490455c788920364ae3561190aa529625c915ea537529494d94c0ab0f16ccac3558b848a562ab07c4fd2bc7073425c85ad2bc6457a972c1d125c9457e0dd915eabc7203440194ef041e4e3a302c8850c09578644084b9272154362d3862d2a1905b60cb816cabbf114c24555c583e206ecae255d7a48a204aae8c07f01d25582066c4530199126e443849aab8b352494d90acab7f13f40e685d2ab6752e41dc558783e21822a50c88511515276229949ca92708bc119816aa44b44f41c9854ea053112406b84729c730ecc2f94e039c06035406d90489c0740a406b90b49bef17dcae285f49be30fac2064dbf80e648941b14dad807e035414f8dad00e536ee22484471d91360609a8abe9a9304d4a4947fd8bde0ecc24247bb877e54ea172c4470b665282170c05126b10b7e1178231062108ae11a8231019d053e3dd8df71b7e053c0d982290456089c01f806f1b021f4c406883d1a9236ec0d48e391be2190c17082e505be1bb410682110bde057c0ac8bf485c3034c06d80d51ba636e417084d50ff935260a781b3007e01bc3e988030f7635226fbc7bb029e076c6dd81b3007e01bc3e988031a9343246a8422587f648a20a7c7bb2b0e374c26a8e031b7e073c6a48225007e360403787d30f9e20f442882e10bea13ac0a783671b760fdc29185112b7d0b8611482270dda1c64170833f1bed561e3dd8e031b7e073c1148227007e036c03987d3107a0b8c1728df70dda193c6c085f29ceb0fdca474e039c0613acac34e039c061c94ad94e03807e3dbc3e987cf101a21441b183fb045606e4701916b0b4a587473a55cb80fe03a40218245013556ce2fa85a51c05500e22e9402ab0f00fca338f6e9c0708a4115803f0372380a6c0c03f0b4a070c8bc8d80820f041c490933088871ae42215583803e00c40b155758d3e0932aa4c65f0cd614baa9cc71b2a2d53ee35894faaa531c94a76c0f324b54c961e19324a9bf1a5c2974abf80822afa398c0e30e6149ae0ec926aa9bb0f24ae54c4d878a537a151c1b50545212e0db884a8187035c06148498ede2122162c2c5189953660eb94eca7ab06e49ea539b87a64e6a933c62d24cd432601c90c892df09e44b754c388925782546c0d3151952a68d09636a8931344b084011802600429a4c3c1269150de0dd94d8a52b076494a48cd816623329d4c25f29b90fa602093a886ab0d541f4486986aa21a2954c1bb2551) (ReplayFast.packedGroup 6 0x41b43e7885126dd189626e8f6f20d913767e29747210e237cbd88edb09ba0e3c83c934910b6218c3e687c90fc254fc03744dd9db65ec47e29747210e237c70e8e19008a0dc41b984030816137426c8e1710f2220c36991510faa423c561958f266e01b41e692b901ee40640f480d326e6254c22e91d30c4a19da70bd747210e01dc83f804506e20fdc26e84d9212212f42018373088e387470c938908de036c06b86f320c2406484680e92961137603b907f2e8e421c0228371097a3f141fb8edb2f621374847941526711b4e7e28edb27c221e226ed747210e01dc83f8447079a13741f2846f0c86220cb5f908c89bb0f34aad83e52122190c379908c80ef5ec47e288df1db6012c26e807701ee5d1c843958f2f75137676d946120da0d4426a8fc52e8e421c46f8e171c361f643ed87dd0fc21f34427924d110e5b6c9a59353088a0fe4216843710de126499086d309b951869318fc52e8e421c46f8edb00965184836838f20f2236443187e100ee563c07b97baa8c33b6c1ef8fc52e8e421c46f94612db61f64b7d958f245240641fb9734a8c33b6c1f08fc52e8e421c70e8e19089e114c80c958f0fb21f34427928526420d940d9908d09d65182bdec4532db55eee9099018a4df05dc93740e988ba03a226ec36306ca0ff426e886aa8df1c64a37545587ee5152bdcc547270d5d1eba38f588c4b138c3125747ae8e3b6ab55c1d303de5aaaba3d747211a074c94287cb22a2237c4728fc4ae8f3f1476d97470f96454446f88e4ae8f5d1c7ac97b1806e3b6a952c44d25495d1e7ac806f00da034cba397b120fd5d1e22684c709121c94ba357b78cee100c1fa53c3802e01749e183728fdb1fb443752e58b4e18b497257b58d261b22bd8c0d7274e40629b0c4d126c14b1e9639794aafb1c6cabe535d8fa201148c6935d2b6d237e7ac8fc5078a421c1e3908f2f625ecc84883bb099e0f9431386431db6423446f86ed0de61bd483f94ed20c15ece266955aaf633d647e283c120f20e3c83683c5210e4e9c80c97b12b5e41fabd8cfc5078241e41c7906d078a421cbd7c22d28155eb607a8488af5700dc03944e782fa139c2a845d780e21f4c3e884b9231a4d9c2eb5379836a4de29d2c3c5082a4e94ac94825847a037c3fa8824af531e842c386c4af4f0a4c34887a30d8d5e9613b823eaf47161c8d056658d52136cb3257a1839e072c82c4b7f87c217ca5b2c6750cca1032162cb65058a2dfc5b982b916e92dfe16582bf16fd336e66d97a119ae1d9c69a57a18eca1df46734cdb8ef21ddc3af8cdaaf3f010c123579d8b7613a2bcdc1c72dc95e6607f85a703a61bcc93a5797889a4e64916888eaf2b0d5ca8957938e3255f2bc8c0d700d94b3e06a975c9587012c561480f8d261b1a3f6c7ed101e4b3abc7c6650cea08bc11a978d881a026abc5c00522d55e261e992a6af0f1c94b5a4d81831a3602bc2c233045e010c0b4578383b60b7abc0c1b92dc95da60739768aeff16e4a8955d581aa5752bbec25f04a60684119822f0a4a05a2bbdc51707220dcabbcd16b03e25dde403821c9ceb112473a5775837236aabb8c1f12ee15dce28b85eeaee307bc6f9576f808e076cbb74e219afa062c71042df81ea0b7abb7c233045e14940b5576d808a00ca16fc72505bd2e4e5c982c316fd5dae076976988a608aabb3c0950516026a9e6c1c327995186a30871f0bed5d2eb158b668e875d2c7ab40e980fe0aa407446c18e2e1ebc3d586c10e8609babb2c6ed24e94f6628a93d8aec7020404d5761806e0914021805122ca018c0c380b324f749ec999575f8b7a0aca989d31310ad5d760e18072aeb70efc20a921f0e6a5d6642f8887093145b601c818f22d95d5e1a984472997532c90f57058de65c12a5ed21f1f354fee0eb93fa9a43105469053d7aeae01ba45cc5a7077e182445b88b9101221749eb94bcaeaf000446c5755900a174a8bcd1790355352635c8d2c918316cc4608d48aea707040e38f50aea326cc0a289c8ae9f19b4394574d882a347a054c0a9084953be0e094eea9bf0d741d885f329be17c2ba5c7351ebd5d267458e8d04dd5d1e0df81c320c147fe33191feae8b10541bc417f807e1f34427806d06ca0d8c069817eae8733b459284391a015d0639296d2ac131c44b04430b81de0914185573f8802020404a4df7848a010c6fb573d8d3a1034338852ea08f5cf406a80db208d5cf681380d721655cee1b1973987ee502a083c0f1020d5cde1818098a9eb1ccca7a44438986110a934d6f5098e1f2c42692689bef0d941b184eb07ee599a0bfc4eb07ee37da0bdc17b02fe09ba7ddc1c31f755cd60738486ae631c6426b87fcac5f17dc71c962f091149fe06b927eabab0a7cb984e23abaa388c1cb56f58796131cb7a55a387822aea00ec02d003a568cb99c11f01355cc61cd839d259d502e22680f128155cbe37b929cae5b1054692c4c10e6a34926e8cdcd1ba219dab95c3b309155b962d996e4ac5f034cb17572987820f148525727aaca4cbca715725885a564a7ddc1bf1f755c8e0c39564ae431c942fa449d878e112c07e849cae3f0cb431056e5807e5b92b8ec22f0466058ab8dc0f72999577e8b486c70d26122aa43d213293a521caef57198f924d4ab8bc8590f955c563cc9430a79b0b9406d93ccad5b0b94b56533181c64cc2b6ed6dd29c5))) (q (ReplayFast.packedGroup 6 0x6042a8555981ae4e24aa3c8830faa5e42a9fc04529620dcaa6fd3ab2695531659883b328ad52e626394b587960f92a4dc45d08b64c9aa4bc2892cb55216117828904dd1d4e19b8752a8ff1e3470c520b89aa0f9252fca710866297a8dac681241652ea46fcce1236a237c6715461aada126aa23c3570a1e511aa1dc3f708dd45be01c916ea853062ca0ac19500ed501e27e807699c31ccc6705343808e5df2933c35729bd4896323947e9a1306049124849862a2122466c8cd1a1143161a9943aa1830f1c93350b3836a582a852c511214942a614997a8a13f01fca5a50638d1a5e92823c455292d333e3498df087e302b466740ab81560fc27ebc0f52c093dae035949a854308a41504eeb86ae501a45dc3c311752f6e0ed95c897b30ecca5c4af983764d0a529c6e10771283e64d964b1a6127b63ec87cd0a8901a60ca806889373bac24d909f13da147c86081951ed606e401b806f0f9e4934ab28fd693db27b42758f6b03723bac831818b14a527b67b5849b213e27b40f392c50936427c205849b213e283c77589ed20c6062c0dc849b213e43040cf8bd917ba0f7c1f0838f17b62f7c85485590aca45940288be10f82304442c8af908620dfa4f6c1b91dd600dc24d909f0a3e4bbc860838f032a27b4854502783c65b7a24dcf6b208e42cc26a8fd71dd600ec07890c507ee502ca8484870502409c22283c501fa563c4bb87dd086e10b424d50c5a08e42cc26a8fd71dd6012c9a593b9109a43048a8941522ee42a471a90c4a08f3f5c775846107f6538c426885722a21f543e48f6b2452411ca9f83c50501505642c96f526920a029f0c403264d4ddeaf782e0a6af1cec30d535588a60114203921323620464966527989260a028d1c0550e7e0f4c85ec6210c3607a429a9428a1771cfc9cc83d326ed411e8239536a1730d4cb3e5047a74e411a55bc001000a2ada857c0392b81429609e85472f3938e638c8e3928dd426e0af80989ecf169c9be916085030a047b3505f839a052a7e9c6312ef13b9e29b81f126ad38c602d81fc8b47186c02d92e68b3f4ce4b3b87d8850338c48578ee7006e468c85c85a3214a167c1e68fd3217a4ce43ec87cd0a8a01b482f851f0501167e2d190a5234642e471890af0b3e426c631c4d92595167e07f85a3214a468c85c8e31215e130c84d83950a3e167c82f91810396079c631509ba1360a04a3c459f81fe38c4857859f21761cb431c86f307c6340a2cfcee70b4642948d190b91c6242bc326812502563f4cb94913326c614d42cf85170a32426c9f6905e8b3f3b9c2cf859b030e0a5ca18934f0d8e025c2058280a267216c43187cd0f921f84aa345a3a34642e47738e31215e0e4c89981870316417c28f909b24f242ec32685190b464d54a1883fb02ca06cc914535589b24d5293cd1a321723b9c899818b20be147c84d803724f14d568d190b907260f2477380371c6242bc960951507ca42f485d86270ca25e62899d3552136468c85c839307924f8485e91330a824fee00b8d1906e14f869aa909b234642e428f905f0a8a1f2c8a88ee726723f4a9d2c0452ef54d5677380371c6242bcb938fd2a4f338c4857939d2641468e0dc92792346426a93ccee7006e38c48579279217a4d5485d81d326424bd43e990a509720e3c9d292ef09d64e4407f93bd89b2556a9d2d0bb0c6e3b9c0ca85571c6242bc82f819f03ce13d45ef93910c9203fa9aad279217a0f347738643274a417c9aa85450c761f3c07f924d25da42941c793b789b20f929d2d279217a190c2dc8ee7032a00dca168525071e17c485281b313d94d5693c90bd0c863b9c0ca855720be067c2a287cf249a4bb4852838f181949e677380370c625b0c852838f26aa42eca16905f03e249e29aacee7006e5b0c852838f0c62074c2d3932129b21f4c82f84b9290a4bba8f1cb372741477e2d39558a36718c40fc9278a34738c411290aea123468459692c4a11f0e549604e319fa63d9c26a8e31078e5ca485e8ee71c6a42e47b7909b211b101c843c0452b6d3dbe0ca8e41809639043e1927c9c6b0e4c9604e319dce3d9c7188407213600fc1fb804b24520d8c426885722a21f2403c82072ac938c67b380f109aa38d471896212652121c1d78451089e3b9c7b78037213601149a692632b6e0b5ca039327214a417c85d90b927f657aa7b7c04b1ede478c3e5507f878e5312719c1c72dc538be9db93529a37179c2954d19870e3346ab193bc86fb0d641e483930db64af4a8a87288503426c773846101ae538c14083c123650a0684d8051007638bc719884d10ae454442c87c906f60df4031927d014605cc1408fd322b2533419091a2999f12949de45b183a616c2666c25503f931966328ccd19a21dcc68d4ccd8eb21d9c6674c659a2e33343ae8d1898c3317c632842b18c141e683c90e90c7643c283cc6390c6e43b2836d4310125418635c86351a01406625e974c9f8b00f40374f5987f61ed276dd5f526aa18a429b85a7077e182270ec449097a03f49d24e1bacc6059a70cc617066e1d3270bc69723be14c26a3c1cb03a642026a2c8df236a339646f8d4499c333948da88df19c133963af87670eb233926a2c7731a8d237e3bc876311bd33863af875719c1237e3b78d448da7098433a84208c4b0a3cb4844dd9ee2015479740779eb2189403b907f09ba) (q (ReplayFast.packedGroup 6 0x3804102866504a6360c6be81f90c9e1b1461dc3e1187d19a6622855702ae380431386691876360c7388d4d0b4e174c45488b322a21f548bb800100dd30ee0ca804b13fa36bcbb8919c8cd337cc6a98e371b1a4a148a491608ae7055c12e8e010c4e19bc334857b0ae61944326874d189237e46f58d531be6169c6c68037250a49d43e988191926062cb03875d0ede30ea624ce010cd2193432886271916360c6c48d7d03f231246a64c8b84ba19bc70086690ca21d34326825f0c4e094c1308c8b2e923a3c6d792850f9645443e984b92ee216b499b8b2727020f1407b8c8c988b380412f825d04a6098462286511d0e378c6bc93390fb21f349428da6988b0f846224c8b83f2399c645821e99275e146de4c498b4e312428f979b1acd322e99c87d90fbe1f3492288bf250a36ac8608db50eba59b2622c25d0cde38043a6825f040a189c1298261188a3a1c6f18d791d1207e499c87df1032087c1f18c92988b31146454c499abe00f493a8fc50fa6206445f821f0eba4302622c64d04ba380412f82050c4e5dc46228d831b1235f4118822f29ce22a4408970f043e35cc19d833f1ac603cc18786ed16123532622c64d04ba19bc700874d0c4e399c10f833b188a4ce43ec87cd07c65df46244c458c4e087c19d825d0cde38043a68c451d1d399e025825d0cde1d3412f825304c2204c408924522a24ce459380792e923a3c07b839d078a4e04646ce812c0639da645ce010c4e354c645833b2ee2087c6c693e91025322e6fc8e0104ba19bc3a6825f040a5dc4622c3e32ef9055e129825f02ae068261fcc8d187e32442f4855b1915055e70081870c4e055c6c18daf250a1f4c40c97710439055e3138e012ffa165c326815707920e2c024818713fa37ac6a98d8d2ee2466c99f49fd83f20f1caff41578c4e061c3268e010b16165432894ed1cce0f8c2d3825f04ba0814130805f0cde1d34bb88187043a204c3e692450baa31140ab8c492ffe27f44ff926cafff1d5c3ad8c9c989336d49428d88988b08cc117816b188a312401a875700de36d2a76c25f04a6066a733cdeb29da399abfec57f0cd15fee2f5875714b15fe626d889d11261412bfbc33f043d5fd62d69272900f201c10d57f1827e077aa76c055078207e4aff51b584f246d2700c6490c86191c3138e011b563a0cbf897f71bd53806129825f03423804a768d4d1aa6457cbb5c8a9116645448ca87d5156e4c82a76d4ed2bae3632a76d4ed1b4e575e99f94a5a94a1f4aa76c1951cf707bc8af95d70439380671b8e011ce313ac12f825d04a609846bc84f509e6357cbfa8d669c035fe46d3933f0fa61f2c25c85ad1c0138de2758de309ea13cc6de97f51b8938068a885d50dda5fe474493810dea39c471b976b1c02563ca768e7aaff313ac27a84f32ff25fd4bfb8d94aff33644bfbc1ef23395fd60239640afe70f841b957f18c8635f2bf7d42904be097412982611af206346af56878fa648dc25c83f72d0e1762bf6c4af067202b43a7866d084d0306060953cafd712a49734b57972e2d5c2b58b94a46f00fc91b8366afcf1bac950572bae56586a60cc3710a5d304e0dc97e697670cb43a74b9997322e8c2338bb296b306ec7c7446988d2304c235846716b111a660c8c2908d22d8a6a3cd471f1e07347aa4c1398262d6abf4c3b5075e00ca600cc01034a2fc2bf3c1b51ea9591e26184bd1f3557e61d885f4a4830c749204945892a0c94b23494392aa082c01948f39286251401948c3874e57e231ec8f3118618f2bf2c1bb09355f8e2c6962aafc306dc24d57dfa98e17cabeec3b5090d5f6e09e86769dcb3b1c74e80d51dc9304e609846d18515f6616497d69e8f3d1c14041ad838606b24a3c94712b10e3602e83d10719251e4a38435129d5f5e3b680feafab251c4ac842b12955f4e7a48f6901b23e32be8c13b02cd5f3e1d78486a5d7035406d90449c670f1c2d38e329a7b40cc84e80d51eed30c635686af0f492e1e5c392eb09352e1e37b86f521b52e0e168839697032e045c18761170d30b66168d3d1a7630c469c4d0d88da11ac68657cd864e0ab2be5c6b91a6557c6af881d103a63d82be4c5fd27f15f1e4d8945311b15f1635c8c0eaf87133496557c187ee421a821c449208640a2bdfc4c30de640a2bddc40b05ad5ec620f8ceeaf530f04ac991a3081e0ecc9cc5269889a49a2bd2c4531869519e01d9467250942f602a83c121795e6636191a10d1e17babbecc81192732243b48c92aef70554a4b4837858220daaf7c6e10e9553c6226871929e212241fb95ee85cb0d4417257798c860f92babc2932bbd5d1e01c8060a82b5d1ca0a8ed6ae8f06340c58f0cae6b13f427a90d8a7574d249d5918aae530d641ab8396ae4f0a7c81954a7a0b20a7c80a51bd8cbe46f265accb5056e3362252c4a5294d5bee338866b08bd5b8e1de9756adbf197c33585309a6f19c4330840c986315846184c3586b25b7a616cc2d1a6e30bc2ad8c349a6f15a42b18d36985b15ac2af856518595b7e1e483b8acef160c90851d5a3aa20da1c2ce8500660e140578424acc703fc14f9050ac53051403b560b888e0f140258af8ab6300ecad84ee78b6618c47734805a9de20148af5605a9a6178ca1f45dd8e1a177438f9628abdf034c91753a3806e4e8c9b155c98b720f4ca1f55c1871e50b2ab6c6210c36) (ReplayFast.packedGroup 6 0xf741b944658c9a3b2c3278ed10d724244a1681db07ba06e463643d58c4e01141ab80d306fa3b1c06d8ec11ab6356476681c7288e3afc122851f29be0dc4adb92c50136025c1ea83dd1d8a13ac29385131a1a009c04080ab1822176433b88a90db611946998d230856344aa6fc51f1d963b340e3862706ae0df476383f70816537ca868ecf079a192476890910de6130c35c8aad1a661b6c393550d8a3e3b2ca7592ef071e22e476254eb89d6603475454df9d9a071c022837d1d8e136426783dd1da23b241b994d989d659aaa23cecd0c4e034c1be8ec7288e1bcc76886510c923b2ca6c8ecea88f00f476681c7008a5fcc766862709d653aa232c35309861194768967d0c923b3a686cecb1d8a1bcc76886491d9e579c29b8d0ca32351441b34d7b87960f247648ec51d52537c9a4437d9d5235ec75f803d09aa356c6ac81cb23223b34a238ec32c7601bcb10848d28161f2c38f87251d922164a358ecb06fa4d24762544789aa4d3420391b10a425884994844f288d46467548d7b1d7e00f499087cb10b24644761908d254a3b149a48ec8a32335ec3db8ebe9af713546ad8d592aa63b049558ec3007e073cb728ecd1af63aa4990963b0fa61234994950709721bb490591df1d9e2384aae8ecb07263b126bdd6e51d9a554c76081cf1ab2356c26a92ab1d8600fc313950d091a502c24386ed1d9211148c88ecf0c8e35ec765550d8c4e5b9476695531d82073c6ac8d5b09aa4aac761803f2a1a5c0c3768d7b1d96191c76785a724e935ee2798d7aaa1b1114226847b1d92464476786490c8e3b447658b2d0dea1304be551918c4e0d442d383c31062543425c86f523223b443288ecaadcb554c76081cf1ab2356c26a92ab1d8600fc754806f0f964544b1d848d090e1c7c98296e511de3b3c8528ec4a5574d348d883752555554e6ad8d59305a3b34c03824509aa554c31386370c7218b47658ed11d9e4a1c38e83490f56428c20491c9061d554e6ad8d59305a3b3426a85ad2e565c0c246925b088a101c7648ec306a200fcaa99837ae223aa2b95cd5b1ab260b476686ed0e222c24b9588b31d861f54c1ac03f2641522e392948aacdf04ccb37572ba69a601c9b2561b88a21b6c245548bac36522cb955833848a5bf4c1157db8e1e1c849e4852508065f6cc115763b0664d942019762b06709140b29815056560c66968d2f0ede3352b19c4d72c654f66a37864b27b160be1a49360a7b34f64a7c4ce987ee33a2006d1510b4e20bc0069176a33f07bc8cf582d8e4a2f6c1d99702ab674c14ad9582b8d661ac41c35829889e1144a5885eeb04f19341e4839307c905fe0d9817e98f3151cb3a43ffa60a0ffc95c943e98b71c6c32585f698b331e462d875718b131e63b1875d18e9317663c8c5d0ede31dab9bd73701295726a6995c8817f02fc4175825b036076cafc582383b65e7a9abc3b106ba0d6c1d3851d0aee4d5c33b58218d321032c0fc7070e264a82c0ecc1b147d606e38787212541606632185f2a903111c3799480b02f062c01c96aca5131b6c944581584c609540d05469807e1c94b0d85ef036651a2addc5ad03764c62255c4ab2b75604e0ba8603119548fe18e923f02021fec41d5811888e0f0ca80580f8b72190cbcc5653889a594a9f9c3f727e518a62d38628b01b074c8b088a9116645443ea917700024c82c05c7330c4153662d394d8ac5307340c59628b0131b4492058078102010c07a82450802026ac02c3cb08aa0ee2991c64d0a2a4c8c2f9548b8766522ca4f54f1899253c2aaec03f2ab9600e318819529d16006647964b1a095ffe02595b0affb07bc94d577da43e514c9c457778d7230e2bbac05d0a960e2abb8c6430c41230629b81f1118122e629b81f111715d6e01d8abb06c55576a2b955cae935ddc85956ad809655943eb9176acdb011489d566b888e4e4437984bf29ff53fc45756298c5a53a2a28d45110a918a631494d8aaef56dcaa5c017071154be1a896aca9db0e541b953eb83725e2ca0853e9807e035c2249540a6471c3c33b52a787a6190495352dd80ce10cc2b7519b844e0c648ae8e80a2a71e14a8b4fc585261b12744c32d25cd3a1e12280432cd53a0634382cf047539c699196269ccf1a4c7ed4e3788ae12c2700c30723b936f63c582fb069902be057957685eb0bd496e4d79800a01ca6b9c1b72a5d358e1d184bd2a95357e260975a9a8b169cb714ce989d648da649c47f0819323623e840c90df169c1e3886e991706fcb724c4983f600f40df88fa9227297c4894c45a2a62b0a61fd1512b1d30ee02581bf27d64612600d0c510b52aa6554886497df33846a28ce882af30043268bef02ae06e46d34c0182ae30ec6004bef82ae06e45f74c3b83a65dd25f7cbef180336ac0dd815697df155c61d86431b5e07c46c8864f1b6a094c33286c504ba19bc3a681570366097c0ff8231045e06846a68165032a179c6008bed0eae2fba61dc1b502ad2fc60e38d9496531574b14480596524a12231c463217119a699294a12e1d15ce27a880482af15cc622855702ae097c12e8e01040a19bc33282530cd230ec6f58d530c9e06543a686c51bf25dc45f88c3f17da0f743b08be8987719a42b98c450aae097c12e8e01040a189c332825304c231240ca804b13fa5d2432786c52ee230ea624c6690ae631142ab825f04ba))))) (q (q (q (ReplayFast.packedGroup 6 0x28491f4101865a1e4c8fd8d3b23e60d3408086e30dc219b409181290236096409786152cf60f6c25983b906b24a4230ac6e10dc618541dc877f805e007c04943218c86078a080c32d0f2634ec8fd81230252046c945834d04e204bcb0a833b0e9e38643a6848f2a6218440808b1b15da13ac2f491e524b60c843fd8d2b196e2eb45e98d3f08d61dfc34380bd10491fee3fd883705920b0c5bd483781fe126c379876d20462f3c05e8ba08ff72ebc5ea8ca319862d023bfc2c105862eba190cc2317e630dc5788aee82030cb43c98d3b23f6048c8f9812902364a2c70c874d0e9e0d34138812f2c2a040419091e507c232f4655877f162e2ba45798b1e8eff10ec65d43218bf21dfc1908bbf17962f244588145113a207c9a8432182e61aa42fc87fb198e32bc58e8c7f1162089c05083208ff71fec656843b16191fee0b986a90bf2089c3fd80a10876330463e88b106430c8445047fb82e61aa42fc8b1916162434458832124be228c2548833014a2c523bfcafd17f610ec5ff4101865a1e4c69d91fb024647cc094811b251638643a685f90e9e54c4247834d04e2096409796150d5e1ccc0ab833b15ca1dfc0f185eb0bd21fec950925f095204023fdc74f25161d342f585e90bf22b9424786a30bf20404bf58af4820305cc41b831d04521aa45738aeb014209443fd8101017a2e742188b9e95eb4cb49154aeb967a2bac5998b3b15e71db416d80fe95cf2c4418e82290d52028412887fb020202f45bb843116f120de0b986a91162228cae980a1014a2c3c458889d103e0514345823e8eff0c7411486a915e61dfc5738b6117da2c0c0ba80a122ba20da573c55b19322b9c21d8b5a95e72d4457d8bf715e62f923bfc1b30c4e2bc407f8223102e2bd445a8b61184e1dfc05e846b1a452bd65778b5b15fe2fa4579c17524092bc616082c316c647945ae4aef8366189c07f876d0446204c92285d9093617ac2f48c3295cb2b945de8bbb08762bba572cae515e22bcc57a8bd095e72bcc5e68af58bd2078a579caf3169247945a68b452fad2bce16080ff0eda10ec57991e515ed2bc65e28bc117862d0c8f297d9178d2b96458889d103e2b945788bc508762f02572c68b028a08ec1608b47169610ec5724aed8e9a18443a79531091e386458d8aed17a62bd421d8bce95db2bb46118c3708762c02576cb1315da34e459c8c9f19862e9a576c31d04522bb46508bad167e05c416080bd106e02846ff915c95db15a463d8aed19330b0405e8647204931ee63d843b174131ee902817108763262589cc7b196e2dec5898cc382e2481258dcb1b199210ec6614d3b850e0bdc1a64d238d0e0b6c4124d138c3606043104d0d8a4a17c20eac03d03aa01ba63ac4e70aa20d740194c5d8b7218fc30d4c598802102496b4be18c9e17c25efd0db2e6a41a232bd33903f20f1ca56450786a25a9a0d5c1d303de5aac2d68005000206ac8a588e28a07140c32b850688cb13cca0343d5837606e40da8f5a86fb0714bf2432f98b23172099c32f1d86034c1be8ec702661194768864f0ca23b3476581c707a91196099832f1d86119476686431d9e5e047544ad587f621fa232c0d306fa3b1c37980d306fa3b1c0e381330c4e0cbc761803f24ee0f542d38ecb0c8e3b3a099c32f1d86034c1be8ec708ca3b440998ecd038e18e4379803f08d316b493a413388ca0cbc76180d306fa3b1c06d8ec108d204cc75f865583960892099c1db048a010c3878ed11ab635640dc81330be21464aec8ecb010218ec049809b1cce4cd2099c1b9007e16942dc85e11d9e608c0f8813322f111a6069837d1d8e036c7608469048a076c18983110be60d0cbaf4469865e3b0c069837d1d8e3afc0e5803f0caa203423484eb0bde16e48598ece88d30fec91b4465865e3b0c069837d1d8e036c76084d908ca3b3438d8ad51d962c2475f819f09f2072c0c6923707ee11a2584c71b048a076caee4ad58692136438d87af07f635ec1f282250b1a06cc62d446581a60df4763832f2c7a3b0a1eac63709e600fc99092370fa611b4b27432f865e034c1be8ec701b63b041ea84651d9a07845ef432f87aa034c1be8ec701b63b042328ecd038e2b5476884d91d520d24122851f1d9618dc2d681ef2ed61754376846b061e1eac64d832f23e92b567668ec70eaa1bcc2618be11d7e147c76590910d7218d469685ad16122b5426788a91b7660dc7644be19d8e3b343798045007a2f846868eca97c304fc3aa855709ea1ae431a90911a7635048de965697bf071c022837d1d8e2f8475f803d17be3b446898c751d95344e7688d0da9da13acb60939097bf2f840e3804509b22f7c7658395258253b4a758ece97bf155c75f819f0c6e06345ef4be1838e01141be8ec71ab63564122851f1d962f8463a8ed106921c2cbb1830a98eb1d5435c8635212231c25f0cecb2bba3b4484886f30d7231d2232c3d501a60df476380db1d82356c6ac84650a4a5f6c2fbc1db0bed1196022913b1d960f54069837d1d8e036c7608ebf08ca067c0c68d0d1da2424435c8be09a1b1c6c1a487ab0f5e11a4b1586930d920c3c12a91f488cb3afc26c84651da12f8631d818d033e30e2232c04522763b2c754863b031a467a1eac04501a60df476380db1d820f54326864f1d963b4484884c30d72119475f819f039606345f08c270bd2) (ReplayFast.packedGroup 6 0x296c3af8a54978b2f0c52c876b14a92f0e3bc877315bd2f063bc8aae977f0f040d54bbd8762606cc0c4bbb8f9650425d7ca73175b10bc5304ba7922a10ec5394ba193ca0f844f94973806e25ca2b0c55f0ac2269a5cfc1790aa92e7634d816896f7085c1098a6f0b22268a5a5ca1f12822ddc160977b14092d2650282c3143d0afe5a489bb057e28125a4c2b9056e26ca163cb31136628641638a0296632cc44db82d914712cc615f82c313a9282610a89ba92134fe49e548eb832a5ab2123ca5914320adc51c422b966208ac1ab8031003e0d6412388eb14ba2e4c1cb943118361634504899302d22d2454148eb86b20d5c1238b310456007c01788eb072e2d2c484843708722abca18809892130d5c018801f123e10d4495943118361634484816912022d244914b4b86ae0d64598824721aa23ac1cb83af06b60e9cacf8b4b082a569c8734b4b86ae00c400f8a93086a2a6ca188c1b0b1a282c0b48995152a2d260a29072848f2cc45bd82472e5223ae5318429086e2984b0c8914848f2dec1fd8b49174e2d2c01d82470c9a191c028822b003e00bc5ce88eb012a44740599257267d2e7606980f100da5b3488f4b4984562d247c9424796620e9c1f28b7b07f62e9c5a58031003e2e7c5d093ed030e16445ce942b0366091c58c4ba196620fec5d3803b17422e745d684eb06ca519ca41885703662c6406987c92ec12eb60288031003e167429a8167036601bc3e587cf10b2493498a837e974f08ac1ac8b4921f92e86ac8818b086e10e46134b9f96620e9c1f28b7b07f62d2c018801f2862306c2c68169173a56440c5843713312e761158b4921092dee1ab8359045629741cb8b310062007c5c98c1b286216342c98993141205a45418a87028a3d7c10a922896970d64598822b06ae00c400f8b4b14ba2e4c1cb8c1b286216344c98a0902d22a0c0a28ee0969708acb6b8b4981e223aa598c22b003e00bc092812b012908ae59880f1166213545a483b1075e0d741ab802b074e0d64b81840916f6397c86a8efd1cc200dc7eb92f1254203fc87886d9045607640398b4b0f965a2c8734b7b86b20fdc5a4803f06c6215c3e487d5166210241d7970306ba0d5c5ce872516f614c491481b303a64434bb08f24973b03fc1158b1900e52dee0188725007e01bc0d981d303965e7c84a4b3196920fdc1ab801f06b600bc20686990d422e74a3a8b31007e0d8c42b87d5025201bc0d9831316312cc61d78357005e0d6486a90df1662035c81c80cb274e04645bd4b9d86ae0d6406980ef173a437c86a8b3186ae3bf401b83af074e5df487384cf1fd22cc49d84b9d81fe00fc1b188570faa5d725a4c357003e0d6c01783591efa3e24753805100762e745a4840d1f2651d4a7180b326252d261ab8f7d1d4e00ec1ac8f891b6e36d41fb83b1075e0d7401583a709aa5c0c2048fd725e21ca436c8363109a21645a494bc973b03c406983571efa3a9c01d83591f120fdc1ad840d1f260224071869329c63d34426844910b2550479e9593086210bc4954b9394fe2a2c5c2c35b06b210ec21789192b3e29ea5bdc35706b243541ad841f21ce105425e8a9296f30fec9f448eb875e587a115c2b5075e0d5c017835901aa036c5bc8b7b019603dc11590df21fa01541e0803f039e23ac037422b805e0ebc06a80db16f6033c11583572e06135436f848707ee1a6495095711cc12dee1d883af06ba0d5c01583a72072381c8258e05007e5c0c26a848707ee10249a592f110ae5afc82a4b79875e00bc7ff8fb909aa51ea5bbc941143e0b2452c415d82a205740194b6397260adc1678b8496b703d4c194b5180d6114c9964b4d8cc65d3a5a5c4c71693580c9168e3681cb03940849530968f16e41e69770968314646d48da70a22148c5a09305168e4acc28c8da71b522d045a385110a464c1438695d90802458a5a3c4d516812d16242808f09112d0628c8b411e6d2d0e04b96a901252d0629285191eee3e341fd84eb06c2215c3e4884d22a221544068ea10076012cab29353030e02cc4718b3f1ed22d041e28f9496834e9c7a481ef036e4a3a59fc043048a076c077927a967b012c9dc4b3b8372502259cc195269d12fe22384bf10fd2cce223887e96430f3458fcd1323ae186a58ec79b1f892c5e22b95d8962b2c5458b8c6f0ebe31b258dc1ef1fcd2c660e780fe962f1d943bb8c76962b31c4639876118d52c4e6298bd70432313a588c33f2b592c3e131855100b52c3604c97372c4d2bf61848afc96170f142238af8960b487cb8c8862960718b40e989fd03f20004b5b4b0187224e2a44fd6f72701093e26d889f10da093c4654aff8db21a3c3c2872895fb120c9d04afb8d2214a257bcb05086e10ec6344af593f61dbc4fb47878f0e080a579c1c725aa4c82578d54f10cd11de1b4869d08ee2bbe1f6840c95db1a2c0ba97c895d7207c11f4ae98bda4c2a573c3052ef52b960a0896e92ab1a44854453b84f6136c0b981450d1608ec40e88231136225c458853b0a0208342d383bf04264c7ca5085d4921b113424448a38fde5932080c32d0f2604a40808e8909521b8c3a6812f07c2191c8d28b2082031e4c080832d1a760bf43bf812907b62094529951a906f02f491f4825804e0064049427784ee1ce23bfc1290efd185605e86148ff724c449c814512a91b8614986c68c2b)) (q (ReplayFast.packedGroup 6 0x255419f89ba85db0aa454295f905da39fc63e42ed8456119c1ab819d161e57e41ae835b193e0a241898a55140a26ec3ab876d05b2296c523909d061a474c8e484a30d3a0bb2189c357067e2f6c84e812506252c3e1ab89a914b20a5c144833f15be42743bd8bd706252a16154819d04e2060423385c3045617a454282970512308c5878adf14b22b1450c8681067e136c3124b0f833a0aa42f48a85052e08ac5878bdb14aa30de3b68a4697b71dbc3ba8aae961f08ac154819d0bd22a1414b828908ce2c3c1ae835706b60cfc37b8a55140a43643ab82db0586296c4a08a1f08fe1a8c8e44b0f855217a4542846706ae42740ed819e950b0674138818108ce170c115899f193e262c4d4899d118e0cfc26d86831306189627f88990f7a08f2154c19d04560a4c14789a7055226a43ab89ab02020674147828708ce00c400f897f02c606d403b42a98bd625544bf419d8302119c1ab8e4f1ca608ac0ce981b213a0cfc15485eb12aa25fc4dd89cb18fe18948fd90eb135e180c4eb495588ce0d5c7278e5330360cbe0db909c855308ac23383571c9e394cc0d909d067e0e9c1ae83b100564fd490382a914a229543198bc70eee43ac36c8a47161e1d3c9d084a305db29042158a428553119c1ab909d04560ec41d783a7005e5a441a6861f06560c9c87580d10c665c9c518419d830208ac1d882a9186e17cc2f78bd5178a0bb4131819d11850bb600f802f1a76049c66442a992aa190c23383571c9e394c1158a85033e0aa4634833f213a076cc128f7718e606e419742a988ce46a41ab8e4f1ca60ec41d7835b03b660945ed8f772bb2436437582a905da40cc0dc80d7126531a61158a5b14b21d5c9258a54950b2c6c233835721d62a14233835706b2433c01791fb2cf654a47778f7721b240cc7f180d727a12c6e19b92be950b0d5c634822b2496328a4aac467045626a458d8c9f13161b14542865f28fe255258dc46704562c6c4aa861713561d6c64cc12f133125561ab895513012c6e0c088c304562c6c4d5874d2cf6197c26786c519812c6e11587572496269a461c99f06ae0ca419689811356230c3018b1a963b1dac4d3418186ba0d64908855103022604233835712ab07bc7f1446786ba0d642ab84671932255466385eb1af6356458e856914d648444c74d7b86ba0d6456689d30a9a484430989a7040e27da58ecc99198e179c2f5815708ce155c1d8835d0062007c01583a706b235642b48b1d0d5e1b649fa981b23ba05ac6bd8dff8c2215326bdc19f133d2c760ab822b1af61d8c3b08d5b163a36ee1ae83590d621544c0d8db784ae469a6bdc35d06b22b4490889aa9ab70d741ac8a4d2422262a6acc5e702ae08ac1ae835915721ac42a685510c22606c12b826315920d343b18a4a998f0d642ab835d08ce32644aa8cc70c861532663c22b159a2b3c3b68a6b163b0f7455249558aae0d741ac89550aa2095c9254a8593521d744d549558aae231c3568c9902ae119c1ab8031003e284c4aa85eb0bce4744347981b02ce272c4cf8b1d0282331c52649558aae119c1158acf12aa2b443ae91a5149925562338acf1932155c1d88a85149a255408085f4950b08ac1ad83590eea2a9460b8b2d124a2a142168a971a7f128c20f4c99845618ec64c4d39959a159455c4b0f87620d741d38359161d332609680929933155c233835d06b22b2c2a88257186e3262637c12f17a906760ac819c8ac315846378ad688cf119c2ab83b12f323322695c5590aba268a664c467193308ac64c8cc89a470a5c61b4cc98c762b5a64cc6b90455158e35786d92541119e64c84670aae158cafc91d107c231da65eca550ab6292a2b1cc99045617ac2b186b5197a0f7463b4cc384e63a0263fc62523f6230a2b1c56303b617ac2338c990456190c63f833f1986598463b4cc39986598456f4cc387ba08acb308aaf14aa1d6c8fd8ae0997b156c551876d1589158e2ab819f08cf32642ab8031003e32f42f58cc30aba158c56088c7165a05a42ae8a8314ce2b141d7835707ba2a8c242818d08ce41a2661c3e1131d32f664c81570aae0d5c018801f2bf2059c65e8cc3133a156c4d386ad118e481cc0d89830526051c4c58cc785964162661c5570aba158c56092070526084c5254cbd939215744bf4c998bd232642ab8c7d0bce08ac1f083e3197a26a4660c9a70eda266265ec56314e532663218c9899775e847b081c91ea132de5398a770eae29e264cce7f0bce17a41158ca103723262657c35706b2391429b8e5c995707c458d4ca395ea2782650c9d513a626fc3b683dd1389327e61989a899330d5c1ac8f710a6e3dea63fc35706b2425c29b90a098fb0d741ab8031003e54d463dc6910a5d31de533855b14e531ce018801f118e31c673f816298df158c4d14c6983f63f8a4fdc9f313ee1dac4fd4c378762481c36286910bdd308e6118ace9867262c3b789a698472b343b78a4c97ff28fc539876f14ed2fde11591dd2c4e2fce36c8bc697db268c0a28a1497cb0ec41ad85f1179a1b649064bc5978a2b6456b876f14a12f565ea8aaf15661dac5554bd7824a2aca5eacbd515b21ddc56f4bd58ee21db456b4bd38db22f465e38adb0ec62b5a5e7ca0d0ed2286a5e6c9d7139e1d7c4e94bc7978e1d9c3bc8ae097972f2c3b3877315c52f2e56d875d15b12f262c68a6e978f) (q (ReplayFast.packedGroup 6 0x257c4bc9205125d269e3ba877b15bd23a611580bf041a060419d88e9134e328c5e283370c2e1d4426789f797b62b7c3bd8ab293bb0ec41ae83570be617bc0ed8c7a934f305c4638b2d1303007c017809891d308ac05f82190426060400f802f033a160c4638b2d1187305c04c418188ce08ac1ab81811ca6393cc0d81ff867e42720c0c0bf04560d5c0c088c3045e1a6c0ff88e925421b64109833b178e06744e985eb15ad06763b1819d13ad23a619f8e2c83ff08bc19d8187074e0c14c0d86b104ce09ac3578c5d042607fc97048c3817e061c0cb88c30be30d5c2f8981b1ad6062c70848c3817e061c0cb8357051e0cfc115462588562a4a2f8cd6703163832147cee3031641620cbc031003e14640b440bf851e02fc0c0c68f0d5a0ec41ae8357003e0d6c01583a7005e45a4a18924304a64fd4b2e40bf91860a3c0cb818108ce170c11583b106ba0d5c1ad835911d202fca91913f066e17c42ce95170c462b9c312877b0ef22aac2518a990856162c543462595822b3451a8a1709b609cc15b868b0c4902fe1158181118623a405f8bc7130227744d3859714e527763b189ab0b2e29e24c0c3b10be2067456b48e991860a3c05f822b0bce2f441478181032e0d6c35783370db2483412f81fc91870a3c0cb80bf030208ac1d8835706b6262c47488c31376260435795230db217c428c920d036a38324c0cbc714a225562cb8a3e91d302fc4c5828f045617ac52888e905522f1a474c0bf051e262c2f58a51032e08ac19b951711d20aa452a48e986ae0d6c3bb8a470946290c2158a410b171a64646428f817e0604115858b051d160e570875d15bd0a3e05f81810456262c4d48c9f0ee6268c2c9898e832f02fc0c0822b06ae065c4c58981051e26a43b98582851f02fc0cb898b13020a3c10889a2851f08ac0c080bf032e262c47486ad06ae00c400f81570bd6179ca9a981b12fe39c414782cb130523a64c0898b06ae269c3bc8583934618fc655420994aa2f1c52d97fb14a106763b7876315c617ac56d4197817e06041158197041227842c1819d1945160e11588e913fe1abc1d883a7303609740ab820313e6187c3bc858313ed23a63b3876313e616544fb4209832e02fc0c0822b07620d5c1d388e912aa08243568595303618840f88e5a92ab0d5c357981b03de3712104c35d06ae0d645e3820914a2296c0ab863f2436606c52686031cb908265e389550ec62b5c2f5820913a5255656d85eb0412275a49bc339040523a60c0835711d232aa480c22b17b61dbc3ae94e515c1201e1158a5914aa1d5c3b68a5b29ca291a2c5c19d05d72f142cb8bfe833b0ec42ca858f0bdd065e1158181017e065c0ce42a9852e45a2147c1b520b106761d78357005e077465d88c30b1626ec4e994970ef61d8c3bc89c513ae4a2c8a289b701a20afca538fcd233e3d820cbc0bf0302119c2e1822b07620d741ab8359027e14640cb819d251619348b98b470bde06ccbbd855505520a3a0cec181017e119c115819d0a3204fc2e183b1074e19342f8977b05d62814525828f0a06160c2c2889914aa54543de81251696507a175c3b10a3217c4bbd81b3003e0e9c01782eb0c3e1614a8a81250256024a175c35705530cfc8508ee31f9a18cca74428f94a228144f08a4b15da29320cec519076217bc2cb859517fd02fe0c0822b07620ebc1ad819d051e0aa405f834d04ce097419683270dd648342f785970b2a32da05fc181033a0aa42c581b3067608ac1d78357069e00bc1ac81db05fa0bac067880720ce405490788e920e218cc0f885b3077e086c4ee8937017e2042474c3b1074e18fc30f85790bdd201e0c0819d055208ac1d888070c7e17bc2c78c6e900f0d0c2c581b306760ec41ab92bf1956201c31385ef0b1e27ea403c8071ef6467c7f34807a16607c4403458b876217cc2c595f885530674147818104560d5c018801f05520d3418082fb05fe23a431381570c7e179cc0d816b1cba3844a6a8d9691d3230c39283b106ae007c2f8851911d25e3cc0d48e986ae1abc70881b51799230e1d885950b1e17c2154c28f04ce0974131981b0c9a0aa4bbd8787805e007c382c1290627048c04942ed824e024a154c3b10be214640cd419d83020d741ab8031003e0d640ce82a905da055c31f85eb0bce25fc4ce816723fa260c0a38e1130360d34131855511850bb617689ab033a08ac4d1875f2cb2269a176c2a9033a0d5c00f86af065a0d34c0d82ff2e3a38340da897e855306740c0822b04aa0a4c4d382a913461d7c3bb89ab1332133ca8b42a98c7e1e1c4d58761193106760c0822b1352067431f82a9134e1d5c3b689ab13320cb43a6875129ca1b34372848f0946258c4c38995014a0bb4148843312010bb6196834d024e0ad441b893085530604115819d1352119c2e183b10af6161c149899f0bea267426d868309fe225c47482a911860d32154c293056a0bf41758931130e1b44382846d101e264a0cec9a913461dc464c418184560674154818106260cec149828f05da2c744d4431384562f1469189a313161dcc4d44181855206740c0846706ae393c729822b07620d7400f802b074e00bc9fa981b213a0cfc176863321d6186c36c91dd27420c4c4c5829501310c4e00f802f05220262176c9a3051e2942154c46706ae393c729822b05520bb4c0d85eb213a) (ReplayFast.packedGroup 6 0x8ac1ae835b0d5a22644a8877d0ed2255c4b0894d82ae582457f48998302250441690c311fe11f44a483af06b60d64aef8259252210b44a6482d84560ebc00f802f12be122c3b7895b1cce41b23dec42d1531060609781808eff2b5c56d875715b106060918180851f1d8456b4181851e007c017812901260a1c8fb9431051e060405f822b06ae078caf88b14851f06043de81230efe060405f835705f60a3c1cfc1bb073d0a3e1159431051d1ef617b82fd05fe1b86115801f005e024c04d812d1cce2f5231fc031003e1a5c5ce4615ab02026a190d75306410ca6194971e8a07051c83744678b922722147c9d513a61dac4e7420987c60a0a0c0c209017e0a3c0f180310302161c00f8595238908260c0828f0b2602fc10489be851f02fc1ab95a502ae08ac147850308ce0824097861484130d5c104461586860d1c05f822b06ba007c1ad802f13a627143b0876d13ae275435786d91b7a582439385f18d32026a281c28f017e0d5caf889d3025204bc482843b13890a3e05f81e305ee0bf417f8343030208ac1d78357003e0d6c01786472e060a3c141874d0cbe5e32233c2fd0602049c0dd89d313aa1db44e2432f894e474a190cf79037e41ba176c35d06b237fa0c0c35d06b206041768db70aa202fc1ab907906422b2c0918957005e0ebc08d80cb235234f46958561157a1a447e243218642194a176c181017e0d5c17683e12be226fa176c181017e0d5c83c95f1139d0a4655e85cf15b1060600f802f024604a40979255017e0602104c1bb2b49060600f822b005e024c17d88c7048a2f541ea8ca0817f060417683290522119c10480bf065e36dc0fe432f86ae393c7298bbd03b650a477b42ed88ce02fc0c0820905220d5c72783b106ba0e9c1ac86430c3e3bdc6dd8551285217cc0ed8db685230824233822b06ae43ac31982011fc607e45d0428385060a4455a875715650a463b0876d15c50a0e56f8ae10eb62aba138c96d12a2289c30a891e841319340c083b1041217bc28a86e1076208242f785150a320604141822b17aa0a44126812d04e10a461d885f305fa0bdc1158bd5051f007c0178cc885070604148828704e308ac5ea801f005e0bb2104c0bf030e08ac1ab820912f20a0c138825b04a6606c65d8be484e306048fe80bf06ae0a3c4e78a15040e05044f98e0d1c2209c2147c22b042a274c3bb812f13890a0e10480bf030e25e40c082930506085410789af0be25a42141c18105261ab48fe80bf06ae273c50a8207028227cc7068271b0365a42104c1812cb2060417f8db7017e061c2f684670b8608ac1ae83a706b21674104855529c20ca4b488d3b04e20a0c1478ac9157a1d7c560428f828a1a2c28188990f7a08fa141ca15142e1d7c50d4209817e061c2f694fb03020bfc1d8835d003e00ac1d3802f065a1b6469d834d04a60a449fa93a1013106060c080bf030e08ac1ab828f065e2bb458782090d5e0a0c5288bc5041e18ccc0d85ed13c25a8472d4283817e06045878a5505061a94115832f04122bb423385c30bd617a431f8a591496201c3b6867b12ce291c5e486131c32592c52686e5094605cc26d8a1f148613fc114882c97930d5c65589e0961f2bb40c08b0f163b164c51f4b0f851e0cbc0ed80bf0be20604576822b076220dc2f74aed851e0cbc0ed8181017e119c11583571ca6393c03b981b15da28140a28a4b0bd227745e24aed8302119c1ab8e4f051e394cc0d8a59065e3ddc11583af005e231c177830314aa2504067876d2066291c06b84d521b10cbe1478181017e061c233822b06ae26ec10a8a5102ae0cbc729981b2bf2296463e8a84865f26ec10a8a5102ae061c4bc8215036a0d5c708981b067a57e2147c181017e061c1ab828f13760cbc65d89798062007c815432f83020a3c4dd846706ae0cba147c28f03b920b618e8897014a20b2147c18112f22964576822b0762057c2f7828f150b29543b683e3148d0a3e57688c715da057c4bc828e8c270d741ac8613227925e65768181017e119c2e1822b06ba0d642f685eb149629441078633150a278409f85031122226c4588a4d227e25e2576c0bf030e00c400f91e9017e061c11583b10062007c0ee8169032e17a4bcc8bc4950b08ac1d8835d00560e9c1179627178a2f1c2f68bf70d5e4fda4fdc0bd204125e6a18820891d35d440a08143142120de51f819d0b1a2f1220dc58d14ed0cf60ce833c851f0ec432685ee833b16242c38bfe830323a405f821904260604115828f179606742c18593083514ee29d8ae30ed22aca29dc7750eba2ad220dca770eba29e2147c8e9017e08640c0833b04560ec414785ef067b2f245e2428f8e6623a405f821904560cfc0c084670c7e20dc2bd8587051e1dd45678ac50a7650c450c428f830223a405f863f106e08ac19f833b067a2acc08e828e867b23a405f81810c7e20dc2c3857b04560cf4106827b08ce170c1ad835912f227ac5528aa31c321aa40b9868309b61b3437284ff144e2244114889b10521efc9ad809f08364a445494979830223a405f863f106e08ac19f833b29ca0a3ea188187032e0ebc1ab802f024a032c1479143061d20de115833f041a0cec1ae8359194644fc70c964b18461b34372848f02e6269c4bc8bdb0ede24042518a3512ea2a6c09280a5106e256a4bccadf14722acc092811d0256)))) (q (q (ReplayFast.packedGroup 6 0x25224a6c77306ae28541678949828a03d482c45a1828608ac3b98ba1028608ac3ba966113320f744c7457d828608fc3fd80bf045615f41ae835709021684b5d883795461dec56045a186ba0d6c356894915461df43b48abd129a2b222bec143045615f456287730eea226455e457d84560d5c05f852d0302050c4a48bc30679050e0c080bf04560d741ab857d028614c42968697106d050e11f87fb0302292c0a1895f14b212042418a47148216844c5920115f516860c08a4b12be296405f8357028656940ab857d047e1fec1ae835b150a0c242d0960911d23842542c1810ff608fc4af8a59090629042408a4715f60d5c2be818112be29643fd823f0902291c5428a05028a416405f868f0e521b7c50f81e7057d2a160c080bf04561a6cb13872914aa1b643b08a5a92bf02fc1ab81432b4a06042e789bb0afa0c7a0a1c57d047e1fec0c080bf04560d5c5288a8514b22f142e4906f163a262c0a28143140a257c4dd4b1d83026072542c35d06ae0d6c2408a470eca1ddc52d8a550d5e2bfcb0483091caa2fc44dd457d8ff600c400f8a850afa2c745c38307061205aa58ec7fb00622a1400f857d1c360ad40c08a4b017e0d5cad285a1140a1a2c5ce8a5511872f4460f45a1860e0c0c52c85cf137515f60c08a85149602fc1158357163a29643418b872b4a1bd42e789bb118629543b68a47173a05544c58569213a1684526857d147d168629a83dd0b412e76525813f06ba00c400f8359140a05a4a0f921b1046293444b855b09b61412461cb1d170e2a1411f83af0062007c46184850d2650c491d816891870604542823f0ff6007c017847f173a231c4614b9d8062007c5e996f2970f0604542822b178a2e1ca188bc8970f00c400f9634963b2a1411f87fb030202fc11584810906291c5208b1d14a21d943bb8a5b15fe295258ec1810062007c58e843514aa4744b864b1d83022c7457dc43514a92a1611f87fb030202fc115835d06ae2bec54284810d2e1ca452385290db2296c3b2876114a2161c52a4a85830202fc115835d06ae2e1c5e2869115092e1e0c080bf045620dc52c83572b4a1bd41ae909d0a521a4435c8a5495f708fc3fd8181017e08ac1d7835d06ae2bec1848b87106e46bc5e68484970f060405f822b06ae294441b907895f7060405f895513752a1641b852892ab0d5c1cf423f8ff6060405f822b06ae00c400f823f12aa2964396830706122a140b1816b0d2e478473f872717e62942542c18112aa296405f872d061226ec1838a0506ae385c52581470a0525560c080bf04560d5c54289550a5a292c5ef86f32b4a43a452885590ace356a4aac357045602fc5428b9d170e06044aa894914962f4c4c5814502862bea5e9c599147d25561ab822b017e2a145ce8b870dda06045e28955030208ac05f83570dda2f14ad28c3317a620dc5254bd38b9e051457dc9bb06062812542cafb04561bb40c08a8517892f361ee8a3e95f70d5c11580bf170e0d745e68bd115f608ac05f8357179a2e1c018801f2cc2386a5e8c031003e161c2ca8e1a979b1bb4a18818114a202fc1ab9079179308ac018801f106e28fc5dec59902d108fe3fd8357045602fc11f80ef170d2e8658789a2973b41bc3799068961f306c5374b0d86b60d6469f489987c62a8a11fc7fb030202fc11583570062007c11f8b0d0e5a0c1c1848899161e05ac34b91e117a61c9a587c0bf0e5a0c2411583570642274c3bd8779138a0f8c4e7450386ae140a44ccb0d0ff602fc396830900620c1c11f822b06ae007c0b18e17161e084c018801f02c60d5c4c1889913392c3e4e9897f0ec61de44eb89cf2a464b7a586c23f134f08ac4d38ab304562bb60c08961978a0f745ff48ff8d3e14c218fc0bf03c108fe3fd831f11fe106c11f895f8606589a11fc41b143209cc4af8a19017e2524562868b04560d5c4d4814520de258414c924b14ee08fc2c98581103a2b64567889b0c5622c24b0c35706b625844bcc6930819258600f802f161925261ae83571291106e05f835d06ae2584348841b0a512586018801f286205a44afcc1b14ed23fe18f8031003e275447f895f02d6059c4638595042e2b624afc031003e39fca18816291ff0c7c4ea80bf11fd2526348853091ff0d5c1904899828e140e0dd906e863f1fec05f822b06ae00c400f872d0d1e1c9c36f8307061222644a4816b0a060c7c19089c8863f1d9c183831f141a0f8c50a431f8ece0c1c1848031003e1a3c4a4816b056a0d5c139868b11fe06ec4e789b7240225fc4749069047616b440e85d5244222bc18f918d2a9923fe1ab95a520de051c4e745038ff602fc3968307061200c400f868f129205ac39386d906ae275c50d88ff1592172c281494986ba0d5c29485310b1e560a47fc68f017e1c9c36c87fb0e5a0c244eb803106ae007c56d95a5240254d4ba948998d1e02fc393872d06121b64115877d0ed2275c56d9201042626aa3fdc181017e08ac4a0889911fe256c3fd87750ed2257c4b0868f0db21c9a3fdc8ff12b61feca1889388ff7254400f802f046e024c47f895b113206044a080bf04560d5c018801f182e430c7ed895f0d221dcc4ab95a50b2a1bcc0b487fb20d123fe0c0894104561dec3bc895107c6255a44cc181128208ac416889912b61dec4a8847d129210e409588fe913306044a0882d017e) (q (ReplayFast.packedGroup 6 0x1df4559419d8ee61dd45554181a86202fe0c0822b017e067424140bf83fe03b406982f10b2e060405f822b06ba0d5c1ac8a55143e1a94114823f178a29645bb95a505da19ec37786f30eda308c523872912ce201c19c97ed094e17e430b8a430e9e328c32f81750a52292c65e84db1196433c870889d0832232211fc181067a29520ffc181045608fc52a8a5b0eae29640ff8333030208fc0ff8a550456296c3ab8a590cde03b4069801f005e57ca0ffc22b030208fc52a8a5b0eae07fc52c423f845606045e380ed05e2165c1ab8583047e1d8c51d8adb0576055c175831f0d72427218fc35d06ae0d6cb04958d0d62394c564855b15a10bae0ff8332847f08ac2c181810cde03b405f85f105d608fc18f42eb81da034c00f802f05d517c607680d3017e007c01782eb0e590bc607680d3030202fc115801f005e17c4337861505e2160a30ac22b030217c433780ed01a602fc00f802f14aa296c3ab8a5905e31b7c17886148cdf19bc97445f1830208ac1ae835b23921fbc2f889f714aa30dc52c45f181da034c05f801f005e0bc42f847ef81da034c06791428b2f03b40698181045606742cb8a5514b21d5c3b68a5b148e033c8a180ed0302165c115819d14b202fc1ab8bc52b4a1bcc37786f50e52259c32388068e53287c05e87ef2481165e115819d15da27da124c35d06b6450412491c8819f0ebc01780cf065e032a2c1c5830ede1d8c571419d833a0cf619e81ff817e0bc4076818104560d5c0ff872d060a09142cb83210ec626ea0ffc22f0d36158c5e381ff14b61d84523863f87c6294223ec5ad26fa4ac20ffc22f0d36158c01780d3075e033c1ab801f0ec619bc51d847d012a165c0ff811912f5165e117869b0ac60d5c18282450642275a19ec0ed01a60604115801f005e0d6404d80930d3242fc199847d067a1dec3bc866f15561abc36c815725410cf6521842f148d0cce076831f81a6007c017809b061b1a641ab835b08190c1e77791d283ff0aec4fd419d81da034c0c0822b003e00bc52a819d03fe0bae23e809b045603b40c08a55033a11f405f82f101a6007c01782eb01290bc634d86df05e21ca2175c19d01a60ebc1ab802f019e28d415d823f204202f4154c11912e908fe1ab823e83ff0d5c1ad982103fd08fe1828245063d07fe05f822b01da060452a819d01a6007c01781ff15ae2f1c90a952a83ff02fc39680ed06ae56940ff83050376274a0ffc0d3003e00bc04d419d81a6007c017866f155e1abc36c894d02ae4a840a1c699242903b60c080bf04560d74018801f06b61fec11f8143061a0aa418380ed033a120433786af0db207fc557894d02ae58248f2930283ff08ac0c087fb047e050c18682a9060e03b40ce84810cde1b64357877b0ef22aac0ab92a10c7e165c531419d8062007c5e282eb033a05a2076c2a9061a050c11f87fb030202fc115835d06ae07fc294865f0d2e2f1419e85831c322bd41068c9f02b2274c0d28a3525160ccc07682b2867b02fc1ab822b055207fc1ae85290d2e050c3b789a683ff0c1c154830d028608fc3fd822b0062007c0b4816b067a07fc26a89f683ff1dec1ae835924220d5c2408309106e2a942ad81fe867b0c1c1868031003e05ac3fd80bf067a1a8e18481e2867b0d741ac830d003e0c1c018816924220aa45668ac109b6285c345813f028606041158bc513ee2b7c661882307ba225c63b8504860f0c1c154c30d017e00c400f82a9067a5bcc2d0c35d06ae1a442c38528867b1a8c0a1823f0ff602fc115833d09022bfc20dc95f0efa1d9c55a433d85520c340a18181017e08ac1ae83570062007ca18816908361a443b9833c855308acb308143030e0aa42d046a38d46050c11587fb12920c3420d8773030202fc1ae83570062007c70d8691067b0cf429446a3861a1fec4618143045625242d0c30d08361dcc587457d8062007c638816a861b08fc3fd830d0afa03d4b13457d861a0c1e0a1823f0ff6060405f822b060e120e5e283e313ed0c1e1158481060e1a6c8f5866e863f0c844e9430d847e1fec0c080bf04560d5c2be85a109062f14ad2830d15be173c4e980f503cd0c362d0857d09d6120c3fd823f0456050c4fb847f0d46060405f835d06b61dbc3b18a1915c6472451c82b715f60c7c1864afb86ae41640a381e713a9120e2d08143047e1fec115848109062a164a68bc1155525363be877b15ad120e11581430b421fec11f84810cde1abc241857d017e0d741ad81572c1225343bd8a17150a051c0f389d2950b19bc1ab9059056e28d4a849140929b29fc55784390856247cb0c8a928cdf19bc55a8763155d19be3bd876915c116860a1823f0ff602fc11585a109021a3c337894915fe0aa491d89990ed226aa154c7fb047e12040a1822b055225324afcadb0ed22aaa4a6c9a30efa26624a4c6ad047e0d741ad960904a645a2337c5a10d1e1fec11f84810afa13ac0a180bf04560d5c4a4866f1c1a1ca418488e892931a3c356835d06ae0d6cb0492a115fe1b7c5e7814520b20adc5138769147516862be85a1143229dc4a48c1b135125260a1823f017e0d5c0a2906f129201dc2c9821915b1252611583af0aae18d45968ad907ba12122d0c57d028608fc3fd80bf04560d5c3ba85a1129a569437a895f129228324afc0bf06ae56942be85cf07ba07844df494986ae) (ReplayFast.packedGroup 6 0x41a08cc35329b5045e0e18dac8203191ca6e40df86ba0d64b3b40cf91d226744c1814712fd027e05180df019e08ac04f8a470ee229440808299147e164c925410184561dc45288911020210dc5204101814a28fa04fc0cf0146037c0b7809f14b62c34521812b148210b448840cf81be033c093816f005e007c0968094819f037c04f83af06b60e9c1ac810104ca0974196832b064e033c1a18ab5147625ec25b8695084e286c54f82c324f1040606f8293069a007c0178101022e0bf469d81fe822f03bc04f80df02e257e408b94310621045e01781810afa0f544eb83070339040606f8117045604641d885f302020f5208cc9c50ee2273a08bc0df05260d3417e8d3b0dc10406a18857c81bf08ac08b876d013e028c0808a5b148e037c8e984a3148610cc095891081bf08ac08b876d01460404523811d0146040411581170eda291c09280a312ce287c368894116ee490405e8839107620843fa80df08da290408c8911011a281413c873882330c74114809f0146296c1158bc502322da2080c22b022e1db41d7802f0412034c097828317aa0cb4080811b025227144b680cb123e0b740ce8a2704521b4418e980904e220e42478b692cf6547430b8aa502ea27aa104c12f024625420d2c1590a590606193828705d20d3208bc09f01462954570832d022e0a1c69d834d13a60be44ad83af025e2abc244846b048a304a08bca170146295408b82db0349045e0518a55142e04bc0c0811704ee24aa0d2c12312b5045e55780a314aa027c57083af005e045c09089750196256c235819d054a28d20cec32d23e906060518a55013e2b8419683af005e207491081811256045c09089750196256cc0491f51469060605980a314aa007c0178312819f0ec41d78267064e5f9a04fc09f04561ccc06782090efd033e3af875915bd027e11580cf013e06040b781a52862089c50c868d234a5e9c2ab819d14ed089e115809f030205bc0d286850eb2033c8d297a70aae29bc0cecc1b0b0206720d2ca8f0eb22a1a0cec22b033a2b1456c8a1913522b3c13a81450bf622c4575889c833b1a9c3ac86cf142a2af44d18acb044e09d40a284db033a586454c83e70f7e2074448823b0dea14020cec3f7130106060c087590eb62aaa0c0cad90eca2aca04fc0cf0d9629dc0b8822b0eb6226406786cb04561d6c04f8a6302de297204fc22b0eb6033c353835b06b2298c8d2857b0b2a29ac4c781732862281c1138275028a060453092912c32129404f891512d2418c192915c830308ac3ad8a63085a04b448a40cf8e66028c1158a5903021d6431f40a384560cec051873303020f8c5e540a384560cec0518bff014608ac4fb833b07ba2f12051c0a30456033c0b8819c819f028c11580cf033b06741ef8a7682df007c0178e67101e069441a40cf8146033c2c98a76819f028c57180cf159e231c53b8c1b14322b14018801f135205a459440cf8af60bb2052c5931659028e115877502de0294051853b033a386432f923b0491028e05280cf02de094411f82a907ba184c53c8b0d1c32197c36686e51fb648ec4c78a5d14ce24545308a2314d609ec0b9868501461aac1f38229062a5682154c23f04561dcc1ae835917962a1c55e8b0d227e1a145378a991596306c35583e71a56136c4d19431142a089c0a28cc3103a208c3df88970dde140211fc22b0ee61a447ed817117962a1c4938b0d0f790296067816f04561dcc05282a904a20bac11f8bcb07ba29e211fc22b0ee60ec41d38359161a0cbca72823f0d9a0f7c17891d902e2187a178c5f914de263c52e8a6714c2288c308868507ce08a4b328a6a85d7306c53c823f0cbe48ec53742a984561dd4154424985d60922052c16f04561dd405282a98a760674b3082f104930aa45518171849205c2178c22b033a0bae2c98a62855313ac4cc8031003e231c1768169141a2ca4552425186ae0d6c34981a5105a1032052c3e3014905c673f858718f902960b7822b0ee62f2c4f98971161a2a6435580a502e22af473f820d134505c6115877314de306c4d1943104f605c450a8145233509262f485a0834b0d5c1ad847f12f105be11589f70676258208cc1190c22185c6118175194504660b7822b06ba0d642aa8c2302ea05cc6518b1b193d033e115876f0676007c01780d305aa09445e289f70b06033c08c809328ea02541248a35062a0aa44ba8339094e54740d242a986ae0d6c05e88a308c2103208cc0d3045609444fb8583019e0cec5e282d50ede0d6408c897505d60c6404690bf142e0aa454d822704e61ce451a86ab014a207437291d310521fdc70c848f020607cc65142eb85aa034c00f802f01362a2c124846d146a0c5405e88a284a3034c00f802f04a2399ca18809a84a3034c00f802f20d9069661182eb0d5208ac4fb858306762f141fb82d50ede02fc1ae835b08c210248e48a3504520c54154808d125609f445180bd12ea24041f886171536328c051817504a21fd407081a524510aa616a80d3003e00bc50b809304e61ce440e922130120aa2175c6a90456160c4fb833b178a1dbc1ab835b081a2cdc350951f1c32285c54d8ca3044e09cc39c831702ea207441480a512ea08fe19c943c830314ec52d8a590eb6291a076c41b14b61d9452840bf830202fc07680d3003e00bc0ffc09b1cce024a0cec19d15b2))) (q (ReplayFast.packedGroup 6 0xf84147455f8456125601283e1092914a61ae83570b1a14a22acc2310dbe0c6a197c697065d14ee50a85fd1365125e09f831323fa033a24ad65901d912062248af8865f0d741ab866e86371ab434792a0857f0afc50f861314050c4e1ae83572d750b3616689390576280a166c2cd056e24f2181cbed15790bae1d783a70e7a12c2169c999132a124c4b142cb95b2296410c89a8844f0b2c52c822714090b2e1698a1905962752169c2d307e10ba610c8a0885b324c44a0821912ad0b56107821913c10ae610789ae854b07e401f9464851f0a3c570853b15b50a5e2f887ad04550a561448ab505d225ea144c28912da12444b54289892a125c549427f888e4de213dc3af074e0c64258427788da267211ec35d06b61852113c23705b20fc206fd4cf235656fa04fc30303c5021e34b8562804b08f40ab809f01be0094043878d0afa028a043c0df010e298a012ca3f14c629e4012808794e62e9c5318359086a297485f8bac804b1da41158031003e0094017879714ee089c16a82cf11e6281c0438915011e10dc52e42278ed208ac3cb8a77044e23d48ed88f1117a1b3c3818a5d2a4209ec13e898f122a1654b094227a81e089c247849112d20c4c530409f81be0e9c04f827702520f940ab85970ac509de04f80df14c629e411e879d04561d84b2c8a72847b037c1d383e4813f29dc04f80df047a0e9c3c983e4847b29dc04f80df14c60c645d783a70f420f9206fc3e30d2a037c5398277047a09fc1428a3f0252245211ec6ab14e629bc53c875f04560a941ae835b06761e9c33f88d511ae226c40f823d056a0a2451182310dbe0a54503869b0cee099c46242958512288c36f82b514f20ec4018801f004a0e9c01782cd059623cc4df84810c462ba431089e514ce0cbcc098a6a85130adc15c8a0715ce26fa11ec217137e2b9c5038681047909de1f18a6f0d2a037c53982a50d961d543c4879514ee28fc33d827f0d7a235c40f829705120a545038915059e09da152c35d06b2155c2af921114d50a5e1f18a6f0d2a037c53986cb0f2a28fc17582a5052e229a152c69501be29cc1f18a6f0d961e5451f82a5063614640cd829782ee0a5a18dc3e314de037c53986cb0f1229dc3ca8a3f0cf609fc3aa85570d7a235c40f82a50636085c4df431b8946549450342eb81be29cc1f18a6f0d2a1b2c3ca8a3f04fe1e243aa831b14ba156415280df14e60f8c53786cb0f1229dc33d8795147e09fc3aa85570d7a235c45e835d06b61a748e48a230da20af43808b7b0b8626fc25182ea8ab329dc33d8a6f07620d741ab8359242229ac2af86bd11aa237444d88970ab2299c34e91af0a5e05642f9455986b20d749088a6b0b921cdc89b89e5027e5a4a18dc915087229ca152ca6f06ba0d642cd913f052f08444f240df81be29e43c7809f0c7e29da06fc695052e037c53b879922d1037e1f1869501be29bc53585fb0dda027c3ac82a50f46299c51f85c90ab20c6c31e95268d9708ac3bc86aa8d2b1a54355c12f147d1a564c783e3043229ba33fc6bd0cfe15ec52e468d86ae0d6c34e8c928cdf179c2c485288c7f1a3c312c5630c2f094cb0b432b86ba0d641954615845e1a6c33b4613859626da2e6c5cd1725184636c868f2781180e5218429148117fe3118a308bfb172c50845f1950a291c52a877714a1106e18491ee81db03b420d8a468b430c8c5c996190b41173655784291535168621a86248b2f1a6434783228b1f1944326872c8b17290c2488a5a8b0f12ac4d54583803e00bc984428f851e1d943af8aae851f0a3c555457d8d1e158a2bdc35706b6162a2adc1870062007c0b1835d06ae033c34b85310bce28540a089ce8a771d7c3bb8ab485bb14ec16e8ada8a7717fc3018aca895712ac24a89628a1b09ac12f981e8a032a942178a968957123c24883131329129e1ab835b0d421032252ca8f0b922a1a251c15f0831120e1d897df0bdd109e2e48427059228aa154cad9142a0b3c52842478552091a23fc46d028a28542e48a1888db26a42e489a288d70ec400f802b004a0e9c01783591a2631d430d44678abe274a213c031003e009401789430b92255a20cc35d06ae23fa1f8c9bb059e26ca154c2a916910cf635686af0f4d0cce1998ad706662b2c2ad8abc866734e42ac855f15810a962c782a4865f0d741ac8b9e865705e42c28550864f096413481a086472e4c1918439086e2aba191c91f050624aa183c32312360c1c48c432386460c1c2188a7e86472a4c21b8a7a863f0c7c1888a9308762a6a18fc91f125610bc48d4319875e0d6c1d38359083e4a4405684b6862b2cc44d9431386b60d640568426862310cc2188aae860f10b4214891e85f31a7c29742f18c060c8a051c0a3013e2962152c3b106ba0d5c152869102b217cc29442ed8522275423389ce85230a442e685cb15890bae04f875514e6288c50382c323690ba62498a9e85bb17f456842db8bf627ba154c2cf057a280a152c35d06ae31ea14cc3b324c103b625d80ec850710d45c24279836e5a8a13ac0f32c6509c61ad980484a30cb46de42498992594a0a3c767028d08fe1e597c2847700fc1b242278eb62512104c50d286507fe1e69778830b01740c2419d87de12aa0c0c3d12ee905d61969694813f1bb404f41718782468a0b7c3d12e25051e3138ce4825b1324bcb4107aed2) (q (ReplayFast.packedGroup 6 0x2b5c5728a14813f027c0448954813f0b6c0d98025011202fc1d88357067a17cc04f85911c9e394cc0f409f876206cc2f9834f003e027cb8e83e6813f268c29a8089017e0ec41ab83a7010e607c30d809f13550f9e0448357037a38321a7c089017e1c6c1ab8e2b1c5a607a19ec0890c9e02fa0adc557011202fc1d8835d06ae0d6c1d385610be6499c34b871b02b60cf4ab3846b303e1e2c8e482bf1c550cf604480bf0a1a155c657981f04a6068216dc5570abd0b56acf95a685a7047c244427785aa1684528424f85ba27cc16e82db13fd091e38492a0832f0d3c49740a3a1a21054871409f8bf63972044c26d011203b404f8197014600943d782298b32157a044c19704da0d641ad82472b3e022407685950452165c10c858b08522a62123c197013e03b4051826d0f5608a413b855f0b0e1afc1d885830bde0cf400f835b06b2091cb208e20848f4a8439e841f060e0d7404f81970146157c2c386bf06b603b413687ab239209dc1d885830bde0cf41d7835700560e9c2068b451fae091c24d422984da027c4d48583133a1a0c1278963032e262c07689a304ee157c05185870d7e0ec42f78755075e0d741ab835b004a1eac2c091c9094e267c4c389950d52136c11486d1057a126c42288e710da0f9c4c997ad0819093e13b855f013e065c05185870d7e0ec42c180ed0bde0cf41d7835d06ae0d6c01583a706b203dc127826d0f5647242fe841f0be2180c4d4898705a6264c15e8e7d081a3f5c24d45f18be209b412781971482291c04484311221180e2f885fd01da09b41278277013e065c1d885830bde084c2cb922909263e5a2f8c19706b60d642fe841f01da17c22fec197013e03b4051826d0f5603dc2af85870d7e0cf41d7835b074e0d6425982cb8e7a4a4413092a0849f0b2c2fe809f032e028c2c3878f06b60d6412784cd083d093e1fe83f907f609dc2c3855f0aae03b42c1809f032e028c3aa8a99153a2a5454f86a70d9e009437f858111ce2a5c2fd824e8bfb0b2c1fb82770abe027c0cb80a30b0e1afc1d8858301da17bc19e83af06b60d643d5848507f639cc950873d083e17c654c85cd948608644ca42cb87f60fdc07b826d081e09dc04f83b10b0603b42f783af074e0d6424284b321f210548884277813e03b41ad835904ee567c04485cd094a00941ef82cb0b922a642148aaa8b9b09dc044835906b6567c136858315062a542148aa28113157c04f81970146161c35f83af06ae0d6c206808904da122213bc0ed013e157c0cb80a30b0e1afc19e835b06b209dc20f929104c24a8439e84cd0f5509de165827701da160c0cb8a510b92292a13bc5cd01da160c04f82768b9b03b42c182cb069e086454c8431004a0f7c55542cb81da027c0cb82ca8b0f03b42c345a1841a27ca2c4c0fd12ed160e2af85830b1200922c1c55f0b06161a2c5ca87043229022c3c09f032e15f6051857d0049091e0cb809f048d15f61ef87ae8abf5ca40124197813e09b40cb801f005e125438244ab85fa078a253c35b06b212bc20f4495875e0f560478489094d0d3e49385c912450c8e1ef823c861b0ec44ee828f8b1a17ba0cbc01f005e04a40918094813f027c01283df032e1a6411ec35b06b216845c98323155e10a4acf8a9a832f065c04f802507be0f841d7801f06b60e9c0178359051e0a5cb7586d90ac608f41309291063e0c04059809b022a0fdc25987b506b235346c68d991b4600ec5824301863e02242d085cc851f027c01283df032e1e2c115c31902520c7a0cbc09f004a0f7c1f083af06b60e9c1ac822b0be20a3c36c8bb3032e157c2b14197832e027c01283e107be08ac2f8869902465f3a0cbc09f004a0f7c1f0822b051e1abc36c823d0be2065c00f802f0e5a0c34180809a813f59643478625013e03b61f08024813f027c115826d01d9027e04f868f0d5a065c1d8835d003e0d6c1d387990f2e1c5c1f2825304ba097c29495330d9259042c0861b040a07841ea92e0813f12543cc83a70f2e0f940cb8aff0d1e0ebc18c84b10afa54cc04f834f0502165c2c585870956086456d45979556291c10c8998895712ac2c5849104322a621a7c5590d1e0e9c1f29533061a0c6416c834f0b2a0aec10c89868b2b180c523434f94a20aec518409f8d1e12543cc83a70f2e0f94a99857d075e065c57f8319096214a42ac8031069e027c738434f832e1bb41a78031003e0d640b486a3019e0afc24d905b050241742d683bd07f6111c25e95008afb1a3c0cb84950f320e9c3cb83e50a521564356801f0e120c6c11e82530d921664b20857d0d46033c15f8e088afb1a3c0cb84950f320e9c3cb83e50a521c2418d801f04a61b242cc96410d5a08f42ac83af090e0fdc0f1857d057e518491445838b1a00922bec031003e05a40f180cf057e3d3a24ac19715fe08ac1368494832f065c136c3df0049065e0cb86d904da185c18d426d84da08ac0cb86d90d5e00941f085f1065a2ecc2be981b0246160c1a6457d875e0d6c1d383590abf098408d9291096509b60cb86d90d5e08f438c981f061a007c01797332c6d065e2af87070e2609b418d82530d92157c383826d0d5a08f41d3864f07ca1c6c1d885990b1a065c0ee8be084db0e9c2af864f0e320ebc1ad829706320c34258857d303e09b40948b668afb0d5c00f81232f1d157e115855f004a) (ReplayFast.packedGroup 6 0x4a8436f82bf064226dc16081231265032e04f801f0062059c06782db056a14ec2af85570d32022405f875503a2274c4e7897f138252ec17488d70252207c8318904813f021c04f8acd004a0f7c552835b06b2140421d959f1249027e04f802507be1ac411e802507be022405f83571b2a078c123832e813f021c0a0802507be022405f83b106ae0d6c1d3835901963bc40d2809f159a186c39f841f0a01027e044835906ae390c722802507be02fc1ae835b013e1ebc38b81e2813f06cc044835706b20cec04f90cf0c6e466204fc025065602241ac83571c8a0f7c018801f0aee027c91e41a583664a143e5915101120d5c1ac90d326723f72065c087028200941ef81b301120d741ab835b06b206940658efb0c5a2b2c1958d090aaa268c134827702524a4418f40cb8366021c0d2808907620ebc1ab83a7005e077c77a8eaf26c6515c43187cb0fc201c4a6680d301ee03f4065813283bf022405f83b106ae05c475741a5804a0f7c0438051250a00dc3e587cf10b249341bf831100c5050601283df0366022405f83af06ae0d648688ef900a23de40a095c32bd20dfc1de90ef081e4e64871415b841e45620a0d717250904861178089017e0c043d7409f845e0ebc11e824707a9021e0438121004a0f7c24a823c810f04841178535011202fc1ab808702b61c6cc0f825b1ca6596c325851904720502043c121045e1a6c2b18087013e14d404483b106ae0e9cad281df0c3643a487781a5094608e6573859c834b273c2fd89d6824308e4090826d034a022405f8719067a089cc0f81232dd5089e1ab83e6824300941f081a5044e08e42af8025011202fc00f802f050602641ef81210f5d0a0e1d885ef0d1a0ec42f78519011202fc3d782fd03b908e6043808906ae3de477c8535010e0d5c04481df21d2569404f81a501a608e42ce835921a2395c72a8025017e0d7400f802f00a200dcbd587cb0f9e216492680630166026434e853126ae43bc3dd83df062108e61ab8359011243440c38ef900a200dc92897aa844f021c04f8089017e1d544e989b313aa1a0411381df297646d446e88d7056a0fc418a8897103e4d4409f82392432272211cc3572dbe5f32113c02507622dfa0efc08906ae021cad2809f0aae089c2b0852d02b2119c4e741a5810e066a0adc02507c2089c2ab815b25e615820cdc025011202fc1ab801f005e026c04983df07c2066c72a8e57048e04a43d7419b811202fc1d7835706b6066c6a5840c83370ec434c869d0bdd021e01283e10336170c04f8089017e1d540438ad7139e128c50a81a50ac2077c8da82b503cd077e2e1819b010e2b5c04f89cf094606942b089a302e6077c50a8089017e1d54a5d88d511da226c275813f0a3a25bc11c86ed0bb222cc40d828314a209dc15b85fe850714d404480bf0eaa0cec3c5821f15b60b7417886590a7108e650a8025011202fc1ae835b15b20b0c51891c904570f7c3d241df942a022405f87552976235c40f83570a5a04fc9a841a5804a0d5c2c881a4810f066c012835706b2021c2c88396810f066c0ef822b011202fc1ab835b06b2021c3c582611c8618b49488e5b0e7e392420a85cc845700941ef822b052d077e0cd85c3004a0d741ab81df0a621a7419141df8336027c01281df13a6560c1ef89c5092a0a0a0efc089017e00941ef87af0b86128c3c3419b8a6a022405f8357044e0a440cd82cd0c4e0bb40ef859d213a09b43d287af251608e409f82c70246109a11cc5c303cd077e31382ed0b86077c31382ed02aa0bb42e18025011202fc00f802f07be1ebc2558238859b066c1488227011202fc3aa80ed05da2b5c55e867d09b60b34282889311ae1b5ca5d846d2c462852166c19b01da0bb414885c32fe10b1e1138089017e1d5456f8ac5135219f4163419b804a0f840cd8291044e170c04f8535011202fc3aa835715ae2af44e784db0cfa0b342ce89a31c9e09b436b88dd112e141409f830323fa0c0634d8563052d0b3633e8089017e1d545738a152976237444b97f10a09066e3168535044e0a440cd8627004a0ccc1ef823d048f022405f835706b61a64123840c8337189c0128089017e0ec41ab801f06b60e9c1ac822f04620984129825f1c9e396c715859d07be186c0cd92910f16524c18082cd16950a461138025011202fc1ae835706b60c4c38e80ed052218b4199871707be0f9e5b2823c866702241d88357074e559c72e4291811202fc15a809f0eaa2b5c4e7830505210c4e01283e106250cbe1a487ae8627022405f83490af90a468da8a14813f00940d9809f02820c4c0b583e1052107460448357039a074482c432181120704281416b81120d5c19081b30062007c0b581b7048a126a189c09f0366050404480bf06ba0d5c1ad81bb1caa395c38b97e085b7022405f835d06ae0d6c70690591c221c5a163c6d709b6567428242278a6a00941f083328283022405f83b117c1027e0d98089017e0ec41139227044e027c0c381b3004a022405f8357003e0d6c197870702821584b8e85191ca657620a0c34f011202fc38d8707004a0cbc0d983b106ae0d6c1d3926707ce4834043825b2ace3974708965b0282156c2fd8a1a844f027c0c381b30062089c999808906ae57c2113c1b301da0b6c04f835706265b7c20c846b056a089cbe682c688d7085404480bf0eaa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x36cb97435d8b724a9a1add3832f110d661a481dc86af4f7c2a2434fa48e4ac219ed29f0fbd09de264827686674dfc8b7432b889a0f4c94092c686471c6461893d8829b05346dc4321ad3a33ea144c4f3051108ae1e9822a863f4d24888431b8a6a4daa18cc08326610c461e98310862b115c14b431383b63962188c4570b820a5a186c1db18b50c1eb428f408607202413c4301880603a499342b980fe427c15c42fd87a655a494042f783e25302178c53d2f390bb61e9956722fe0a5a0aec08d02d1007e00f815c85d7007ca0242e9803e586a16ec01f2b650b6e00f928885b3007c23c417b803e05ea057c01f015d0b4e00f8384859b007ca4442cb803e5dfa163c01f24d90b0600f86da857f007ca8942b9803e3daa158c01f29210aa600f9174852f007c1dc4033803e00ca14ad27508c61f2a148c1db2fb617d2147d7992eed0a360ed95b885171f3440493ea85130fec1b040c180820302141c09f0aa109ee0f780c684ef04b4243424fadc223ba063c29f089603f4a3b87d90fca202412780c684db004c1d097550295096e86287d8849f003c0d4424d8022571a123c6b12dfd08f63e495ea84730cb43c5951684571cfc58f4229889a5412113c33f0445081606d930c83cb5c2c44141df8cc6117a0e8c1f1031606d4ba4416782ce059409e86a10ced069600f807f2ed9066e30c8752832f038c4a9417d916a205a0b5c5b303e25a649924145a5161eb20a0c2b505620b12090c3052cb503b60bc857923ad034607e83c501ae5232067c06b08ba4aea060c5ad026a462c42a884d101a20bc06087b08197169c3168656817f1164a4340a3803e52dcbbf91d2813f007c0be81830065022600f833702f5021e00f92e714a61d3a018c465260100be1a98447265500ae78f818d1dbd00961e4838f07124f0c1c3401f804a0f84017801f0cf20094043802b0b8614a41d7835706b6027c206808900620f7c5a24089803e19e401280870056170c294809f05da028c356808907620ebc1ab83a70d061a1c37d8abd15922844117828d254248e4375861b15720bbc2fd90a08147007c33c8025010e00ac2e18529011202fc1d7835706b61e3c3c2809f081a2d1401886830d0e284204fc01f013e2b143448a8e813f007c342809e8063007c562868b143100ae04480bf010e00c43c78791005600bc00f86790d5a00941d883570146392487192a10bde0c3439d858d2fc60a0487290e10c620aa2051c01f0cf2032a018c02507be00c204fc683150500c6015802f003e19e40438025011202fc1d883570f5609ec14990e3051e1b22015c02f00560ec42f7835706b20224868848f003e0d6c20f841500622a72015c025010e0ec41d783570056163471140318d062a5200fc02507be028c0178087004a022405f83b106ae157c2c685930d7e17bc09080cb003e00c407690e3019e00bc04f84310852065c04684a501a103b61d88087004a157c2c9802f0b1a17bc04483af06ae0d64076841521a2027c21884bd032e0b4c86540ed811202fc043855f0d7e1ab4012858d0242032c00f92a10d9a16042c98557005e1d5454c8a9d15262a5454b84bd0b92136c37f84ff1082239a00fc0a301120d5c00f8359045e390cb208e491c1a105407640cb8242021c3568089017e0ebc1ab939905d64a840658e5a8243021c3568089017e0d6c1ac841f05960c62051c08704520092018c02f010e1ab40128089017e0ec41ab8031003e0d642c686bf0bde05a495082eb014641bc833906b082a033e54c8a9d0b922a52051c089017e021c35686bf25420bac018801f004a16340b483b1005e17bc1d7835706b600ac1d380cf01da028c2068fd703c903b65058a95028a2652051c3b1005e17bc044835706b2034423f80a281a32a8c2148a82819700bc043802501120ec41ab8031003e08bc129866502ae1b24a99858d02d217bc7068e550c5a0c0a017c087004a022405f83b106ae0e9c3c287970abe160430d802f04ba097c72d8205049d00be04380250d1e54cc04480bf0f321e1418c827b0ab21e5c3cd86ad075e0d741ab835b005e0c6c38b82470e120c1c08a829501a2435c818828101b2047c16c409f95562acc2e48aa2810f021c065809f011202fc136864f0f5d021e065809f010e0d3c0768a4d024208bc1188a13056e28b2090c08701da09b4552809f011202fc38983af06ae0e9cc0f85630d664a045688a970922392a076c09f011202fc38c80250d62607c1ef82268197027c04480bf01961e7c38c80ed0d620482076c089017e032c3c5808715a2027c38c879f01da0486113981e81db02241d78357074e1acc9408e4b02360a22065c0cb013e022405f879301da170c091819a81db0a1c1d885f305ee120a065c025011202fc1f0822a813f03b40438025013e157c065859106562b2c4e58ab90b9605aa065c55f013e021c01280cb0aee2b2c4cf82151395032e2af809f004a022405f8031003e16740b380cb05da08ac1ab808920de0d741ac913f036a273c15c897e8197027c00f803102ce157ca7d8089017e0d741ab835b019639548378717092e126c0de89cf05d225fa065c09f0abe53ec00f803102ce022405f835d06b6032c117869b23fa1c5c1268121051615ec1908905138210e44e940cb813e157ca7d801f0062059c0448357019e14ec16d8e0d0196) (ReplayFast.packedGroup 6 0x266a414c719091651ba403c1f9078e16cc0dc828b11f61f6440342a583960a92411c3a904e92086b439584903f50a46064053903222fc8a88052903b3f7484b902d2b521f2c94a481bab1e406a40bc4fd2bc6533a06fc5a701bd0516be68144901f0ef4a65453984c2097c02f82c6832314e40c888a0900f00048bb431b863612623fdc3fb275a4d223fbd6ad0fdf1f6400388648ef30d443bc93388f1b0e1cab1878c8fcb01541de9349005e514c6b147e38ef24a0a3cec6370f3917fe0dc85fe8faf3f0427a8ff88f7f3adc27a8eaa8f7b063427a905e8633427c18c47b1980251b23d3c1b92bf51e8e5fa8bfd056e30121bad5730692135cb7583748f433a14b41809a8f3f036caed8204865f135c38e832e8f3b13d4abf479b84320b9a04ec0b301391e6671d933e866b187c19a91cc8f2f0f140d54795a57231e23c9c4e3270d1e460e9818d2a1d1e3e204840105b91e36742969e82e70e442a083d119a22c02029c1d30c5a169c0fc83c7301a2c0c8bb90c1250641fcb06860902e64d6c029832511411e1e1008c9a86eb1c741ba8047069209d494384d708a2113c98287af26ca04f43bfd62b237205a23bdc8a9232a42ca3bcc7e110dd1cbe39789a50a4e4a62372c73509821b923bbc5252ae91b963aa8d312cf647e436286e48ee760ac736477183e206e414592928e9757bc3a586e3052d1dbe225816a8ed7111c1a8816b8c660f0c0b545618096062c2b04763988a4a123abc6f70ead1d868fc8d3083ab07548c78384893b222c24e470195ee1c0235eccdb0d7a1d843bd87691a851d8635e8cdb19c61d8466f475181e204a4b9f45cd976217345c7448b8766114422795d90bdd049e242812709151ab635691bb00d60a5a362c7510e96095432f86c48ebf2cb49e446e9acf21ba22d1c3a90b451d763189374805750a401542df85be1d8a368c1bb0ebd14260da875c82cb46840b244a58d5e1b42178c51909490a46bb78290850f142417840a3904e028a0d2c06b034909461438250884f144421347678a124c8a1bec5c306f91d960dd8e7a8bbb055c2ee476381ea522a3afc62d11711d7631888c08eb716b4579426b97661882133c26b04ce07f4123475980d6500c14b475781b656d23a9c6610cd61caa1fad7e907e9006e00d95608e7306dc0dc8f628e6f0fcc33b47299ec648a484b4489824604bc244470984ae1552382c8750879188619486208e0706e47be470198ce2c1a37fc3ef16551bee66a8c6b0426309237ac455162d05964638c1f02c91bbe10a821918ad172e37785cb17621dec5c745cb8efa172a377cba517461de45c646ebadda186a106c6eb171e2d7c1068b708dd71bac108820f16a91bae5a7821916d91ba6945963923751b96c1886e51a661de466c46e58ee61dc43b58cd6857b2d8c5b98b7d057a2dd2370ca7d155a10e448e46df836e03fa36dc03f1b7d0b3e1678cb519890b3e36d82cf058632e236dccad057a32c236bc5670aca309a310cd1303fa188219cd7d325d6409406b90b0866b0ce419a86208d7703fc36b86bb1f251b5e06d80d520951b4634c91ce8d9b1cfc26887ac8d972e545c48779172d1afe34c8df08d7b336c8db8d2d0ec6335235dc0d91e99147628e86bb0ad62ea235dcbb10ace2eaa35bc959129610cc47e414799c22fbc46f81470ed6339a358d0df29063e4a03cc1ef00960f14ab287d700f109ee0db827a8d5b1ba415646ab83de3f0a351d28b2c720ab2350c2570a8e155234ac10d0e9212d2346c05d0aa91a063408c028d1709a4210838c82ff05fc9424687839604d40f791548d0b538c99790ae8d0330a43ae8c2a8cff002c857467d80962a8233cc7cf249a5592337d39d25091966a0694188caf1ddcb31464181ae405231fd1d312a518f69d381328c4b03dc30bc0d708921f8a30ac40f0931184e004948c8c071a4436445ff956e01ba2fec1b52bf517ee021824501de02e4aaf421b867e086a2fbc0db01ae3ea22fad54909fe1d3c58f45f18c821c6cc1745cd8ec62ed2171d72f107e0b8a2e5c7771721168643187c9215d15f602a857c8b2f17bc67484848b2b03549e8458ba95229c22c3c0d72085125628c802d83b61254016979e8b07043446742ed86220bb22bed6e127cd0cf619e88e28af70ef4ba245638c76130c6a4456183de06d4aff455baa92156a2afc61f02ee15522add6fb08be198c2974081810201fc22f455980d601fc019417d8c760cfc37b84c30d72089c0be87828aab38c430f41df83be1caa29dc6b90a6334b41ef8d00881b103434c85ee8a5301aca598296844f18ec113451d96be2d742b28b608a1b50a45974503813e187a129c25304be0684b8e413b8276229a280c03b15620d9227fc26323ae016a278c52522f513260db8f2c895716e40ed8d0c894f449c9d39052894b076c9dd44a381ae04ca24bc1cf2fed125612280ef2ac112469d3903285234f24205840328c6149414844838e4a17da23fc409293d11e60ed972088db16e4320861a88d71be427885d088cf103caa2446581de3a1a231c7452179116612280ef2ac2025c01683f72cd2608a00dc01b2b310c562de8314884f16ecb3a441987de107a0ccc6bb0d6e06621f8c29f13690f9e80a93a720d50f56275823a87734e9c74943b181e251ba1d7d39f0f750e9e9d38f3e874317bca2a92c4870b)) (q (ReplayFast.packedGroup 6 0x17e47c08d9b1b324f647c486330e6a13045074243878e4ce43ed885d2a764934a2180f1124e368c6d2891b1eea4f6428c803b216e3e6cb5680b3086210cc3198187003650c4696420381e213543ff8243124e080a121c4d501e20f241c9934530560f9495e81570532010c0569621091a121ca8382e9089e0824b0482dd261e092c00e87a102d215fc1c340ad808603c420082b50f4247042108243048a0994056834d02610ad6c158389070e008429f878e8533605c41486c51eb5080ec0b891e80bb029407884d50bf211341e5940b24b6100402e946f2a2a0e4c070929104ca042c101960281c32444259405d814a03c492d92a50c26135402e8925125d017605280f10c26502c20081f909aa0f2c226928124b6123c02585f9072652d495e862702ae08044f18c8916de1e3c1e782db058213942d282b50532558c654853301c201743f88343111a32043b484c4925f3e143628f70924b4ce43ed885d249a07e41e5844d078e17e4492953b1ef2103c85b84b3096210c42198201126e1e1464e491f9f0a3d4c362851f1ee11ffe48d891f0a3e3dd2309c4d51a9e07e43098e9f124e3a6c1e48393268a545495e87ff1d4e041c24e8e928c2703c426a83cb274e496c74986ed125e3a6c1c994b52a2a189c75194e70c2524be2269283124a1f6475188092a5209e474b492b8e9633e2493d6e12505249631685a703f2015494185330fb61ccc42e95950961248e0fc85a72e11247e3628f969237605c7ab47ff9d4618b43ff4829b02e3d423ffce991d2a597c75140a5814a3ccc7c68e9d0ffe600c0ca98172d5a3d5401d8f73071e50b45ac47ff9f1a4ddc7bf47a98d921ea20b2cf1d302e4022052c0a51e6e36a46d380f109aa3a840259339302e1f643ed80771012213c926885d25563ddc01d96ad00c6061c0598165020e3d243628f9d167e09e47b446c580764ce43ec884f272a1de20b2cea11eee00ec7c196cb06c5029607884d50bf2246c1e4908d0c6205946c68d8f1d223cbc0ca87ff1e7220a416f8f3d0d72029479a84c10e6a247460f91a52ca21b1434040a59b1e36341e480f1089a502c92d8927165a17740528a709053219479547ff8c62169c27989230ffe0f0c79a416582ca20a40ca803b2d5920a60fc8631079203c46a78d4d124a219474a81071d260b7c75386b9093a3a7c226940b24b6249c59685dd07c229c216fc64f105105960fc8631211a0f240788d951b2e3a64c019339032a605c0d987df1ea22064110839f02ca20a416f89199efa0cfc7b041659b2e135432783e11efa059435c8a711232247a493d40b165a11fc56983ce9237249c6c68d8f1d223cc4b61916d0076246a493d0651d36366c6cc8195302e5ab47a9803b25563dc248dcf2b25563cba3ffc4f312351276260849c8bd727f410e800b0ffe204a052cd8f07921134a94941324b6132405285eb13a21772492cea303f24a6a48dc3510b4e246c8c94923a826496c1fb86ed2b7a0d8248fcf7d0bf23dd439a84c1123b34d4556874a9237215442684b9105e5c042229706923311342ee925a879f0f3c2268296922b063427c9190855f52dc157928c922324dc25849059eb63cac0658e949203131c1e5844d2c0612c4085922b252223ec5a69498861b1464186431f863e43e2451d5fd18b212123ffc7ff0f7910fe1fd843e903f22243c1463d8d723ee225ac0d70c79115625b84b508aa115c16b467f833e207a0a5c67f02951a0e9228809117e457c958868305ee561c09b88a291771f8447248a3aff25732029c053267d21ae148873890cb063409a81b51fa51a1e34392848d530e0425846a783de228a32cc73f2f1218741d983812731183646a84570f2906760ce81308c173f7c86b909904f640ba304c18b039619622d7c54107a24e2cab1842089b714d445d409d831642bc04e8066840f081c15cc2b90b5e219430586090daa136c43542b98d4e1aa430640eb88a603ac15c413381aa04ca47fc0db1dd923f60698e86912b0f4c20e854125fd1abe06b922e81131abc0444391912a2c041c8801700421acc1b892c702e523ee079941291eb041c76148e791ce3c8a0fdc5b303f523ce18888d50f2923b635c8c9c888313ac2b482d107ee1102474c73d0f55033608480cc85af48ac16b479585ae4d94205879526d1071674b8e93038a3a8a3f6c2a72679004606b8449002107ee0fd9324802316cc0e1829f00221fb2473cedd11bf16cc62448dd853a0c2a465d82b0d591dde02292c52ece1ddc04d46ad8a42232a156c2ad0dce1ab246bc403084123562019046919f500c9b948cba8c614a23cfd3a71f6509360ec879e838b071412645b78b6e07aa462c353088e1f8a461d3470f964c72460d27307461e7a45ec71909ae22e6203848c916b078c38048b18fc25c6a360c1d70d81228e0f8900a91434b647e8406f83a6014c037489b83765f8244cc38d1d0a248224ec49d28ed014e3e980530f9515ce0c685728f4f20643d34897867e1dc212dd2830892096a448c7353001222e0fc8eda90db13d49c84821a9fe4ac2360c4fd1041184e45492b0868f5bac3604343868e0d0c13740c381ae030c0018612902f010440b43b1889a0ec2422c6ed305d210637687aa907f0e0430d483b853e2c4a36dc3fb0db520e622487e2906f0d4c3f148358a6e1054693482d807a) (q (ReplayFast.packedGroup 6 0x45441241ed8b4e0f1c7a18e9b2672065422487f6837f4e9c05283c7038a0df4c0140cb8a3e07b428f80cb06ee222c2f340cba74e07b41a981bf019620e47a440cb8a6e032a0f6d0651f3906fe4458ea0815f21e49c4405d808a53b418095b6801b340c53682c10e4e560428d836e800300040068807078e029402e80af06a2167c13f8e9e80bb3d442cf8e94801b000402e848f099e00340df978103d909b6906917283db07e41e381ed04da00f40e58545100a1f2c3ff9151304e4a0c778426d9da600dc36a9827057107b60f69068837f02940df83fb0b3e3a5402080df1d46609cabd8363246a45da0dfc0af1ea10036000805d001a06fcbc081cb03f20f1c8d988051ded06fe1f381bf1da612d4964400d833e029400680af0082605c1fd80df1d423a8c0c68631122a13e435c8ea70c9e3054b9e8c2e801b3d441fd800c815f605c74c400d9ea201dc59e8e9480030004403800c80df3b346bf8d7d008a4dcca4d94ec80a702bc46b400d814a0034029966d03f201bc1e48c6304da605c7518ea70b4e0734316866884db3a7cb148f9680df55ec037834f22ee488c136434f9d3658a47c2426d888e0d4c90f87e31d4501bec0b8e9e80a70034052819f302e17e474f8ea1088e12f40fc818d0c62014c751806f09b23a9c39a86011d360e3c012854f081e136a037ce9f0bf230945f4864f2c963a9c39a8c2a80a718c40c683c7039a13d47b3800704d9003605283c71eae111c25e8e9526721f6c3ee885d110e487c7a983c9071e0034029913b2a2a005c26c83890e861852029c38f120a14d42a7400d833e01dca14863118120f8c33f400180ba0f1c000800d11be133c1e59181078e014c0fc81b91009014e2f58edd006a14fcc06400d80a60f2c267839507ca189c8c0823f00de07441e38ea31d4e169c0e6938111524544442800d20fe430422294f480df0f2c267839507ca189c8c0823f1d2a3d6c7af93390de60d3a029c4cf079646040528053099e0f2c8c0803d27ca01ba000c783100e067c2678001074e605c1e584cf1d4207e40c683d91d360e3c99d83e51d4e130c35c8c27132e2fa4b2891a5062a51fc34043d9a0ca3a821d3c19f1d2a50a41ec838f267630242618f5e80030e9cc0b8ea300023a821d3ce951eb64ce43f08613000e0e9c437478380ba02941f393e523663c321f3c1bf1dad01be7878d751ae201ba029d0811c2a384c0298ed685730f9c76982b920cd1da605992588d8b148420592c4857300dc15c46c187920e3cadb83730f263462300c3c72bea1054bac45e79d423e747ca8d451f050e9e2248447074e3d5a15cc353078e112406b979127461f2c8a8882f0c024cda152c475295611ca0bfc0371c65059637e858700c501760b28a8108c2017426a82a50572609c9f28037078e179c0fc93392d5a25cc3ec87df0f9a213c0bf8889250a4d2c37687250e32085410987831631179e01b9067124e4f8c83583e72a524b3c82c42b988c2017415284d501e22a042ab93e5006e0f1c36a835103f24ce4b5686c50fb21f7c70f87cd109e22fc942823b269608541fc83fd05710a9654082a50ed22a0426a982719163bc44f69282854b13540788a81078e17e42f3803d0ffe0a9441483c907260f9431386c111cd20a67828d6f1ada01ba3ffcd651ad201bc77c45e78bce3b4a0b2c46100ba06fc0b2876910ca5e0477b45e7807e17aa0b2c165037f00dc3094165808a423426a91b1275203c420395072652588445c92a5269a498c2fc87ff02ca22f42f385ed1dd65e643a581bf162a362a0b2d08d0ffe4d34275980d02ca419478247ff80ee419476a47f1806e25da3c1c439086e1e0a3bcc8c7165a025a3b4d7811da51b567078e0b00de41ba309d4292d5917ae76e8d611aba01ba2c9ce4d00de43a20ecc1d900e515fe5b883e116dd153e1e493fb071514fe27594ec8a6729b43a58d048a133de47ba89231ef913ee1e4838f25de011c01295b70a260fac21084e584d2153cab144c593ce27a421889068867323c5f3821919010f6e83289271f290f6603b90651ea50d361ca8ac685b73a8c74d8e9927563a7a15acea323163a6214cc3db07b2347a121c3bf0a1100060c68631039a090c00089fc848706340fc8631039a17aa0f6d8171de5029602e80a50bf23ccc121837707920e4c74e81f903da3e3c32683e5099e13647c58f930c6622420f6d3390fbe22fc3ec884f1b3a3684b1480cb21823d5428f8f7300761de4b5683650daa0d8c27784fb03da4d6a121c05d1e6602947bf82431d3a4ce4c0b87d90fb6249c7aa8809249a3e2c28f93a71ee63d1401d90b72d5a02cc0c38b3f04f23d92121cf7f078e3e3c74e962926723d543ec87db0a3e213c926885d2eb63dca06fc62d01bd080e19f8633043d017605285f909aa03c402e8d8d1b1e3a441018f3504863ce432693d91e7a1cd426086331a622a9c67983d70e95090e5408f2f04063cd46c680f109aa17e42d3862d2c923cac02182431e620f241c992bd1e7a02b439a84c12c4224aa121c03b00a2487c20a885b10c6213c3e48363255a42dc1fb8e85086e233467785931a3d080e6c78d8d01e217e422683cb254a502c92d8f2f07ee1bb401d820103e2080c79c864d27b211fc79e82970c6627c2101c62d2ce60d8a02ec0a501e21354309805d040619340fc8243304e) (ReplayFast.packedGroup 6 0x3bfa2cfc64909a631aa2c9c1ef0b5a505476b8f0d271e18dc8ca88110bf90a8e02582a28abb3a64b058f748a9f2efc816453fa19a2efc871450988920f0457c44dba8ba40ea26bc41f01525cfa25bc81304390a8e0c582a32e8d12ae689921c84ef113413b449d889a0f4c1db85c11145125e03597a4892b2efc865446d88da43fa211c4c7089a108cb01446d977e3e52231c84d10ae45443ea983511de3e0207ac0f5300e582492d4459b00e58220b8c73f099a05c2202c5c10b7e4da494c43ff8c6a34b4b288d2e82e305c4bd483b310c622c425b43c79a822b4c13f424d808a0e5412643358b82118a180c45300d63164a84424da9da4f841b840cf849a0f341c79087019e60ac2018794856301141e6838f210e60ac1b9840b08060ac4bdc834e80bb0f241c9982b00b90b26689826e8407080c1ef83e319d9080e68783e119d507ee20780e082ff116c22e95d92a1504ee09d8b2507be2cd209dc62707c22c8a000c8070001032e9d993888003080c0bf82c90002032c09d859f26721f7c3ed88bf10ba487c7b883011ec22c247be863303f50c0699c87d9101209ec0db8d731e82600c14e80e300fe3ddc064811d304d04ee065820302760cd47ba42c9840605fc09d83c70002032c74c8e9f06a20fec22384bd0b6605acc0894af10623a9c4068b091d2e0b246b942b987c233d2101c0a52f02029400080cb02fe04ec2fc8043060232ac15c82031de650e43ed885d243e432cc13811d02561254398860a840700040bf85190c9a17e40658cab09aa03c4241982729f20ffca1c87df0fb6206442e921f212e43540e7820287ff3b8c7788efd039e0cfc319914c857302940658301057217e40bf80cb000232ac07883ff006e50e43ed885d243e23ac7278e53219e0b7c08390ed093a40ca1ffc0f10bf205fc06580011956359c6b58ef705be419477e8ef1093a23d2180c0a50002032c0bf813b0bf2392c86b8ef51c9203c401b82df21ce32ac99c88eb0c661f7c87088190c9a1464241849705010ae677982b921b105fe0bf978102fe0ffc180813b1d4654bc7cb43ff82fe5e0405243e7809600fc07e8763291a1fc462581b301aa02cc0c3967f09350c060bf979b02fe0c041fd85a706a204ec1e38335088e12f452488312a02213445f86ed0de61bf414494e31d4e3a5c75084d90ca20d24b7390c0866b167c74f430182fe5e6c052417f819605fc4038f7882ff201c0bf41f98ca213641a496eb2ae6208c13a832f25fa4af41d985810b1a59d4982417f82fe169c065813b078e02947ba8e99088e12f402593390c5a14243ec84d90ca22aa20bfc5a7019604ec0bf8807078e3dd474c8f77088e4ce43f788ea82ff032c09d85f9014a05fc1ff84d503f20c04329907907ce0cd477e43e78bf21b92180c0f309aa000409d85f906921c7494382752da611441228409061e0acc9e382550f5107e606580a507fe13540bf81f907ce0c04a4e87e715ba54221ffc3351de507e606580a5038e05fc00083351ad63b8c08381f91d8604cc685430182fe0294065813b07ce0c0403f80e309b251f20bfc0a5019604ec0bf8ef487cf0ffc22581f907cd0ffe41b881c87cf40b476d90328277201c09d4335806e23ac7288592813b00e404e42d78b6a16da123c2470669070635982d68183070406043db808e1cba1ecc353101d0e9e2fd95ce86fb0ef4a6b41b189ae06c2067c66d019d0dbe60b8778869f0e3c2a743478766168a1a1c3bf0eb90936332824c8647190c2554319879a11b2189c3cd29c10a361e68c5c83331a940cc4279880a0ffa017c3bd005d059eb20816684b71d9c8b941c581c60c620d8c64b0645033e33380ce830b0f34a10413b819600041e385f9014a11840fc84cf02760f2c0d88393304e60ac12d835107f6167c6a68ea30c5a08040c282791a6e4e9c74981c508924d7c23e85350de6558c1c38ea706861074328834684f3325c64a865109863a9a12dc1b1099e609c1bb8557027e0f1c74c8f79267218b43ec86830fbd06c60d8859f1d364e9c12d8e92836355ec1e584cf078e17e47b88e9906a64ce43ec87db0fc2202442e93a706f63d04207844910de3de4326851904f23d8458481db051a542c070413b814a07e41e381b107f6167c750929b1d460ee42d98351089220bc4188af1109a203427582791d2e608c22c813b062506c60fc8f771d3218c40ca980311d64ce40d980050fb21f7c404881904420cec2d981b7036223747b04303898623b2065c80701950c061808037267223ac3ec87db0f9a217499f9121243e4412180c3011e2a3c0c78e88c51e190c060fc83c720ca18c47808eff1e0a20a4223980d1606001c2ae935e857300dc475427f85821c9a126c65d0cc6197cbdd41ed965a468416841bf888e12f412640cb8002147c065942d071e06fc7c18d9b1d3621acc0141bf8a3e0f6c065851f274e41946d48ea11e920a4499c8f6906061f62065c51f014a17e406581bf09f63e147c0957b161506fe05280cb0a3e17e426781bf1f3a3e1475181f926720654318838f0fbe1f6c97787b9249a13ac2b88067040210ec64441bfa74e029428f83c7037e3a847a4804b090106fe9d383cb099e0294065851f008e17e40df824501de07b41c7982b2b6e235497794b50816144c0ab86530e2e19dc1a4830f08ae1cf437384b7186a)))) (q (q (ReplayFast.packedGroup 6 0x56c267803b079a5ffc180871708c6191ca6287c1109a55949a994e306c60d940c380b31f260fdc21c843709d618e427e44639f1a3e841fd93a709861bcc7a4844910fd0c060ad803b1efe0feca7193a710aa213442988571e8620348a8918d0f921124ab283b9030e3e24bff8f83099e4b049d38f432ffe3e0c02581bb03de238c593928f01ee3d8c9cd85770e85056e01d815b1b563e1438b96f512021f049688f9d281603c485182db8802129492d415b80765ffc0ad81f9adea0b6a0adc3cd089a133c9408f831b32191c85193a7281603d407881bb1e861e3c0f18f630dd20fc2075c075056a0f340fc8abf02b6364c6c88f531eae5b742be8f551e7e135407580e9060107e67c28f97243e218c3f0867c82b70ad403a815b03f2118ca7141f980763e2c7bf8b050afa010c0598f4508c65bba0adc0752ffe0ad426a815b0c92191c7d083971f2a3e0c2608415008603c426b8cee82b7135403a82b500760f3490583972146056c0fc83c108c60d8c1b283f709d623e43e0956526a62aec0c380b3086e10e443187e122b2083c27ed6f11a5907e66cd8d991f023e241e286390982010c0788aa709ae1e3c68f95091a1e10b42c48f4282b7135401d81f903c6226c231836307ee542427e83c111f21f04ab29353157610dc431859f0fc2056a27ecf811ec609ec7a14463909a118c8a8867c85b72134b9d42b580ea0ad416d87f31eb50b6e15a80752ffe2afc03b864707260b6c27e83550b5d166e2618cf6893f0e4c16d84fd0b5d0ad603a82b5093e00ec0258f9d032a01943e187c1109e4544a718f8f0cfa3e5cb9c8b3c856b01d415a849f8c8e0e4c1aa83932716103c1e68647241660ac0c0854100760d4436985af07de0fac24f83fb29c633b442b87c92aca4d4c0c38215043202cc9128c5f1996057c0918096893f012c7c581c5078a3d14ac78c4d089603f43ee85a5110e127c30d4355899e52d215ac0752ffe0ad47c683fb29c621544268853101a45448c6960b1f2a4e9c7a4844907723e84324844903de4aa4593829f017a3da44228474856b5ffc6d38da9007603c40838f49056a1134a05925b07ee1a6420086ed0b5a06ec1b192bb2d1a215c27587c92e46471a15ad7ff00961b547ca40c180fa2d9a03dc6b9053901d6060807b00ea03041aa87b728ba3b5203ac0c106aa0ad403a8edd1e1e072c1fd946b246e3c74296c4eb05b513f6331938c85b70e4c0c085410c8e48948b3859a856b03041aa84d51c6a01d4b598edc80eb030403a875c81830d541a883cd1d463a5427e8e9b2af60b6c1e082b5099e213442c837b081e55140608e9289fb0d547518e9509fa170474e44fd9d463a5427e804109aa38d40e68ea10a5a067c98c818d04161e742d28c21079e192474f84c11d4d1e0e01f831f0396351c3fd90888ef318ec2b843b98de64aba1aac3b906aa01ea14eccf503530f84696407b807e01ec78b81b928221f3c428934b044a0fdca058f0e80f70f1401f81b903de50443e987cb101a4544471947700f6002c76680f703520a740cb47678de6130c44f435587720d540e98075035608942d141abae7248a203ac03f26421f2c8a887d3101a12e40e988e1099e01d471a82251e1901d60e984cf089a38d40d581ef255252fc14e800b019a01d476580f7251e23447748f2101e618e43b2d6b924b50d5601f81d3264223843e7885106aa191c85182670eba1d949b685a28ecb1354980922909d60fdc02180f1091a121c22793a9260a582412581e32ccd1d760e988e106aa005e1e683932c5a150400b8e35025604943c643558f2e3c5218fd5850f962164112831e81bb0fec22387fb0fca5f1c0178e1d2692105400186fd0df21bc406e85a910b60d543fa887087733a8c1e697fd1d42191c3ae8e9d07720e4cb16804916160f942678e9e877316b474d957b078200bc57c8e9f08920ee23aec1bb03de1354078875d1c6a1f6474d957b1012213c1e08af9297e111400293928ebb135471a91591d35090607782408e8700ec07782451d0e006c1fb80b31c5d1cf631b84f5215e22acb4d472f831607bc01c84eb101653ba38ec3e11a0d1c5e32481708cf300dc99f81950cf105c61e681708e130c4439346e78c6e1d921c3c647079a15041c983870c36558c9e746e5843a204c4088815101245449268ab72ac91a361e685410d1a58b2175c88109724e020bfc06b02fe0baa2e8c6f30c6a174236ac3c508962be2359c19500f11ab605983f7086e1b822f3c1b30bcd1aa60358453052d12a6254883e8d4b1aa430d46838c360e04ad543ad83fe0e3cb3686c50b720f343219567269a101c2879305090a1c6430a4313875a0c4a340c989149e08544dc46698c8616e48bd83090bdd199e1e686430b7218542fa81db2a31197e12b8cfd0aa9197634b864b89c614ba250c4a109522caa301c7090d8d0a4e1e685b90c86186c2f787ab0f4a15dc14986028c2b2c7c27f951685b30f3432185b9052e0b641a3847b2dda07fa300c601163d184e1178231025e0c3a300c74f068e098c8eb423d847a218a2fec0452cda0f241c79087305600941b984030da61ab223fc45300d60a5c23f80be8bd7517487d45e789d645ea211c44d098e0f2c0708423288a48aa2e0c3fb102d16de31b863b1e4916d690e861c8a1b2bfc28640eb879a03aa2d1ce9d177e) (q (ReplayFast.packedGroup 6 0x13546a68ea11a9e0f341c796d924163a9c26086b9049e3a540cf84f5031a309cbd18c20849f0e3cb6c83cd008e4bbc0f685132b6e2ab413c40f58b5a49da075c5ad038e1bcc31a927481cb01aca8486a90b7e09e203ac07501d603d426780e51df200dc12790db04ee43c426182a91c6a516c86842a9a1e2569487490790d72065415a4277ab4a133c92e903501ae52d438b934f21a206541c990e8849f01d40728ef92b4a395407580f5099e0e7c0f787f320de056c1278e352146434448093d101a60b6ca09424fa1d241e48ce415b860209da072c07501d603d407286270c92191c0ad824f0c923bf40e982fd0fa61f4425c918d27025efc2d282a91d850bf625a807082b7056c99f87d3097219e418f90d882b73bcc0f7815b0fa612e418f415b83a601c43ad80d3232a496c454967081cb01d407580f5099e0bf40ad830701ca4cfc3e8918d06124e9c2a797bf177e4352184c4cf1c69039677e81d30c72130c3798c6b118234bc771830905e62e8c07284a2860f133c92e8e35060e012c01b933f0f9e1f44926918d26a61c5c816858702ca1bb4c17909682b70bf4075807501ea133c19e815b049f4cfc3e8918d0cf2093a19ec2fd00ea03ac07a833d03764cfc3e8918d0f9e493401b804b24ba496433c90330b0e0594376982f21390cf692e8ef709460cd60e9863700e21f4c25c881903de4ac410f86ed06764d8217ec0f5099e01d407582fd066a38d424a433581d601d407a84cf1c6a0e7c13b8307250a1f4c3e584b92dea435431c831fa56e4ac2183cbbf1de109de447811104ed0bf6075807505fa3bcc33c90d885fb01d407580f5079a482c1cb839f060241e417e87d3097203c43b242fd879a482c1cb844d099e0bf494280711dee359c77e80d30d72504c1b7840908022b4c95d4301879a482c26782fd111e08a439f8659083a1a0c90e825f0939056e77b815b1df9093e87697bf0921056e261815a81eb03ac03a80f5049e14fa16ec5a53015093e3cb824f21a104ee260931081eb03ac03a813b002e03d477b90e921c2582c86c40f585ba19e407a42dd9df201e4871415b8de61ae41ff413f9a2e594468a413b81d601d426a8e3502763be487190e900f3065401b80788277135471a80eb00ea03d433c879721c103d63cb8ef481d701d47bc80eb027e133c7b883cd01ea3dcc0ad86470e2e0cd47be863909861bcc69787270d1e1a643318d2d040610e4215813b2b3e347a07ac0751ef203ac09f8f71078213746cb8d95073e056c3238e990fe605c47a88f7d214618e419e80f51231056e03a81ef1eee0b7474c413f9ee23dd420a83c109ba0f349a4885f110e04fc7b984bd088e3874017837d09323d042d280f70e66056c180864721790c067ba8f73097a3dc420a9373072e116cbd8415b9eea04fc7b984bd1ee210549a4885f110e0f0422384990e66137401785a5079a0f8c85e413f9eea3dc49a488630fc23a64ac78307158503ae09f84cf1c6a01d4075813f1d32133c7b98f7702b6130c7be8649296a133c324865903d20b760ca8f790c6e0e7c372415b9d323ddc0ca8f790c6e133c6cb8d9502b63df435c82b507c206046048a5719e90ad66128c1f1a59056e26786490e7e33cc6128659064e49bca96413f80ea03ac7b9855d1ef103ae03a8f7909aa3a6471a8f77032a18dc1cf80c183de1b9203ac075009603ac060815b056a5ebc16e8001027e5094720885710c606540c494e3269608ec87c83fd07824fe4ae142b580ea03ac060815b0076074c990922928ce496411287d30f961f3c1fb83f907fa10b427780b7016a203442c924d2b2655940c4940b1cca4e9c81d82a12551056e0ad97af05690b761b287c3274e42bc80d95af21010ad6a12885729c608ec2758e41030e0654912911682b7133c01d81d326420ad4914946724b21f3c1fb84eb01664934ab28187244a566c3a1962b1169030603a80eb02b6030416e83010f0616c418f430185ba0c0488093ed21110c0601d83c506021f643ed87cd109e493442e928526962aec2d84301ab1e2b0c07b921320364fb481f42dd85ba06e418f42dd879a135402180f1284a01f426b88570c8e428c9a581b907ee496424695072c42121c46695670a721a3c98240c180761edc0e993212452496411287cb07ee10b48a888592b26030483b90752b1e1354a849016818300ec99087cf249a55940c381d32452496421687cb10b2564c8a880b328ce13ac1fb8225018243d4021958f259a136a060c3cd09aa030432390a329f6010cbc2959b01e2092cb10973f05b9056e03a80eb0076056c15a830106ca1f0cab2849f28510d963e6884f250a538c6a343018076012c26a8e35285201943e187c10f9a5b6c8a8854508a6206c84442b58f6e5ffc0e980770a5a519a0adc15b056a509442b94e3282e19f488842b589aa38d403ec04301e2509442b934b07ee121c22781b924b202cc04a809700fa5d2a0adc03b2ffe074c990922928ce496411287cb0f9e0fdc27580b322a24934ab28187244a03048878043259a563c82240c189aa010cacd80f12e7e58ac060809481d701d402582b501d6056c1808f5b1f0a42bc34287c12dea3e3a180c4cf00760f34bff8abf00ee3d4c32394c5109a538c1b197391ea9056e267804b079a056c1808f851f1e0feca7193b9109a3e7432394c48603) (ReplayFast.packedGroup 6 0xa5c245834707060b1a13dced104f63c6a154d431177905c624597028183112406c954280f30f4c322873f11a212acbc4407587f62cca037c6f3097d003603a800d099e4e9c8478079018205c4154803700de0ae4882904f222e0f0438b80d708925e4489787cb0f9e0ac43e842b980de05c41548037009601d400684cf211e01e406093a7032a49f43e187c10f9a4544477903f2f2243e2158c859249a46342618abb08e10aa60b88075001a133c847807901823e747c281950e2e3e94b2a863b254a3e3c26182b521220ae20b8c075001a133c847807901823c1478e87170b6e3c9435c92a51e1e130c848829c818301d400684cf211e01e49d383d3071e5ecc1f282db02ae03040b880370552413c897806f222e035c22484c326ba5e42154c075001a133c8478079071e5ecc16d83d307ca055c06081710096189c0ca927d0f4e1f1a0b8c075001a133c8478079071e5ecc16d83d307ca055c06093a71e3a3c9435c92a51e1e128c2618ba50246335c077833f093503067518f9d063e3e9203cc00d274e01bc15480c1056205c41998335267e1f3c92687cb10b2074c01b925900f200dc8849051078254ec55d80d7089210c4a474335977e43da199c0c10cf20ac20b8c037009619240b881d3267e19e492c87cf0fa243dc81e924d231a05942c38845214d0ac6006806f05524e9c06082b10b460c1e0e984a30de6130c03887d30fa212e48c6936727010ac615886490e2e3bfc78184b506690b76214844081830aa4037800d274e55ec0608f831f1a14247a440c1860e0b7431c819501810c1e183800d055255ec03793a71f123e4c2848f4c860f0b7400682a90e2e3e0c180c1950c6e03060dd80c085bb0034154806f274e3a8474e8e931d3618dc224835307821c5c1838ea685530b74154800d099e0f4c03a838f07ca189c99f87d309720114b12837285530b74006807500de4e9c1c783d33056133c1f286270552074cbd982db03020c0435c8ecb1e1a421c06b84c31ce90c060e981570602164c0f7860d11e6160c0fe89f486031bcc26184a31a662e9420d8c6c8553074cbd98f13094601c415487d285bb0034267807500de0b7426783d3071e0f940ab97b305b64e9c1808045210e0dcc1fb84eb063e3e347a481bb089257841dc431f87a660ac35c819514e2303c479819e86033e840ca944f0dcd0b761c797b305b63a8474e8ea70d725f0437984c31a2234cc55686990e110ac65df8f088553203425c915f03de587427592ef1dc1099e1bd8abb27b6018a127c3a30771033e322873f0b6a4e6a05ec8a9015f46548a881ef255202f4593407983a618e4379846880df00349528074801b01d4006806f009601e47cb80af0a3e507484440af80de003403c8f97009601d489080af22020f0492492ec815f44841c793bd22520b6c0ca86b90c7649f460787c7033e1ee496992ee80f301d41e6806f0096003403c82fd0c8e0e5428f92c1241612ec05783c50096033c20a921f10be218c44387c90fc250e40f4824f088e126416e96e2849f42bc84040cfa0f616c4a0d40af9f0a0ccc7ad4079878a01bc00680af019e01e48829133243d03968ab921e819f01bc00680af078a012c7c2921f10c61f8447140af80ea01bc025800d071e4ef416d80af006e423403c8e83222e034482780cf056102be7ce8fa50d7218ec13b8d0080df003478b8075079a003405782fd0c8e0e5428f83e5241604747518f051e1e3b7402a803d01a201ba057c00d00ea3a8c0578f052692216c43187cd10121f842ff40af871e35f478e93bd1e4a130435c80e51e1e011484383f7015e033c36040af9d9a128c93f80ae81cb0e3c9de82db09aa0394ab7819f184d003603a800d049e0c0413382a90096147c99f87cb0f9e4544926831f22b242bc355431fa15e41da180c24f001a099c180867908d90c06006824f04ce0aa65df8f0083531ae431a84c1035209e2127c07505fa01d4006826703a60e3c9de82a9049e4cfc33c87d30fa2449425c918d09861bcc9c8938109d60e8ca1d9556849f074c78a8f1b09860c0476c824f0a890c063798d77071e4bbc27585d7019e128a154c2a90cf2423488742a9a11a3c2a133c7970019093e8a482a881cb0f441c7982b09aa093a006c075079a03941338647072a318c1f28301001a3e6a180c07504ce0bf41ca83cd0c8e0f940728c630a3e55ec0068f891d4e3d7c2d09348801b118431c86f300190bf62a0834e84cf0bf47ca863704ce0bf47ca80e508c201d41e6838f277a3a7c7cd804b25c61bcc18f83011ead0c7e15488ab215d0c1e379847c85fb0bf4abd8b0b01c90bf60728075071e4ef4b0582fc860307b4977858b1a0e149c13f42fd897a111c7508ea70c6e1bccbe088208553073443640e580ea0f340728647072a147c631920b1eaa3e4c7c586391d3a0f142b040e580ea03947ca8f8b0c6e4234133cf810782015474f819503765802072c075078a039415482671efe487c45d886284cf01d41e684d504ce498c9a6840701e246c4bee950705d20f84300426789aa01d41e6864904ce067c9a68407008a03c445c92872a0e135c2868b1e84cf099c03a804706ea078c12992aa85530e3c84693bd05520b6e59691a12aad0aa67c98f8d04f3418413bc3e3027503961e68e9d1a9e353426a80e51d2609dc2be8e9a84ef))) (q (ReplayFast.packedGroup 6 0x47cb40818189421baa0a9c5b90c860f342679519296a0e5c1e785ef093e0a5cab381532e7a190c97984cf079a16e40c08151012e0ca469d4181899e190ca5a83970b720f34ab3812908da1d24bf5817f871a2cbcbf7933c82a7010cbc786f4818f06040a981a102fe065c0ce826b01de047c8f180c684d706740bf8197041600348bd81b30342054c0c083cd0c8616e411983f7166e4e8413581db060a472c245827b904a48a4059907305463bf2119c06b0032009c04d809502520c148e586bb128d0676006817f02a6065c0d0818103fe0e5c321871b033a047c09187ad0e82031c35f838d03fb07f416c40c780d60064013800d22f606cc37681ff072e0f3432185b916561b8404c838115ce187c61681e9018e12f414090e1209a030478a40c7a08a42c4063910e833b00340c081ff072e05fc8bd83cd032e054c38d81dd214a1c4c383820b00d600a400c81a10c8616e4ab3978f0cee067435f838d02ba209435b8ae71e8e0ce411984bd1dca182c01d86b284671b5c553415d914e05720cec06b00520064010802701360fd45738381185a0ce44a34197801a05fc8bd81a102a606040ff8397079a190c2dc8297033a0d1c1c084951656047c0068153034205fc8bd83cd058216e414b8081030206740ff83970c860d1c1c1801f03ba06840a9800d079a0b042dc8297010205fc8bd8181033a07fc1cb8643068e0e0c00f8381165602ec090809b006a067c5979415022a04a422281b30dda0bcc0cb82330b96130c56a942909463a62119c4412852089477e401f8086076c00f91e3013506761e682c103fe0e5c38d8713003a0ae20a8c19d165500ce08a933d0ce608c200ec5b9079a0a5c321956700864294019823302a2462400e417f8342054c006818103fe0e5c32185ed0d2e09ec0bf82f9057a197419e82b885f303bc08f812323c61c048e586de857b01ac321847d0252472c15e91ff23c61aec89a97d4857b1c3c19a830a82ff17b432185b9079a559c14b82c1068e02048f6865d01de010c122825302fe4c1c04d427b82a61a5c00685ed034206040ff8397079a190c2dc956707a61c6c3a0827b00320ae412982bd0d7e0e340fe933d05b307bc26242bd82a61a5c00683cd03021c6c0ff8397034209ec15c85110e0e190c2dc95670bda00641298677076a0f4c3c5942f0702187c2aa817705632644109c6810432084c4e6427b83fe0f4c3a087070e361a5c1cb82b90b720f3414b86970bda190cab380430a222264129817f0cee4cf498386fe8343054c006818103fe0e5c1e686430b72559c07887190e4a1c7c386827b22f606cc0d097dd04d607741fb84012396429433b8db52452397a0d0c70d0e3e1c641e686430b72559c14b82d9089e11ec1a380bb0d1644d42a381a10cee2cbcbc297ee84f71c3438f87250e3207fc1cb83cd0c8616e4ab385ed04f60a5c8b182b90032100412995d884f7113c1a384e30cba19dc021825282a700340c081ff072e0f3432185b92a3217bc0d984eb0562127c15e80d301c603bc08f812302a6472c0ee86e90d6203fc0af82cf04f612f4b23946721cd054e0ff83cd0c8616e414b83470ab65bec1c080430a46054c5958b3700650af62dc8643079a54642f782b1093e0af409482f8857b16e432183cd2a3217bc158849f08d201ac8e584ab166e5cf419a81db057912ae00c802725e6264404d815f093b5054214ca8d085111a615886430b7217bc1e68297093a190c2dc83cd2ace54642f782b1052e07fc1cb849f068e152c271838109562cac05c80bb022a531cb7e84690ab618fc23644698c8616e41e68297068e0e0c2f784e30a96559c02185232f1e156401986e904de1d1c23444ab83b65524b9e855b0a5e020459586650fd9127e3d783490696048c09494c7104a025c14b849d8d3a2bba158c6430b7217bc0ff839701e21234b818409076a12741a382b10c951276078970308a20ed432185b90bde54641e6832f03ba010c288815300650606092818089173e847af84f91ef90be632183cd0b720ca4ab3847d2a925cf45d98d130c36138c17c4181801a136426a83cd0c8616e40c0917b0bde04ac2458491104a025c14b84958d322bba248c30503b9122e021802d23c6025c04a91dd004e0b020c0c4d909aa0f3432185b907be04ac23e85f52e7a060404b85550d3e151c297447d879a190c0218523168609140af951923da2cdca2682c088db190c2dc83cd168e344c30d85470cba14bca8c869f14ca0c3c0ee44698c8654640a382bd82be03fc35d82bc8617076c18542f986420be404b44638c8652d4c07873f058e0a4a220cf5f0fe63a9a218d0fd1f26557486f442b8e7e18843664429973208645c5425f84be155220ec3cd0c8616e42c0858d051a016c8a985ee8837106c30c85850419106e8e9834700b60a5ca8b895d12762564424893e87ff04a459543d38c8616e41e6829307470b1c1bdc6210f590dd635c863b18710d960ee86430b7217bc9de839709b20f341a487af0d2214bc35086c8863f184418f433d879a190c2dc861b00b654e219ad1d32c862d1a118d40304620322199c785063f160414642c78e260f3432185b90f0a1b245a38d13199900ceab38297113215541c18033058e1cda15cc3cd0c8616e40ee917b0cba14bc2aa86710d150ac632195190b7217bc0b083cd2ace) (q (ReplayFast.packedGroup 6 0x16c044808b166e1a645b28df1274212cc077811b022a042c4128241060a09bc1238177012b1a04109897d042e2682045c6430342047c094823322f616441584089876a03c4a0580c7080208bc13092912b4e209202dc035076a003400f808d0b7201e42678643304e0b341e695190bde06cc28c851503ba54a4077805b07ee37c425980f7023604544b286b70862110491480d72071016e01a800d003e190ca8c808d0b7217bc28c81dd01de54a426794b50b2206cc1da8079304e0f340d089910252472c2148430806b003400f84cf0c860234c1383cd0b720a5c165831500b6022c24a803501de047c09191ed094245ec35e90bd028206cc21882251f1100d600685b9079a0a5c00f82cb0116125402d8315006a04a404b82fb23b900d600685b9079a0a5c00f82cb0116125402d8271062a023426798270c86559c0a880b90176567c34a80350e5647b4332826f0a86187c0bb859c806b00342dc801f04e20f3418a808d0c86559c01a96f904d900d6006808b0e420234178801f0c86133c2dc83cd052e0b2c24a8151304e02ec376805b088a06cc09096fd050e0bb429c8089006a025456a8d9528b6390a04ac4c31c5236243438db48117003400f85b904e20f3418a84cf0c8652d404695670bde15dc12f920c8113398c6cf955d1c8d016e16585b9079a0a5c2678643296a559c2f8873f0d9a0a4c689834b068a048c094849506425a3a00fc00d011a190c2dc83cd2ace007c01080292c5a0a1c04481ff0116016c0cb91cb0162031c04a83f7166e4e8407782f1067a11042bb917b03660c1413d4095876a01ac00c80270342047c0548233012a5f5412d86ba818f03c438f870d25f65f72058c25d1cde545c85e405b8116003404481ff079a023400f80212c5a0ed432185b92a3217bc0d985190aee0774146805b0aaa03bc3a782692e0619b459b842516ce5f540948a8d239610c2045c00d011202341e6801f0c8600a414380212c5a0ed40358019004e16e4ab3808b0e361c6438387130dd2065c3d68741033a0fdc5348b6502a6031c08f8111011e02c448185ed2d4a07720cec3b50032009c0ce811f03431b840d08a890876245a0d0c6ad086a24a20ced78f012a19da0cbc2390c41054e1e686430b7206cc39c917b28ae13ac28c884d06c232ea063c06b018e054c25e8f4703032564217894a82a7054c914860a82a73dfc7a2857d1f15031e035894f144a2a445228f47082a0aec3944095812a02a4a17408b879a190c2dc95190bde1ebc244849e8113023400f80212c5a006401383df024a04ac04a8a69122500ce8e98a6914be24a4487890b109224b200fc00d011a0f3432185b9052e11141c38419018e1bb4160818103fe065c24a80811656047c05c8033068e150c2bb805f22f6007c0d98491013600d40458089044a591c56a4089811600340c085b9079a0a5c04683870832031c0cb8495165604541608081023e00cc0ff8643068e15dc8bd8089019206cc09488cd0b86050420d815324b2128a0a9cf411eea38747b841418d7a054a045c00d011a16e41e68297070e031c0c081ff032e00cc24a84191656047c1608081022a190c1a3857722f6150c04480c92ace117c33a933d03661614597812908621af419b808b098243d47c5955d21ad022e0f78c9b0432320a044c62323a62d1a019c00d030216e41e68297011a0e1c20c80c7032e12545958129017602e408f82c10102190cab3837b0e361c4c3a0803308be19d499e85430c3e02240bb80430116167459781dd09d60504140819d097a1bbc37d419d8c16304c9808f648067045408f86430b720f34ab380330462461c1434197801a16e41e68297070e106432195670e3211ec1a38b2b0a7a04a49fa825d2a2e1af485e8e6e830300341e680c705821bb42dc8297011a0e1c20c84450c86559c25d84d509b2125404083470a7a05fc1ef812f0256025c04a822f0d36477401a804328060c146308c1315aa1c0c0da86cb0c823d420bfc0e301de077a0a9d0bd21a9031e00685b9079a0a5c04686432a3217bc28c80c703fe15dc30f834706b24992063c08d001a190c2dc85ef079a0a5c26c83470aee04bc2bc8387018e021c19b81ef0865031e00684d9011a190c2dc85ef0a3213aca8c81b3079a051c85e84411e12519c86a408d801a190c2dc83cd2ace031c26794b5072e054c0138019076a1a943a2873f02fe06040cb80f10119065e34c858316ca37c49d084b3071a0454085824104dd02361e684cf0c8652d42dc83b50d4a0084200808d104a08bc12884a5246212bc98b408daa520f342678643296a16e41da86a5104e1cfc01480190252045404691cb263603fc1c082c50c3e15542f681dd02ee05a20c0c17f099e190ca5a8397079a16e41da86a50e7e1d1400c802722c6411c0c0811f1c0202620c0c3b522c6006401386430b720f34ab382332f1e02548bd95d90252067c158417f899e190c1e685b9076a54642f7817f0d3a060407881111be212ca0c0c6430b7217bc34e84cf296a0e5c1e686a50e7e496cb9e8df12b4e11f20bfc3b50032009c8b1817f01de047c84d81dc82ff00640138095025212aa0a9c4cf0c8652d41cb85b9079a559c14b83cf02a612540c0811f09521a541c6933d114e5e3c021869502fd054e2dc8271099e190ca5a8397079e0f3414b85ef02a6) (ReplayFast.packedGroup 6 0x58f4b189118813f000400683c924160e4c0498f231ede44b2049d63f09190246b188f1e810b00d41e4800d00023dec7d1806f1f220fec752804b2ffe00eca7186851f3e213442988571eba0e4c8c687c926a602cc0458f99274e3d2c22483b91f4e0214019c34901de091401987ae81170d4425e84472e222b542e28cf2810b5ac47b6406f87920034000920b07263a94bff8f9e806b0f8c01a800d0002133c26c84d500de021486e90ef21e618e437983df1a05021ea1288632691021601f800d00020214b1e91270ff6442a042c00d000217aa037c00d00023e447bd8fa31f323e9c7c386f30fc900d61f184bb001a000426784d909aa0f2400e8035004208041ef812f024a04ac08e83890aa601bc86e90ef21e632ac3798639194d00d625d8001001a133c26c84d5003a0f241ef812f024a04ac08e874b00de00d4879406f801a000403783fb16f258f482991310e62051c6328091006501be0068001223e00d60a394310067025c3498ccf2a962d0a013c00d000243bc33c90ea803b3e447bd8ea51f463e647d383fb007601ba006c00d004e0f3400e80332302016c2dc83cd230207fc1c786430bde148432f86c88067190c2dc84d92f3244ecbb98019003d009e00e800d079a190c2dc8033010e07fc8c0838f0116023401a80850032027c8bd929915fa006432183cd03fe460404f929922f60ed401385b9071e023495293a1060a100c16a8092813f14942f68369033e06844c88129042502162dc8643079a46040ff838f011a02248bd808515fa4b12042c1ff011245ec2dc9795079a50fc3219181071e023404f836b274214e419182ff060a067c042826524561a52042d567010a04c414d84ad02160b22042d567010a02e405d933d02f6140a04fc1ff258a02261c786430b720f34ab3836d0a72572201ac00d0b72190c1e68033003a021c8c081ff071e02340458615006a02248bd811f15fa0682046c66b0db255b2044c00d010e00d408f801d03fe0e3c01983cd0b7250fc16080a7011900d6006808b079a190c00e808703fe0e3c01991810b7218548bd81b30112006403581972532472c534809f269a1aec19183050882209401a876909450226006803301160f34321801d010e07fc1c791810b7218548bd943f05820d1c27380a701124b12053c00d079a0074043918103fe0e3c04586430b7250fc019861522f61c9423d93c903b9022e00683cd0c8616e42158033001a1c1c38c871b003a021c0ff838f079a460432185b92ace022c08f81230f5a02348c1943f03420da4534917b03ba4d0c9b484e903360b62046c4191656038c983408b80660034383871b003a021c0ff838f079a460432185b92ace022c00c8029032e1eb4046836914d245ec0ee934326d213a40cd854902ba0b6204fc181129d02360138776811700cc00687070e321c6c00e808703fe0e3c1e686430b72559ca1f808b011a4c1c1b580810a72029c9b4834b068a04a404f9458814f1c1c38c85b9079a50fc04081ff06d64c1c1f6917b0e36190c3d68741094a077404fc6430b720f34ab396bd084e05140c1810501910236006801d0066021c962808b83fe0e3c2dc83cd287e1c1c38d86432ace0db41b4853929620fcc3bb4087806600740068643003e006489d83df285a0dcc09785ed033e025200fc4d9099e13541e685b9287e0b04043812f024a022ca1a83cd0c8616e428b801e8117190c1a385b9079a559c2a394350a4217b48f696f9280652c498383ef2aed021e26c8643099e16e41e6943f068e13541c783950c2a021c33487532ada15441319516810f16e432183cd09aa133c26c943f071e0e5430a917b068e139c160808701134e84983836b01020c142ac809f0126029c02f408789b2133c1e68643071e16e41ca8615258900ce00e800d0c8616e41e695672a3217bcbb98525006607fc1c7836d06d24bcc58f84ff010e0ed40d08991090a047c094849c810f50fc29c86e32c0a1d3c20c83ff0f5d00ce00e800d0c8616e42f7850f0a421494bb99519079a170c26784d9010e00640ee83df183204bc092812b011200cc58f4089803200841e683890f420bbc5388a751442212451e4087801a007432185b90bde1494a8c81dd001a16e432183cd2ace007426a84cf09b250fc2f79773003e04bc092908708060fdc1c7844509761494a8c81b30c2654fc46586e3028e110401a948f01ae128c80f8c3b20a100d688a904b1e2650541e280fd006e312a00fcb1f09fe021a00ec00d079a190c2dc801f003a009c00c80890d1e00d40ff805b0b020ccc3014089803a0064013801f001a190c2dc85ef0d2200d40ff858d2fc61b2460888250132095c12a80f1199e07f203cc4bd059d00d626c8fdb28620494049401d803e00341e685b9052e007434782c1006a07fc03c82cb08c62bbc18f833301de50c4921809680f3003400f85b9079a0a5c00e82c1006a07fc20e805b858e603a01ac68f09aa133c26c8fdb2e2a2bbc0bf8096803b16e41e682970c8654642f78691006a2bbc02d81ff0b1a5f8cc07846307a630441cb80970e760074071855a80b7190c2dc84cf09b25e642ba8346806b190c2dc85ef0d2254641e6829709aa1134905848d08a210741cb8b2d003a0d9200fc00d0c8616e41e69567011a007c26794b5304e00d4013801900520ed403c82870b06))))) (q (q (q (ReplayFast.packedGroup 6 0xcc896851f006a424a019c00d000200547d18033223600bc2478f23032a046c9a74033a11a0072017c00d000200547d18f230096007489380332216487c2be885b10c6414c9aa87cd0fc2446ca1c802f034e4a12019c001001a00548938fa31e4600dc0258e8b003a0f24019851f18c6424c8988053223603440ea905300ba126a029c0150002003400e851f21260f241c78f231f46482c31380358316467a019c001001a005489383c51f463c8c01b801d225a13ec849818f189603f4829806b004500560198053006a133c00e8015072a52d4313933f0fa612e4022962529d9014e00e80150a3e00cc00680011dbe075ca8887d3101a04d4a5f4035803a005428f8033001a0004029804b00de0114a76851b0a164cfc3e5915110b200d407b807d001a0004ac7921f208239ac73688ce80fb5074845406f872a003400083c918c660ac022908d210e53b41fb840b09d6142c0e9933f0fa61f2c25c915100de44ac9c8911280df0034000958f158603dc037966b1d1e233c82b406f9cee233c8244055a31e5202029c05300650056019800d0002005402a8679177e441a02ac015003a00cc037838f008a0dcc27584cf071e52d431395d6802b0074019806f0002003400a8d851e3e074c31b807d1e0e0d4c1e08055254a4e9c7888ecf0946112406180f900e203ec3e987cb0fa21ee48a88859105e46348ac9593054a16a42d581f308261be42e388c903321ecc0c9857080fb00040068f1f0c6e00cc0e9801d00de0e3c022908d274e0dcc78884eb09465294038406f80a6003400086792246074c1e286a71009014e00680010f2e3c6201ac00d00022b0ca6691028067007400680011d4a0114019851f29da1cbc7ae4033801a00040198ea4804701141c783c9210e0094011805280670c047cf40318e1623a2013c00d00023e1c9a48f98803b007400680010066009c01890ef1df64cfc3e8918d03a6012c86e86ed283a496483880b30b0e010c81b92cd2ba25aba018c6ed001a000401a80ad006100d6000800d01761bb4000800d007e1edcc1a81d32c621f4c3e7822524524c0488c883d249a3c4484183f709d60e4c9a99565008602cc21b8187259a1d0cacd872d216a380c2c7823709b21e6c6794031a216446c3f2811e804f0074019800d000200c48778efb006e009c86993210f962164b7a934921c9009e00e8001001a00cc0188efb006e43bc3768035004d00c60068001006201bc8858f2324d2021c893406f81e2000400684d5306a074c3e5922910b20fdca099509018e032492c9725220500c6000800d00623c8c025941d21265ebc89383c50002003474680f107ce041c82940318dda0f2401f8031241600d631380f48063000400684d507260244018963f281500c60e9807d0061007600e8627001a000401a8f911ef63e8c01986ed1d4a59cca71401d801a000401a8f911ef63e8c6d8801d1f0e0f0402a80b11f324e9c2408f4a803b000400680351f223dec7d180330dda3a9400e804b0076538cad8884d1f3e0e4c0458f99274e3d2c22480af2a85007626784d9003900d600680011f463dec01980351f0e3a94000800d00762afc7ae80f1008601bc0fc8f9880df00040068055269215f442d88631e96213c3e48cf0806b00040068db30dda01bc3138ea5157e3d7408380f11e9608040f792b1017a15fa019c0350066027c04995a50c4e0034000808521ba3bec99f86790fa643ac25c86512d2e43ca042c00d00021f9c81b8efb006e4c843e591512b1e02148724093813e00d404980a7001a000405d40a7800200343f39053007e3c8c24680f107ee496c1b19127187e2132049c09f006a024c05380ad807e00340008104814f00d4019809f012600fc0068001014e1edcc1a81d32c624c043e79229044a4464275924d07ee3c4484186512aca4d4c0c380b3086e10e4b67959a813f00cc00680011ef636c47d180ad1f0e027c7c883fb01623e649d38f4b08923a94a7197ff10a63e7c8c6865107723e9a058c0550002003400a80dc813f003400080ad1f0e00d404f40ad801a00047d18f7b006600d40568f911d4a5ffc7cf83930ca23e9c379859a815b000400683c902ae3a94bff8f9f157e0e4c3288f5d091a03c492d80ac806700d4000800d006602c408590ef177e434a085c00d000200fc085910b022a446c3fd811fa8f2046e06b84a6822b003400087e724d2414c2be912682170004006803f01260416c1a81d30f961f3c914822510b2493478895a321f503260068001306a074c3e5876310b203f490f9040818f00340008f071d9e15f478c40b1806600d400680011ef63e8c7c38351078202c47c88ea52dba538c7cc884d10ae0f2c8a888590f9254ecae1840f082e55147a58449105e16a41f2800d00023dec752803b1f0e0f046d88015072e155c9a0956501f606240c840b1801a000404fc7e71e9615f47cc808581e22432019c035001a00041e48085013e43bc77d80270cf243ac1c9803726421f448c687cf249a1f2c8a881d30002003486e804b24b2559485780b320e202c487293a7206e5efc0b290f300664282058c4bd2872083c67940278792482c1c98026813f0034000809f016202ee7919427223502c604f80a72c7a02c205cc16d074d02c600680011e22074c914930124b210dc67b85c919e5029e000800d0726) (ReplayFast.packedGroup 6 0x46e7428780023ab213dc0011aa909c60008d5684df00047de426d80023aaa135c0011e7509a60008f3684cf0004748426580023cf2131c0011b1d09860008fb484bf00047fc425d80023ffa12dc0011e5d095e0008f3884ab000479a425380024012123c001202509060008ffc847300047e7423380023f52118c0011f9908660008fe8842f00047f3420f80023aba0fec0011fd907ee000900083f3000475a41f380023f820f7c0011fed077e000900283ab000480341b780023f720dac0011fdd069e0008ff483430004807419d8002402a0cdc0011d6d0666000900c832700047f1419180023caa0c1c0011f9106060008fc682ff00047e5417d80023efa0bdc0011f8105de000901082e3000475e416d80023f7a0b3c0011f8505760008dc082a700046f241518002354a0a5c0011bb105160008dfa828700046fa41418002377a09cc0011bf904de0008dd2826b00046ea412b8002370a090c0011b95047e0008de0823700046c641158002378a085c0011bf104160008df2820300046a840fd83a649c42ec40fb916e0d0a07cc6370ae5012e1a983bd0095025e094809681bb1fac3f4880d0fa235e4a9e40a9884a02a420f8a6904b2198c363974281a31c641d583a91cd206cc2cb40c9882a5d6446c40c780023aca061c633067e321205ec87911525c149f99480817719341ca8354813f169c04f40b189e65c02057c4cf211d02b6022806b258a421c29c94b2814f13541d6409f8c564c92025c1c70095024e00090088123217c443839881171124a25408788960f62008c3c300210216316821f281e4c7a041c24503e218b425c8819101a458410e916b09d659ba002c195010600147e9408383e218c40ca821d1fa6205403ec00b249d01be0f8884b000606b2029c18b00724934400814a802706e401b83c3088e512ca08801327a5012e2d694d0806b16e4ab38528806701ac996845b08ba01fc1e886430b72559c02190a52bb2500c0a185ee80571504080828c802f0c2400b401d839e18ecafb401b81c6020a00ac23126e500361a893708003005400d801d2cda00cc0258037000250a4a004001803a00cc01b945b003a00d49d3801500360034019802b006e000473681ef20820a440d690aa806b00cc00e803728b600040068033002a006cb36802b003a00dc88386b3220500ae00a801b2cda01140068001071e0f24843802506e6100c28784e508420d540ab966d071e50b41e483770ee600ac0174033803a00340008033006a3c1c1ab8ede806b00cc00a801b003a003400093dd1b0e3c1c788829111fe4f42019c01b008a007400a800d00020e3c1e4908d210e50b41b980271b063c441fb84031dbe3c9c465803d0986128c76784492a8e11c2013c64f276d00760068001003a00cc000800d002a006c00e8db31b5e59b47cf8195005e3e1c1e086c5004e1494a1693c905220f842018f6d28c606dc0be88ef0bde3e9c3ed870710ba4da4ae18535084d00beb368045071e0f24843942d06e6100c0cf94b1131a0c5401140278036005400680011b6636bc7c884d5080e498c9a680f126525f74775401d801a0004752401b805e0034000801b004e007401b8015195606e4a2d880521a60f1487284cf274e609c81b90eb01ae2ce2017c01b004e509c00e4027801a00047bd801b003a012c0068001004e1a147ae402780360074a7188570f9221348a88855101a0fec01d8015001a000459e9353168202cc021802d03de3db44728b27036e4a3c07b87311e95006e00e8027003600bc00680010fe641c2017c04b001a0004017941d210500be025800d00021354017941d20fa49a4845921f0afa216cbde901c805f13540258015001a00041e49827283a50a47128e2700ee49f49a7847f167a1f0480e83f722a20354a05978727ce0a0200dc027002a0034000801b1cba396c86e8cab09aa03c4100806f05be40dc017864d0a32609c24190d30b2a4282017d0f3005e43aa00dc01d004e00dc00680010086006c73c81ef03725044402915528ce48a492c87d3073a04dc09c868907ee0fe405980b7016a203495192cd0542412200dc015001a03c4029801b281653c492d84010845006e00a84d500a603c4021803709ae4ff43e187d926a655940598187032a06e401a92290c9a14641fb9731003650c45954035801a000401a406f81e2114c03f974128f5014e07884d5008600dc00a83c9304e014c226940b24b65b6c94083f708021c343e192292aca06cc0c382532bb2059a029c01509aa609c006803700024ff43e187d92aca065401ad1230d4e50e2013c027003a003400080338fe63d72013c015001a00047c88db31b5e135407882df040207bc019864d304e05c47c388ef0fb621740139593079611340fd40339f4e3e7c017c36f0c761ae464883e1194900760068001003a3bec76f8ea5005e1954788402f801a00047528efb003a3b7c00a84d50a8a51ac3e58f1f10b2609c783934924d23c6200ec00d00023bec752803f03de06e4a2e94111e0e1f2c8a8801d044a3c4200ec00d00023a946c38015020e3b3ca3b81ad1e3254a47764015801a000400a8fa31e46012c01b802f091e00cc88583c1003a446c25380d708925e443e587cf0fa22164926918d04cd007601792a5003900ce01784cf001a000400a8fa31e4600741c794b50c4e)) (q (ReplayFast.packedGroup 6 0x9ac32185b9007214942f7832327920f3428f95c1011a4e84351826904ce065415c82a509e202f412a8a69032e105460e8cbf19a6055415b8cb2817b0f34266873f184a1884a9640878082016413586430b7200e429285ef06464f241e6851f2b8202349d0805b060212f4215825480b300e402c8269010e096cae082a51dce099a043c05904d218c42fc804106020fec133819529c6213442b87c9010e0994327820103e20b945f58c97191e09548e184cd194a326c21d92f6810f0104180826729c6214c43b88550f72206402c8269032a0fec31880390d72110c2b880b309d600b415c837b03e2086a02cc267007216cc02083010a3e096c1a894e3109a214442c82e504aa0f2c2679827054a0efc3dd8867081e1124aa282d48083118405e808701f201041e68059015e00e408d826307be4aaa07cc3cd241502be1cb920a810f0164152804104d2099c01c8649032a02bcb308089010e07b412a8397180d02be32482650c86095c02c82a5008209a4133803902361ae41f08a7107c655e413b825b04aa011c1958370814b0f841f18cf4810f107c212866304b21b2202cd08d04b6021c02c826681132cb4b28949880b301041348059286e099412b863b0d720b2c321980f15a5021e133804104d2423412d805904ca18ec0ca80870d72190c12b84f328a2464a02cc04104d200e408d826301e20b7c02c4087808209a40ca825504ca18ec26086b909aa0ad2020c03908c2029413590a30c8e01040c3811b04c6021c12b81850b7214642f787190e1a1c7c00c802902d2099433b943109aa1d448e5408784ce1184052826b010e005c15240878b5a022426a87e701e20b5492d808704a902262e1803908c2029413590a30236098c044844f08b210045a684d322c502262e1803908c2029413590a30c8e0f3402081870236098c0299609030e19dc95c82c10db218840f1821280a71c8c813404184ce00e428f825b007601041c982a500a201943e187c1109e216490f825500765cea020c46109aa4b0405e4039808209a40c8803904aa014c1528267047a487a020c04101120c02020c0411502096a044c04104b6014c152803904aa59b412b85ad2dc6099a01cc04104b600e404480af04d502260c8804104b600e405d8257039a08fc13280a50ef65c3a01cc053054a06441348039048609aa01cc267032209a40c680890072067c0de825704d203e40c841bd8be20dd2044c08906020294135819105720f2c020825b089a06f4263908f04d2046c13181dd031a072412b84f50c6e079c15f92c30b7e14ac0cf8bdc83cf26f44e6959712f9072616586432f260a144e640898572010412d8053054a064411383f704ce01149628371072a09a40c7819f0392079c0ee824312fa022413541e783220ae40e4846104ae079c8df8be2869f534c2f485db12fa50fa113c2b90082096c02982a50322133c1338051215e1f0c922822704ae1cf49728269211e09aa113c19100a60a9402890af0f8e20643e1887b031600e40e4804104b602ec13496c3044e09ac13282cd074e1cfc16a8293089203649df432588ce0b520a3c3ab04a901060c8826700a60a9402094c904ad010602085b90c86014c152826700a20f340c890af0d0a1f0418088590d52487c16a8255057e54a40ee837b0dd20fc415c404184d606440208053054a02949b688570f9245c41334053864a0c04029825b0322099c01c83c9069e0e4c1bc864d304e009c1aa84bb025e099412a844729c60fec3428ad510a601243768877071258b42078553087a1ad40a3437984ae014c12d8325060217040c8434f8322014c12d8d8104d10c96029825b04ce0644192826900b20644029825b064a0d3c0cf826704d2063c26a864303fe2d441ba87192f260a4c0ee874123ea0cbc0798349061f58ac18743758c8609a4132980f06e90d3e23080bc864b13541e483932582545413595c504ad0a1631d826480a70644133805302360c94135839104d2063c1c796d9033e0a12192c05308c2029205ec0a504d5014e0c8830100a6099c1e493a518c6095c1328639017a191c0e8826a817b0f246318265071e0d5412a834f05fa14d413585a7078602f439a860480a70e3c13383c9032209a40c78053033e009c142405384ae09a40c884f504ce063c1c7819f039a18dc33f82850c9209ac514805311590a16134838f05b65f141324059a86e095a02bc415077a0fec25e8447109a214c42c887310ee463446c837906fa126421e843f08de002402b8059064a1b3c33d8285288221a441984e10cb50eaeb6e8266874f556c132439d8c7203d2000c0010c790e6600088a0871b00043cf438380021efa1c0c0010fad0dee00084c886db00042fb436b80023eea0a6c00102990d960008dd086c300049cb4359800237b21abc0011bd10d2e0008dea868b00046f7433d8002372219cc0011bb50cde0008fb8866b000475c433380023aea194c0011ff50c7e0008fae861700046ee41038002040a184c0011fe10c160008fe48603000479942ff8002375a17dc0011b8d0be60008dc485e700047f942ef80023f6216cc0011f550b560008f28859f00047db42c980023aa2163c0011f590b160008fb2857b00047d842bb8002379a15cc0011e590ac60008fd0854b000479842a380023732150c0011d610a6e0008fea851b) (q (ReplayFast.packedGroup 6 0x18ec0b884d904ea265c25e80c681930f3432185b92ace032406cc151018e1c94c1440c986460f34251826d01b205c4631871b019255aa06cc32304da20b43e8918d0b72190c94e86ed0bde5dcc064c4eb28e6066a060d62f03665614b6a87cf076621441ea85ee817b22fc1a140b18eaa1bcc31a86b90d860f1a04dc44d098e5b5202bc05726dd01060ca93f10bce010204cd57d0cce45ea046c11505f258c41a54087877a230a040c03725ea03ac0d34079897a0f2c01c84c303aa0f2403c81df0c9e02040d981cf1cd21c6c1404081807207f40fc93f1250a07ec3e7885129c659b40f9407987960f341298039079207f40fc81d30c5a169c01b8295267d01d695281f880b30ef4064404180a2140201cc03900b2095c03a826b00f20a94020825b0a3e1b44134404184ce01041808079054a0eac12a807504d6016412b8507274e0b5203cc07504d6016412b803900f2096c28f826904ce06ec002407980b2095c03a826b0b4e0104180803900f209a4279828910aa12e42e880b12d8a099437686fd03660ae412295dc80f30e4c1e482670102095404382650ca201e2043c0410602538c429918d07f6016412b83b9088a1124a7e82d48103010418080752a5e09aa03cc4cd07c901d602c825700820c0401c80790a3e096c04082650de6021c15282671c6a00ec02083010976133c03a8254810f00e403c851f04b601041808087099e051a043c05904ae0104180808104ca1bcc01c80790a3e096c1e6826707f6538c1d584c30076213412a887f10b20e6c22483252a75020601c80790a3e096c323805904ae010418082670102021c15283ab04aa49749b082d506925ac415c408789b238d2040c4d900f2020471a82a4810302041a482b90dda01e413380390a3e096c02083010756030412a925d05a90206376803900f2147c12d8267007613643aa864700820c0402c8257037616b471a82a5074e5a3427596e304aa497436682d50b32160422480c12176550c15c86bf11f901e613483cd00b2095c01c811b04c618dc03c864909b2020402393bd071e099c1528195010e13ac168809b080a026440a924d0119026e1528041060209545349018813319241e6873f11a655b40f4813d04421dfc19d86cc811b014432483cd10ba229490f82550e7e186c29a92dd06fd021e133819500b2095c31b8087115a493445280670ae210e421d820306d234a2043c05922be095a040c05904ae18dc020830104b613ccb08828880f309a4020830100b2095c132807904b613cc14483fb10aa214c25c918d049e174203cc26904ca1ae402083010986016412b86f3007207b403c8527078e1c7413f8a7107ba2ab203cc2d125de02041ee8aad00f234ca040cad31a5a3504160958080f31a6413f405980b209ac2dc864300820c0402f825b00f21a341528081059a051a040c2d500720164135807905e20ae4020830101b2112432185b90a3217bc376805f011a096a03cc05904d616e432183cd007209a4043807922f6076c15c809905aa1ba414f8081052e082c4c28567145d020601c805904d601e48bd81db05720104180809905aa036432183cd010e1ba42dc85ef04d2026c05e868f0102048c28e40bd80b209ac32185b90bde1b741da803922f6076c15c804105aa098c08d83cd0dd21cac33b82ed07de095426c829f00820c0406c8267032a2fec5a98bf90222124c5dc409b8b72190c1e687532df6133439f83a2813300e402c826b00f245ec0ed86430b7217bc131811b079a021c134805f04b60104180806b059a0a5c1608255032e1a8c0409403214a0eac152408180720164135917b03b60ae432185b90bde1c4c34d868f04ca18ec19f87a319be15a466e407980b209ac2dc83cd0072046c13185110a461d6401c85230a22046c02c826b079a021c1348041060216e432182d5013654640d981db02c2057c15c86e901b20a7c05e829705da095417182650102136403c4081879a188439d8129260e020404c40bd9402261451786210ad65854519409b8072016413583cd010e16e432180430bda026c8c1829702c6025412886208137010418082d508921bb42f680390086098c08d805904d60f3404385b90c861b7437a8197260e020404d8245242e0ae41bd883a8137017c12d80410602026c069808daa86099a043c03900b209ac05e86ed00be096c2dc8643079a0104180808d0abe0fec09f8087054a03b41d5825517065eca043c03900b209ac05e86430dda0234020830100be096c1fd813f0e0e4294043413f84d2099431d86b9027d02f62dc86432a3205642f7408d84d2017c02c826b0b72190c1e68041060234dc59b91b9010e0994261863b0d7234045698d2d052e125423b85ee810f017c12d805904d616e432183cd00820c0401c826304ce0c9cc0a94e32406214c1ae861f231a095490881791362229ca4280d3104a5584040932c80bf016413585b90c860f3402080392b82147c9e48525285a0c8c152826904ce17bc02d808d2742021c05e805f0aca055419398152456480c46d8b4704aa1e246904155832a0f7c613405f810e010402c826b0c8616e401c85250bde0c8c9e483cd0a3e570404693a104d2099c0ca811b04c6082c14b9369027a59d42a4805f09b2308202fc3ed0a3e0c9cc0a81c100be480c46d81a5260d02f6043804100b2) (ReplayFast.packedGroup 6 0x50ac85b946707fa5b2c0c48908813706e431d80052332519ca798241067e13ac0bd82b103b645ea04ac03900320ca42d681c7012a05b401f809b2632097a04dc0a1003209741948039012a05b431c803f038e16b426780c7267e03d43e987cf073212e4b0788510ba605ec275809b053638d4120820103e21dc43ba8c88813700fca15809b06c5028600c825d065200e404a816d0c7200fc0e385ad26f656ec904817b04be13ac0638393053603d4914942b0732026e1fb818708c9025600c80390652133c1e5825d018e00dc0e385ad26421f4c31c84b90ba613ac04783e525de05ec1c081d10c8e0902047c395071e097c97a829a803300e495a86ed0032071c952940b00520fdc914839d04310226050810280eb085c1cf8cab051612da014c03f006e083a00cc01902ee01d40148089011e0682048c28b10b5023e31981b9066a07440c0851f060a1dc419f849b2c7623ea044c1b90996023ca054029803201d40dc83cb089a0a5c0bb834b0996024c31d80890b060c442df80910c1e580c258810904c20acc01480f30246126c0f18b10805311341e592810051024622684cb0b0606e40478487090a23eca8482f50936078c96d8260811f0d2c1fb832b24520c12044c09303422cec19a4075876e00640bb834b089a132c1e59281037201d40d082010c6607c404789ad0ca6078c0f080f311f65c0c34c80e10e220fac33b8209084501d600c81b902ee01d4047864701264a9418280890d721ed44e883f711f6078a047c1b9139a078c47d83f7245201e6952830480eb06e426586270c7652d4049839500d306ac1824029a8260fac5ec4019aa5201d406683cb00d2023c00c82cb062a091c17781b9059e1d3414f832d00f100660349529012203fc17781b9003258841fb9229254a08c200cc4cb03fe190c01480192a52048c8e580892862306c2c691f101290246a948075019a01a404886430386026c19b817124a60a7c06a8123145e5eac50e87cb04225b1a04dd52900ea0334034809103860cfc04d962124a60fdc91492a505b1026e26581ff0c8600a400c95290246472c4dc80890b1a0aa40ee4091848e0b3c19f9253053e048c50e408f80d254a403a80cd2c060434047809b01220bba04dc6430625024612382cf067e494c14f81131439023e034952900ea0334265844d0596091c17781b9059e0a7c06a807902465d5c5c040758796028c15683312c0501a6a9483cb0bf208040348315011e01d405182af0212580a047c3cb089a01a414b952909964a0407f8633037207c40478c4318821774326925b188e0224091876d0eea321a047c15d089a0f2c94085df0bc6179404d87fd29ee08c203ac0cd0bf2080403a8337053e03540f880f116d501d62fc820100d201d203cc44d09960f2c940807918a2313c3be877518a6177462a40798796113414b85e5256901d60e183cb089a0a5c2fc81f1067e01d406185df187901d61e5844d052e132c94092b50bba05d42f29659162901a6a94844d00d201d40e1863303e20cfc03c89f1135a277c8f3812724b627e404782c313b101e60f8833f13b60aac4ef40758c6607c44f8864d011208cc35c89f480d301ac19b80ff01aa07c40788934807700ec9d7405f875e4592012c0690f9d007e01f81a70332007c11d934b07d213ac1fb817f16b603fc0e180bf066e035408b807300164d643e5401f834e066405e885480370fec1074011802207e49d382670036031c00881f90176066c267801f0666009499d838f051603ec15040258666099c25180bb033605c410081f127aa0c0c3af826c803f006c06382c90892099c251801103f202ec26786430b7207fc1c7801f0e7e17c4149822b050e1bb40e780710fa246349c28474803f190c0cd8171301e158a00dc0750023123c008801b07520f341e483330542007c06384d501ce1f9ca84946f23f229a420a8d2502e1007e00d83c90542105403c83cd06660ea41dd80112cda4dcc0cd80f7012251b200dc27102a20044035848f00360ecc22284532966031c01286432cda17bc0cd86ed003e12f40ff838f015a0a8453483f7082a11bc68f8d1d10fa159438240258022006c199844500d6123cb36802303361ec4150401b84e20544008806b091e50fc2dc85bd0b7617f4362801b00fe1094bdb401180be05441388011018e00941a6851f0a2e53dc0ee9172804b004406384d50592017c143844b117a066c0b8833f09821ae431d80d906660f0c39a878111ee2164439946d09320a84207802481b3190cc078d2c8023099c02f8287059204cc0e7844b00220ccc32185b92cda12f40cd80d902e21bdc1c2833f0d7218ec40f888081b312f49de838f291e01c415083f70f960ef420a92c510e612643998b208023099c02f828700220b2202fc0d90192017c06340c989aa48ca02fc0c900be0ccc24784a301d609b428f93c909f6066c1fb9471054103ae02f93d506650366064833301b2193c0b887350752123c1da874b0c9a066c02f86b9098203ac06384d52f0e2cb448e40eb833605c435c84a301de42445db40d980be09c41d980c9091e036423084a32df659b41d4833307660ed4247819b0c6203ac1c784190542153441a40eb87ca009c092812f02e21d2cbcc85cc819303ac064826681d70c8c2dc8643079a50fc13680192276067c0cd818d1342)))) (q (q (ReplayFast.packedGroup 6 0x105406380c10e4a1c641438171039e130491483f701e254248b1813308322e6a002cf590071000e0188003041e000c018812b05f600640028039099e123c01b93a705b25e443e787d1249a463402781930c9a609c0db805122ca5074031818704de02cc2c38b3f0a321bb411885ef00de16e410b404f806e5e443e7924d0f96453c06b819525ee49f430b80b7016a002402793b5063a1fe4044404789464b22018c0391eb20062016d42300ed00169d3800504c2000c16c80192c7a00e2002c003099e006424784490072035c002802d267e00dc3e587cf0fa2453c9268851231a0534a7197bf043200c40c98651008e0e4c0db80512172059403182170462161c39f83491081011e328835480634cfc3e7885129c60bec92681d30c6e065497b919d2332185c93e80b7016a0c5c081804f0ff100b6001820f007200140e9801901ae1b6a002c003060a006401c80d707f60c149178038800700e40018011005a4ffc0168005000602ec0ce83bf00220d4c00c808b071900b600180110176133c1e5802d022a0aec0da95c1071e067ca14807707ca072c1a79434805b000c0088005005a2cec179402d8796133c001838f07ca055c002982b0022065401740058006133c0ff838f0c8616e41668011006e02ec00c80050e7e17c4115829306320db496286ed0a6a01b41fb87cb0fa221648c6847507361124ae182c6800b006400180bb00220b34267864303fe0e3c002819503724fc40d384c30d7218ec15a4005806e06d40cc82c500a2130c224941d0eae01dc1918232800700b42678005211e00649d3800301ae128c1628037267e1f4c3e788030f7249340344003805a074c00293a7099e423c00c83cb08c201c43e987cb1032453c0188003007a00dc136815104e2066c16483070c6e55440b880f70c921cfcaad88d1071e0ecc22b84550f8a17ec1ed4031805a074c00c80710fa6206400293a7099e423c018819b060e18dc0b886490e7e011caf2822303d20cec1ad952d02220832023c4cf000a00c400c93a7005a0c1c0b8955b071e19241648449211e066c31b81d300e21f448c687cf10ea1f4c40c818d04da011c03a81e9043e0cec9b086ed08ea56d42c382dd01f901d639f864911a6236c30e83b70b7e02ac1414031805a074c00c80710fa246343e7924d0fa61ee44018005274e133c8478069058a5efc0cc86492ab60e3c0da805122ca05940318187285208cc2c3824501de0d2401886ed2c8a0832034c02d03a600149d38019032a18dc97a919d03d201a416380810c9218941ad4069800a00b41e5838f2f6601261c78637032a49f400580490f7a0e2c29a856d0ade13ac35c92ef02fd00b62678005211e006419a8069012600dc03687cf249a4bb4184838f2f6605dc16d95ec800b001401680698032035c9d38260805b00b401b806d0fa6203400281a100d2147c859818080d3001401681a11676024a002c02d099e0064002933f0f9e1f44926918d274e0b3c03482ef2f7e091c11f819d032a4bdc30b80b301ee5552034c019267e1f448c687cf249a112406b86fd08ea0fdc01b816500a2421c1794005805a4e9c002806783a64cfc3e984b922c213ac1c79434800b169c01b801903a618b493a86f300ce069c11f80050369019e00c85a7006e18b40e992750de64cfc3e596c321721124162823f066d00b619a8333274e074c00c84a3005a0e3c03883070fa605c425c823f22c2271c1c1402d8592112425185a703a60a841a983bf217220c43e5880d2f1601ca00cc039005a4a9403c8067011e00b400c844d09a20cd40dc820f00520cccb6a85a70c5a5d92033c08f005a00640dc806700ea024c11f806880eb00b4952807480f300b400c864902b501d699f87d30972019c01680190372113426883cb250203c4a05970307ee1024376922923be0be40c982170ca204b439f88950451019e01b808f005a006412481b9089a0f2ca2484d12502155c0ca8079267e18dc47087cf249a019c03280b300161e4404a808d046209bc9d380f1008646ec16c97032e7e01d492995fc812b4a940164079837206ac03c408f805a0ec400c402d807206e401c8095011e05b404d825f28d605ec0638195006e0bfc09b928528ce48a43e987cf09d613dc406924d25ee019405980b7016a002c1fc802d274e0ac418f81ad053e0b5c0d7409b803200e42688095011e05b40638037304e0a6c9f681b9282205ec91487d30f961f3c186880d229e216492693a705622aecaea831e812b006401c84d10652023c0e9809502da0904063933f157e519c91488e10f961f3c0bd84eb07ee097c42c924d1c6a0a6c028942b216e061c216804308ca0dfc29a80cf03c65f4204ac0190072031c2d3809509a2023c0e9862d267e05b43e587cf235a2164926825f018e00dca5a839324525b2c14d4095803200e4328864f0c92097c194824103a6031cb74816d011f006411f825f018e06e404a8329011e18dc8ce97b303e2090204ac0c7006e006411f825f26760e3c59d829b04824bb42f882cd0f860ac418f87cd259d006600c825d099e00e404a80c7013605b405d825f0c760654050817b033e074412086430b720a3a050c1b904ba149416896d1167607a41208b470c8616e419187451c7d026e0dc80370b8656143e587cf10b2493404d825f304e0a6c914805127da) (q (ReplayFast.packedGroup 6 0x1c01b933f03a618b493992750fa61bcc25c88191006174c01790ad2c0e18a40c5821d03ee0174025814900164cfc3e988190c5a581c0c587cf249a00dc030827d03a608740fb85a71006432402a92750de649cc1a08847016a20aa02ec30b028a0bec11f8152809709cc8ea8340805f006c007862d0072074c2d38007267e1f4c25c85d3101a00bc26f82f6805f006c007862d0072074c2d38007267e1f4c25c85d30f9e214401b92750df200bc449804a80ab07d40c4821c809707c49e294e30a0900be009800f0036169c3168039000e4cfc0e987d30972174c45f8819006e49d4478889d03e200ba023c00302cd00c60018280805f18b42d38085043e08741df86068057072c13740238dda06cc0f2846e8037006c009c007001e004c01c401b803600e401180032cda3d640f940238072003c0038003167607ea00dc00f000e00e400980118006077a007c039001e068401582ef000e050c0828011042e0a44b368183285206740e593f1005e0bca008cf590482135400d400f8006094c01582ef000e4cfc3e78851001e008c10b94e3048213540084023848e4cfc3e58859243e0bcc1e487d1231a1f3c92687d30f72200c01b81050092067401184d504825efc02e82ce801f1364007402b805612ec008402b800e00dc008800304a6136426a82470482111c3ab40118006094c0038011042e006c17781cf2b0a48a411287d307ee090441e848d01e21bb40079509048e0b3c260833f01aa2e341738237012d00460018253000e003c123802309820bbc01581a1002259b4313819d212201ea015c33f039e18e48cc88c1033a2a041204023848e000c12980ef0036085c022802303424cfc0e987d30f961f4425c8859231a487c179908d2b6e0904013c3f70ecd008e12380112cda06741b783e10275006e07780372846060c00d81a103b6517c6fb401b81de508c0c1800304a6050c082933f03a658c43e59229044a067442c83f70482487cb5a950708b20824179400f8006094c003800f0342193c0088217009e3d64120401180d20bcc90f88630f9259b4976819c801f000c1298007267e1f2c3e7885910a20044035921f05e60f2400782172596008a008d33f0f9e21443e58859059e000c1298037243e0bcc0078217210e42341fb95590481003e1e4919329c6067412083932579001e01c8011066a074c00181f90b5a006c1438007018e003c0b882eb0709003e0088007018e006c143803901b6000c0fc8447066a1364007862d0c6e0ccc0cd8e35211e0a840148353010d003e0088007018e006c14383352fea00e2003c01b050e00e4008833503a6000c0fc8007290e0b24099844b053e009c06e80c50052003c8ad81d88037004419a85ad0072074c003802b02e218e400d80c709aa03ccb5a84870dda11142ea88b30faa009cac2820e8037004419a802b02e216b401c81d3000607e42239381115e4634013801b290100ae0088007250e031c015800303f2111c19a95cb004e09b42e0820e8057000c0fc84470022136419a85ad0072074c2518027041e00a41a8807311861f4c1e183bd09720ccc15091971c6a066a013c00303f200e40088335000e421c00692c50542066c2758637009500361ca8a36800f001c013822d0071001e01c800d041e00ac0638003002200c400384a301b601ac138815103f20a1c22380e9049a066c01182a128da216c08c8334800f00c401580c7001a083c1fb80030022001c78b938910f2220c42c87d5105a3b7428f84fb1e3a51b4782400783a6031c1fb800700e61f448c69389000607e2003c031018e000c00381f90b4e0fdc1e194ae806300ac199400d80560ccc00883350062169c001800d1d3e0f0c06380031d3e0d441fb94ae801b00c431683f701be031c001803f03a6003493580731db20a043e98043010500c600181f90786031c223862d07ee037c1a8827102a200e4136803f03a649ac2518f67050e01fc27584f30bf60a9c05c819a801b111c1e185a706a200fc0069689074a1f5442680730b9e0d9a015c02b080e0fdc01c802b000607e400883350372031c023864907c200c40b840478056000c0fc8039018e102c25e8011066a0fdc023819b0c6e0f34058817109b24ef41c78a692e9a0a82023c3cd000607e400883350c8e318c1ca851f01f205c413680c700aa5442015c03903720fdc0154031a89e59aa013c407041d006605285308023009c008820f04ce00fc0188287000607e4036826d02a209c41a88333003205c49e680c701e20b7a00cc7550666099c01882870032011c44b4031800607e401880c90766113c228806f2f0611e413895d880df00c40648027088a01bc008820f06a201b4770816b1dbd00c60138011041e00c4037c06d161209b2036c01900da009c199406d90ca066a034c3c9071e0f92023c0471e4218c479340478c6618ec78f402ba452083a013c003003200e43218027301e07e40cd8171098200aa013c011041e0f340138063072e05440cd80c728d64b24023826d01a600ca031c643009f134c38c80c0805718ec29d40198c9a00641c9804f0b7200ac9de816e809f0064c13864d07260f24001801109b2482c10781f9006305c4199876b018d006601c80190006004426a81f9020209ec150820f00ae031a00cc0390c9a000c00881f9020209ec150820f00ae) (ReplayFast.packedGroup 6 0x6d4326800505e606dc15180390006135407881fd0362069c39a84c10c661d84060400580020034b36908d0369000600b80050002002410b908d05e5002600080050aae00341e685b90c861aa4ab384d501e2482c00582f90096002438c82df1c720a4c0ee874123ea0d24187832e8013155c00682190d721304004400b8006003484682a3014d000600680270c8616e41e6803906be00142ab80070006135407880c1015e018ca349651001a00e403183cd0b721aa400a800b0001005601c8015098200741404015963248a4ac284370049002e006803900c60f3432185b92ace002c0858b1901fe51aca3380d502fe13ac4a790a527ed002e2ab800d0d72002631d80d8800b005c0078015001a0f342dc8643003200140db80070006012c03a84bd001209bc0c7800b05b2003401c80d7031e00dcbc895b50f9e1bb492685ef0be6461427581b32819002e137800d0c8616e401c806b01c64cb422d802b283a151400587d30f9e451c401924d09d6103404e4009800e012c25e800d0b720f34001807505f2190c0ca800905b2038c0194009801a00e401b80d72f2256d43e587cf0dda453c92685f300ca076c00494c30461008e1fd800d0b720f340018075007200fc32180230dda17cc0d981db0091008e001800d007200fcaa18ad501b612f4261828116120752002c0050033005414d816d0032003401c946b02f642941ef800d0072001c0ca8019079a190c2dc8557037248a4ac2946707ee1f3c275924d0bde4bdc02d84370872309c46691390abd006600686430b72155c0ff84bb277a0974bcc8056802b00340138015053657041c7800d0c86155c003867f277a18ec12e4015801a009c2dc83cd000e000c03a8015071e07f425e800d0072006427585250c1205f200cc00d0072190c2dc92c522f617bc1fb8022802b0f3400686430b72559c36280450aae00e4a16837303fe4ef4287819f0976049408e909116ae035c000807f0029000619b80010031009e0078017800e004659d8038801b0044006908d002e0c245408093000e00e400180e503bd005e008800d269a13ac8468a81000e00e40e9933f0fa612e400b81b50c6e176437684d51171005e01c8011001a001c99f87cb10b22a0490f92f5000607ea006c007001a005c013829b00720ca412080670021009e00683290072000c3cc81ee802f003400181ef00720ca400b87990535005e006800303de0ca400882fd00e1004601c80270022064c18280290372001c94287d30f9622fc42c804b243e06dc1e48393002e4af410b82191956027a008c027005200e40dc800728ce48a494284eb07ee1f2c42c804d00222afc1e680070052009c00184d501e25884243848d2a0e0ba42278061243e014c08a82bb00ee06d4021889900da119497c824b18f24c12036d815114e0c82029c44f09aa000c3238017258205f485183650e2a014c2c2834680c3000c014802703f6050419c8167002e428c0fe86772856061c0294011800e024c32380f907260c2490f8010809b00e400381b9250a1f4c25c87cb24520fe41fe83f728ce0d44001800f09aa03c4a11804d091a1bb48ef835706b2077cb648260809b135411695088053009c006816d04be001c00181ef007200341948351026a052c99f87cb0f6e21640bd921f00860a6c00b82410b4e0f0ca51882f063e1114035807f12420712013c00d004e00a403683288053009c003855700061354078806d03be00a40bb836f0d7218ec260829c805303c401c94230302010c1a2834b09aa000c0dc95852452519c3e783f709d649342469621090e4a1ca84950725ee1c54982849b04c210dc216813d2cea03541698b9a804f155c006816d060a0cf417d812b0096000c26a80f10072001c013863703a6065499f919d23321f2c3e783170676453c92692f724fa02cc05b800b001201340988791108603dc137810705b2043ca4a80d504620d04ac597b50351009e003803925ea06da006c039001a009c0148013000e3d64025826f267e062c3e58859243e06dc00b836100c100a60018043001a009c0e3807301de09143d08007002600a4337804b05f604ac25e933f0b5a1f4c3e796e3097249340db9381002e08640c9864909b218dc86392f71a3e467407a846b09da02d405b84110de207aa039c00d004e071c003802900920fec02581bf0461012602480db245208c2024c0730f9e1f44428918d29c64e240254027801a3d64182400d800e003400993ef0006077c02287d30f961ee442c921f06120e3c843817306e64ef404984eb02ee065435c8778801b001c0098003079a074c99f87d30f961f3c3e884b910b249348c68049004e00349de8c63071e06d2006c045001a0e3c843817306e60fdc0cc94d903f5009e8b2921f0316011c28f81fa801b06d40d380270019012699f87d1231a1f3c92687d30f72200c0e983cd006e18dc8cc93f1032a4bdc8ce827d00ca0c5c03c8049010101e60018755277a0e3c0fe8121051a111c25e804d040a38f203ac445088e112414b806b057901c612f838f277a097416d827880df0ce40a0867680db58c401c406183ae00dca88914700fa1f3a02ec4d30c9e03441f240578d72006631d801880ab07ec12f8153023e064c02b81b48097000c0f9401f8072007c123402f83f65cb40cc40138026003c00d85a70072))) (q (ReplayFast.packedGroup 5 0xc003801b0d8a000438687190bc200640108445089e4c140378d5f0271008693183d7052d00661da91b0801300140068039079a16e4ab380090d8a4d3420393dd0a1e006c9828297004254a4263949906d6067c2f680191385008600680a7003708d41179588803300342dc800106ee2c841e686a9007254a41659499045645041b585ed301e27444e6897d136a15ac32b4009801a00041bb800909760e5c0ff400983260f3400680050b721aa416c803900121c64392980f043208c435c80d509aa03c45d2400980020f3400680050b721aa416c83770bde2c84399804b0002112c02c8051000d001600180050002002400c801b02da005400680390b720f341bb81f300ea007443c80212a320264376917d04610086000800900320f3400685b9000a006c0b6801503e601d400e8879077a105401c83770366008442f888706fa126407b8733168e2c7c2f786ed0c4611cc81480d312a60b62010c001079a00342dc801503e601d400e87cb27ae00e200ec3bd082a2164439831b0af5006e00680390002001c001801b09e206cc9f8401b801a16e41e6800106ee00e400d81b306d654648bd871b0c29006e00093f1007100660138004802b12f4025400980120012005c017042d00260068643004d001600685c304be0014321801a800b003412f81930b86006c006825f00020ddc1e685b9000e0144001807503f612f490f805910b61ccc43d8b1f074100060068039000200141e686430012005408a800b03260114846838f00d25704843837304be12ec03b83f7006a00f41629791231e540a005c01d002a000400680050b72002400c825f092e0b14321803900c651a4a9b9483033208cc3e984eb067e073c41e800a803b0054000800d000a16e4004801904be125c16286430072035411984d50e4a030200cc001002a04540048005001a00e41fd8019058a00740698033005a001a00ec0150002003400283fb00320b1416681fb007200fc06540198d5e00e200ac009001a00142dc83872c5a00849964009800a00040068039036a59b40db800700120a6c11281cb004605f2004c00d000206d4b3681b7007200240d3803f000a0f3432185b90d5251a41638239259e035419f81cf0fa6520c41e84eb001717bc37692968013003400081b52cda06dc002803900c60a6c964822501b606ccabe8238800b00342e180050012006c14d4009800a000400683c90006004c007825f03de1934c13839309b2097439a86330a650016000800d000a0024007800b03261354c13400b801a00e41a883c9000613540789827000e0aec08a81fb005a11fc16f82c50ede0662004c00d0002) (q (ReplayFast.packedGroup 4 0xf3400086a905b2002490f804a8013003401c800100a200dc002966d10b6218c3e687c9259e42bc11882f104dd000e003800d000a1934b3680130006003c004833d05f205b40f984d501e24f6410c8cab098218cc3c34009801200040068039000a193402793ed001607540b386330a32120c44b82808017003401c800127da053c1df8051000a155c1a985c3082a236401d805f10b621841fe83f90f9a213c45f9285047608541034009807200040f78091243d00160018001000a0d7c1bb800d0072002411294790366036c00380132dba026414040098016002400b82410022031a00bc001000a002c00680390082001a005c009000a0d7c00083770072000c02a4009800a0d7c0008377072e0024002800106ee003401c805d0016005c007801f0a6e18bc67f81a30a9a579c33086c31815005e00480f88017002407c80050002003401c8009297207ec20a805d033213041bb819d0e6a18cc29980a9053100261f1800d0c9e190c00083770006003c00483a9076a10643a58017005d00260068643000600e400780f100020ddc00280070c9e458cb8196db14d247e442d82e1005d001600680050012002c9a6926327ba143c68d83dd1171002e00680090c86002a004c00500120064005c00b0325006693183df117200349a6850f001e) (ReplayFast.packedGroup 2 0x70006002400085f900a2003401c80050aae170c9f6800b0f86216c85b9165243e062402382f10062073c914946707fa2422005c005001a00e43e6884f2b0a08ec0d984eb2775002600680030b720f340008007007200dc002864d2cda00240b680150096111c00e8bba80130034002966d0b72)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39227 : (runProg 6 (evenMask 217) (s39227,get4 s39227 0) p39227).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H3_R1.H3 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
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
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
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
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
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
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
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
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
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
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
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
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 49, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 50, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [6] [24, 58] 0 1 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 6] [58] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [58] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6147 := (m.poolC false [6, 45] [58] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6151 := (m.poolC false [6, 46] [58] 0 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 51] [58] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 63] [24] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6167 := (m.poolC false [6, 63] [58] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6251 := (m.poolC false [12, 29] [58] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [58] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 45] [58] 0 0 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 46] [58] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6529 := (m.poolC false [29, 63] [24] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 63] [58] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 51] [58] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6667 := (m.poolC false [45, 54] [58] 0 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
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
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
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
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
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
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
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
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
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
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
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
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h24 h36 h38 h44 h72 h74 h80 h85 h102 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u104 (R u80 (R u72 Z388 72) 80) 104)
  have u70 := (R u104 (R u80 (R u72 Z394 72) 80) 104)
  have u68 := (R u104 (R u80 (R u72 Z397 72) 80) 104)
  have u88 := (R u104 (R u80 (R u72 Z399 72) 80) 104)
  have u10 := (R u74 Z459 74)
  have u16 := (R u80 Z777 80)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s39227 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3491,(R Z7163 u71 71),(R u1 Z3 1)⟩,⟨(R (R (R Z1197 u71 71) u85 85) u88 88),Z4422,(R (R (R Z1197 u71 71) u85 85) u88 88),(R (R (R Z1197 u71 71) u85 85) u88 88)⟩,⟨(R u74 Z2150 74),Z5362,(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨Z2819,Z6278,Z2819,Z2819⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3747,Z7554,(R u74 (R u65 Z441 65) 74)⟩,⟨(R u27 Z1402 27),Z4598,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2371,(R Z5532 u36 36),Z2371,Z2371⟩,⟨(R u57 Z2950 57),Z6682,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z747 u16 16),Z4060,Z7788,(R Z747 u16 16)⟩,⟨Z1542,Z4947,Z1542,Z1542⟩,⟨Z2563,(R Z5783 u36 36),Z2563,Z2563⟩,⟨Z3180,(R Z6851 u68 68),Z3180,Z3180⟩⟩,⟨⟨(R u91 Z980 91),Z4260,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1799,Z5131,Z1799,Z1799⟩,⟨Z2681,(R Z6021 u68 68),Z2681,Z2681⟩,⟨Z3289,(R Z7004 u70 70),Z3289,Z3289⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3566,Z7343,(R u65 Z24 65)⟩,⟨(R u24 (R Z1226 u8 8) 24),(R Z4474 u36 36),(R u24 (R Z1226 u8 8) 24),(R u24 (R Z1226 u8 8) 24)⟩,⟨(R Z2219 u108 108),Z5397,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨Z2856,Z6390,Z2856,Z2856⟩⟩,⟨⟨(R u27 Z518 27),Z3789,Z7695,(R u27 Z518 27)⟩,⟨(R u21 Z1461 21),Z4650,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z2411,Z5578,Z2411,Z2411⟩,⟨(R u121 Z2982 121),(R (R Z6727 u68 68) u70 70),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u80 Z815 80),Z4098,Z7843,(R u80 Z815 80)⟩,⟨(R u27 Z1570 27),(R Z5013 u36 36),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2584,Z5820,Z2584,Z2584⟩,⟨Z3202,(R Z6880 u68 68),Z3202,Z3202⟩⟩,⟨⟨(R (R Z1040 u68 68) u88 88),Z4298,(R (R Z1040 u68 68) u88 88),(R (R Z1040 u68 68) u88 88)⟩,⟨(R u37 Z1883 37),Z5173,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2697,(R Z6079 u70 70),Z2697,Z2697⟩,⟨Z3308,(R Z7033 u70 70),Z3308,Z3308⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3613,Z7368,(R u1 Z45 1)⟩,⟨(R u74 Z1345 74),Z4520,(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R u44 (R Z2247 u36 36) 44),Z5424,(R u44 (R Z2247 u36 36) 44),(R u44 (R Z2247 u36 36) 44)⟩,⟨Z2887,Z6532,Z2887,Z2887⟩⟩,⟨⟨Z637,Z3825,Z7727,Z637⟩,⟨Z1506,Z4684,Z1506,Z1506⟩,⟨(R u44 Z2441 44),Z5687,(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3096,(R Z6768 u68 68),Z3096,Z3096⟩⟩,⟨⟨Z894,Z4148,Z894,Z894⟩,⟨(R Z1629 u16 16),Z5049,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨Z2626,Z5869,Z2626,Z2626⟩,⟨Z3246,(R Z6922 u70 70),Z3246,Z3246⟩⟩,⟨⟨(R u21 Z1102 21),Z4336,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u37 Z1971 37),Z5240,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u101 Z2740 101),(R Z6126 u71 71),(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3351,(R Z7089 u71 71),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3649,Z7518,(R Z162 u8 8)⟩,⟨(R u91 Z1385 91),(R Z4560 u36 36),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2329,(R Z5465 u36 36),Z2329,Z2329⟩,⟨(R u121 Z2932 121),Z6568,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R (R Z697 u10 10) u16 16),Z3868,Z7759,(R (R Z697 u10 10) u16 16)⟩,⟨Z1522,Z4728,Z1522,Z1522⟩,⟨(R u57 Z2499 57),Z5748,(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨(R u121 Z3142 121),(R Z6805 u68 68),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z928,Z4188,Z928,Z928⟩,⟨(R (R Z1733 u36 36) u38 38),Z5085,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2654,(R Z5975 u68 68),Z2654,Z2654⟩,⟨Z3270,(R Z6982 u70 70),Z3270,Z3270⟩⟩,⟨⟨(R (R (R Z1144 u70 70) u85 85) u88 88),Z4380,(R (R (R Z1144 u70 70) u85 85) u88 88),(R (R (R Z1144 u70 70) u85 85) u88 88)⟩,⟨(R u104 (R u72 Z2056 72) 104),Z5324,(R u104 (R u72 Z2056 72) 104),(R u104 (R u72 Z2056 72) 104)⟩,⟨Z2784,(R Z6153 u71 71),Z2784,Z2784⟩,⟨Z3390,(R Z7132 u71 71),Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3519,(R Z7167 u71 71),(R u1 Z9 1)⟩,⟨(R u24 Z1203 24),Z4436,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u74 Z2162 74),(R Z5375 u36 36),(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨Z2829,Z6358,Z2829,Z2829⟩⟩,⟨⟨(R u74 Z498 74),Z3756,Z7558,(R u74 Z498 74)⟩,⟨(R u91 Z1422 91),Z4610,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2379 u102 102),(R Z5544 u36 36),(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨(R u57 Z2954 57),Z6698,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u80 Z754 80),Z4072,Z7793,(R u80 Z754 80)⟩,⟨Z1546,Z4963,Z1546,Z1546⟩,⟨Z2568,Z5789,Z2568,Z2568⟩,⟨Z3187,(R Z6855 u68 68),Z3187,Z3187⟩⟩,⟨⟨(R u24 Z995 24),Z4270,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1813,(R Z5138 u36 36),Z1813,Z1813⟩,⟨Z2685,(R Z6026 u68 68),Z2685,Z2685⟩,⟨Z3293,(R Z7008 u70 70),Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3572,Z7351,(R u65 Z29 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4490,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u44 Z2224 44),Z5401,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨Z2860,Z6398,Z2860,Z2860⟩⟩,⟨⟨(R u91 Z548 91),Z3810,Z7702,(R u91 Z548 91)⟩,⟨Z1483,Z4659,Z1483,Z1483⟩,⟨Z2420,Z5587,Z2420,Z2420⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z6732 u68 68) u71 71),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u80 (R u72 Z820 72) 80),Z4110,Z7847,(R u80 (R u72 Z820 72) 80)⟩,⟨(R u91 Z1584 91),Z5021,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2588,Z5839,Z2588,Z2588⟩,⟨Z3206,(R (R Z6885 u70 70) u71 71),Z3206,Z3206⟩⟩,⟨⟨(R u21 (R Z1063 u5 5) 21),Z4308,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u101 Z1895 101),Z5179,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u37 Z2706 37),(R Z6088 u70 70),(R u37 Z2706 37),(R u37 Z2706 37)⟩,⟨Z3313,(R Z7057 u71 71),Z3313,Z3313⟩⟩⟩,⟨⟨⟨Z88,Z3619,Z7386,Z88⟩,⟨(R u74 Z1352 74),Z4530,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u37 Z2285 37),Z5430,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u104 Z2893 104),Z6550,(R u104 Z2893 104),(R u104 Z2893 104)⟩⟩,⟨⟨Z665,Z3835,Z7732,Z665⟩,⟨Z1510,Z4692,Z1510,Z1510⟩,⟨Z2464,Z5699,Z2464,Z2464⟩,⟨(R Z3102 u108 108),(R Z6774 u68 68),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z904,Z4156,Z904,Z904⟩,⟨(R u80 Z1648 80),Z5067,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨Z2633,(R Z5882 u71 71),Z2633,Z2633⟩,⟨Z3257,(R Z6928 u70 70),Z3257,Z3257⟩⟩,⟨⟨(R u24 Z1106 24),Z4348,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R u104 (R u101 Z1985 101) 104),Z5252,(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,⟨Z2764,(R Z6132 u71 71),Z2764,Z2764⟩,⟨Z3359,(R Z7093 u71 71),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3665,Z7525,(R (R Z167 u8 8) u36 36)⟩,⟨(R u91 Z1390 91),(R Z4570 u36 36),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2342,Z5478,Z2342,Z2342⟩,⟨(R u121 Z2938 121),Z6593,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u74 Z703 74),Z3877,Z7763,(R u74 Z703 74)⟩,⟨Z1527,Z4909,Z1527,Z1527⟩,⟨Z2537,Z5752,Z2537,Z2537⟩,⟨(R u121 Z3150 121),(R Z6835 u68 68),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z933,(R Z4216 u36 36),Z933,Z933⟩,⟨Z1752,Z5091,Z1752,Z1752⟩,⟨Z2662,(R Z5991 u68 68),Z2662,Z2662⟩,⟨Z3274,(R Z6988 u70 70),Z3274,Z3274⟩⟩,⟨⟨Z1148,Z4394,Z1148,Z1148⟩,⟨Z2086,Z5333,Z2086,Z2086⟩,⟨Z2792,(R Z6157 u71 71),Z2792,Z2792⟩,⟨Z3446,(R Z7136 u71 71),Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3545,(R Z7171 u71 71),(R u1 Z16 1)⟩,⟨(R u24 Z1210 24),Z4448,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R u44 Z2171 44),Z5382,(R u44 Z2171 44),(R u44 Z2171 44)⟩,⟨Z2837,Z6364,Z2837,Z2837⟩⟩,⟨⟨(R u74 Z505 74),Z3775,Z7563,(R u74 Z505 74)⟩,⟨(R u91 Z1426 91),Z4622,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2388,(R Z5548 u36 36),Z2388,Z2388⟩,⟨(R u121 Z2974 121),(R (R (R Z6713 u68 68) u70 70) u71 71),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z4080,Z7834,(R u80 (R u72 Z805 72) 80)⟩,⟨Z1551,Z4985,Z1551,Z1551⟩,⟨Z2574,Z5799,Z2574,Z2574⟩,⟨Z3194,(R Z6872 u68 68),Z3194,Z3194⟩⟩,⟨⟨(R u24 Z1006 24),Z4278,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1847,Z5145,Z1847,Z1847⟩,⟨Z2689,(R Z6046 u70 70),Z2689,Z2689⟩,⟨Z3297,(R Z7025 u70 70),Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3578,Z7357,(R u65 Z33 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4500,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u44 Z2230 44),Z5405,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u24 Z2866 24),Z6514,(R u24 Z2866 24),(R u24 Z2866 24)⟩⟩,⟨⟨Z560,Z3816,Z7719,Z560⟩,⟨(R Z1498 u85 85),Z4666,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2429,Z5601,Z2429,Z2429⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z6739 u68 68) u71 71),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u80 Z826 80),Z4128,Z7852,(R u80 Z826 80)⟩,⟨(R u91 Z1591 91),Z5033,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2592,Z5849,Z2592,Z2592⟩,⟨Z3210,(R (R Z6892 u70 70) u71 71),Z3210,Z3210⟩⟩,⟨⟨(R u21 (R Z1068 u5 5) 21),Z4318,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u101 Z1899 101),Z5187,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u37 Z2714 37),(R Z6095 u70 70),(R u37 Z2714 37),(R u37 Z2714 37)⟩,⟨Z3317,(R Z7063 u71 71),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3635,Z7394,(R u1 Z92 1)⟩,⟨(R u27 Z1377 27),Z4540,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u101 Z2310 101),Z5447,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u104 Z2902 104),Z6555,(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨Z670,Z3841,Z7738,Z670⟩,⟨Z1514,Z4708,Z1514,Z1514⟩,⟨(R u80 Z2471 80),Z5724,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨(R u57 Z3112 57),(R Z6778 u68 68),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z914,Z4164,Z914,Z914⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5075,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2644,(R (R Z5957 u68 68) u71 71),Z2644,Z2644⟩,⟨Z3262,(R Z6949 u70 70),Z3262,Z3262⟩⟩,⟨⟨(R u24 Z1110 24),Z4358,(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨(R u101 Z1996 101),Z5300,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R Z2774 u38 38),(R Z6136 u71 71),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3376,(R Z7122 u71 71),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3697,Z7529,(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨Z1394,(R Z4578 u36 36),Z1394,Z1394⟩,⟨(R Z2351 u38 38),Z5503,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u121 Z2942 121),Z6658,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u80 (R u74 Z710 74) 80),Z3882,Z7767,(R u80 (R u74 Z710 74) 80)⟩,⟨Z1533,Z4924,Z1533,Z1533⟩,⟨Z2552,(R Z5765 u36 36),Z2552,Z2552⟩,⟨Z3166,(R Z6839 u68 68),Z3166,Z3166⟩⟩,⟨⟨(R u27 Z941 27),Z4240,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R Z1760 u102 102),Z5111,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R Z2673 u36 36),(R Z6005 u68 68),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3278,(R Z6992 u70 70),Z3278,Z3278⟩⟩,⟨⟨(R u24 (R u21 Z1152 21) 24),Z4406,(R u24 (R u21 Z1152 21) 24),(R u24 (R u21 Z1152 21) 24)⟩,⟨(R u121 Z2106 121),Z5339,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R Z2802 u102 102),(R Z6161 u71 71),(R Z2802 u102 102),(R Z2802 u102 102)⟩,⟨Z3452,(R Z7142 u71 71),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3550,Z7316,(R u65 Z20 65)⟩,⟨(R u24 Z1219 24),Z4464,(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z2181,Z5388,Z2181,Z2181⟩,⟨Z2850,Z6386,Z2850,Z2850⟩⟩,⟨⟨(R u74 Z509 74),Z3783,Z7691,(R u74 Z509 74)⟩,⟨(R u91 Z1430 91),Z4636,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2403,Z5567,Z2403,Z2403⟩,⟨(R u121 Z2978 121),(R (R Z6721 u68 68) u70 70),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u80 Z810 80),Z4088,Z7838,(R u80 Z810 80)⟩,⟨(R u27 Z1559 27),Z4996,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2580,Z5813,Z2580,Z2580⟩,⟨Z3198,(R Z6876 u68 68),Z3198,Z3198⟩⟩,⟨⟨Z1030,Z4288,Z1030,Z1030⟩,⟨(R u37 Z1878 37),Z5161,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2693,(R Z6066 u70 70),Z2693,Z2693⟩,⟨Z3302,(R Z7029 u70 70),Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3593,Z7361,(R u1 Z38 1)⟩,⟨(R Z1328 u10 10),Z4508,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R u44 Z2239 44),Z5412,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u24 Z2874 24),Z6525,(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨(R u80 (R u74 Z592 74) 80),Z3821,Z7723,(R u80 (R u74 Z592 74) 80)⟩,⟨Z1502,Z4676,Z1502,Z1502⟩,⟨Z2433,Z5656,Z2433,Z2433⟩,⟨(R u44 Z3069 44),(R (R Z6745 u68 68) u71 71),(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4140,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u91 Z1598 91),Z5042,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2616,Z5854,Z2616,Z2616⟩,⟨Z3234,(R (R Z6898 u70 70) u71 71),Z3234,Z3234⟩⟩,⟨⟨(R u24 (R u21 Z1098 21) 24),Z4326,(R u24 (R u21 Z1098 21) 24),(R u24 (R u21 Z1098 21) 24)⟩,⟨(R (R u101 Z1904 101) u102 102),Z5196,(R (R u101 Z1904 101) u102 102),(R (R u101 Z1904 101) u102 102)⟩,⟨(R u101 Z2729 101),(R Z6105 u71 71),(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3326,(R Z7067 u71 71),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3642,Z7512,(R u1 Z104 1)⟩,⟨(R u91 Z1381 91),Z4548,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u101 Z2317 101),Z5461,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 Z2923 57),Z6561,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z681,Z3860,Z7755,Z681⟩,⟨Z1518,Z4716,Z1518,Z1518⟩,⟨(R u104 (R u80 Z2481 80) 104),Z5736,(R u104 (R u80 Z2481 80) 104),(R u104 (R u80 Z2481 80) 104)⟩,⟨(R u121 Z3132 121),(R Z6801 u68 68),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z922,Z4178,Z922,Z922⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5079,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2648,(R Z5966 u68 68),Z2648,Z2648⟩,⟨Z3266,(R Z6955 u70 70),Z3266,Z3266⟩⟩,⟨⟨Z1115,Z4370,Z1115,Z1115⟩,⟨(R u104 (R u72 Z2046 72) 104),(R Z5317 u36 36),(R u104 (R u72 Z2046 72) 104),(R u104 (R u72 Z2046 72) 104)⟩,⟨(R Z2779 u38 38),(R Z6148 u71 71),(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3384,(R Z7126 u71 71),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R (R Z323 u5 5) u8 8),Z3742,Z7535,(R (R Z323 u5 5) u8 8)⟩,⟨(R u27 Z1398 27),(R Z4588 u36 36),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2358,Z5508,Z2358,Z2358⟩,⟨Z2946,Z6667,Z2946,Z2946⟩⟩,⟨⟨Z735,Z3890,Z7784,Z735⟩,⟨Z1538,Z4937,Z1538,Z1538⟩,⟨Z2557,(R Z5773 u36 36),Z2557,Z2557⟩,⟨Z3175,(R Z6845 u68 68),Z3175,Z3175⟩⟩,⟨⟨(R u91 Z971 91),Z4248,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1786 u36 36),Z5120,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2677,(R Z6014 u68 68),Z2677,Z2677⟩,⟨Z3282,(R Z6998 u70 70),Z3282,Z3282⟩⟩,⟨⟨(R u24 Z1158 24),Z4414,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u44 Z2119 44),Z5355,(R u44 Z2119 44),(R u44 Z2119 44)⟩,⟨Z2806,(R Z6166 u71 71),Z2806,Z2806⟩,⟨Z3463,(R Z7159 u71 71),Z3463,Z3463⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3495,(R Z7164 u71 71),(R u1 Z5 1)⟩,⟨(R (R (R Z1198 u71 71) u85 85) u88 88),Z4424,(R (R (R Z1198 u71 71) u85 85) u88 88),(R (R (R Z1198 u71 71) u85 85) u88 88)⟩,⟨(R u74 Z2152 74),Z5366,(R u74 Z2152 74),(R u74 Z2152 74)⟩,⟨Z2824,Z6285,Z2824,Z2824⟩⟩,⟨⟨(R u65 Z443 65),Z3749,Z7555,(R u65 Z443 65)⟩,⟨(R u27 Z1403 27),Z4600,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2374,Z5535,Z2374,Z2374⟩,⟨(R u57 Z2951 57),Z6690,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z749 u16 16),Z4062,Z7789,(R Z749 u16 16)⟩,⟨Z1543,Z4949,Z1543,Z1543⟩,⟨Z2564,(R Z5784 u36 36),Z2564,Z2564⟩,⟨Z3181,(R Z6852 u68 68),Z3181,Z3181⟩⟩,⟨⟨(R u91 Z982 91),Z4264,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1801,Z5135,Z1801,Z1801⟩,⟨Z2682,(R Z6022 u68 68),Z2682,Z2682⟩,⟨Z3290,(R Z7005 u70 70),Z3290,Z3290⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3568,Z7347,(R u65 Z26 65)⟩,⟨(R u24 (R Z1227 u8 8) 24),(R Z4476 u36 36),(R u24 (R Z1227 u8 8) 24),(R u24 (R Z1227 u8 8) 24)⟩,⟨(R Z2220 u108 108),Z5398,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨Z2857,Z6393,Z2857,Z2857⟩⟩,⟨⟨(R u27 Z522 27),Z3792,Z7696,(R u27 Z522 27)⟩,⟨(R u21 Z1467 21),Z4652,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2414,Z5579,Z2414,Z2414⟩,⟨Z2998,(R (R Z6728 u68 68) u70 70),Z2998,Z2998⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z4100,Z7844,(R u80 (R u72 Z817 72) 80)⟩,⟨(R u27 Z1571 27),(R Z5014 u36 36),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2585,Z5821,Z2585,Z2585⟩,⟨Z3203,(R Z6881 u68 68),Z3203,Z3203⟩⟩,⟨⟨(R (R Z1041 u68 68) u88 88),Z4300,(R (R Z1041 u68 68) u88 88),(R (R Z1041 u68 68) u88 88)⟩,⟨(R u37 Z1885 37),Z5174,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2699,(R Z6082 u70 70),Z2699,Z2699⟩,⟨Z3309,(R Z7034 u70 70),Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3614,Z7383,(R u74 (R u65 Z69 65) 74)⟩,⟨(R u74 Z1347 74),Z4524,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u44 (R Z2249 u36 36) 44),Z5427,(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨(R u104 Z2888 104),Z6534,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R Z640 u5 5),Z3829,Z7729,(R Z640 u5 5)⟩,⟨Z1507,Z4686,Z1507,Z1507⟩,⟨(R u44 Z2447 44),Z5688,(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨(R Z3099 u108 108),(R Z6769 u68 68),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z896,(R Z4150 u36 36),Z896,Z896⟩,⟨(R u80 Z1635 80),Z5060,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2627,Z5870,Z2627,Z2627⟩,⟨Z3247,(R Z6923 u70 70),Z3247,Z3247⟩⟩,⟨⟨(R u21 Z1103 21),Z4342,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u37 Z1972 37),Z5241,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2753,(R Z6129 u71 71),Z2753,Z2753⟩,⟨Z3352,(R Z7090 u71 71),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3651,Z7519,(R (R Z163 u8 8) u36 36)⟩,⟨(R u91 Z1387 91),(R Z4564 u36 36),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2332,(R Z5466 u36 36),Z2332,Z2332⟩,⟨(R u121 Z2933 121),Z6578,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u80 (R u74 Z698 74) 80),Z3874,Z7760,(R u80 (R u74 Z698 74) 80)⟩,⟨Z1524,Z4732,Z1524,Z1524⟩,⟨(R u121 Z2516 121),Z5749,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨(R u121 Z3143 121),(R Z6829 u68 68),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z930,Z4192,Z930,Z930⟩,⟨(R (R Z1734 u36 36) u38 38),Z5086,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2656,(R Z5986 u68 68),Z2656,Z2656⟩,⟨Z3271,(R Z6983 u70 70),Z3271,Z3271⟩⟩,⟨⟨(R (R (R Z1145 u70 70) u85 85) u88 88),(R Z4382 u36 36),(R (R (R Z1145 u70 70) u85 85) u88 88),(R (R (R Z1145 u70 70) u85 85) u88 88)⟩,⟨(R u104 (R u72 Z2057 72) 104),Z5325,(R u104 (R u72 Z2057 72) 104),(R u104 (R u72 Z2057 72) 104)⟩,⟨Z2786,(R Z6154 u71 71),Z2786,Z2786⟩,⟨Z3441,(R Z7133 u71 71),Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3521,(R Z7168 u71 71),(R u1 Z10 1)⟩,⟨(R u24 Z1205 24),Z4440,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R u74 Z2163 74),(R Z5376 u36 36),(R u74 Z2163 74),(R u74 Z2163 74)⟩,⟨Z2830,Z6361,Z2830,Z2830⟩⟩,⟨⟨(R u74 Z499 74),Z3757,Z7559,(R u74 Z499 74)⟩,⟨(R u91 Z1423 91),Z4612,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2380 u102 102),(R Z5545 u36 36),(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨(R u57 Z2955 57),Z6702,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u80 Z757 80),Z4074,Z7794,(R u80 Z757 80)⟩,⟨Z1547,Z4967,Z1547,Z1547⟩,⟨Z2570,Z5793,Z2570,Z2570⟩,⟨Z3188,(R Z6869 u68 68),Z3188,Z3188⟩⟩,⟨⟨(R u24 Z1001 24),Z4272,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1814,Z5139,Z1814,Z1814⟩,⟨Z2686,(R Z6028 u68 68),Z2686,Z2686⟩,⟨Z3294,(R Z7022 u70 70),Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3574,Z7352,(R u65 Z30 65)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4492,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u44 Z2226 44),Z5402,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨Z2861,Z6494,Z2861,Z2861⟩⟩,⟨⟨(R u91 Z554 91),Z3811,Z7703,(R u91 Z554 91)⟩,⟨(R Z1494 u85 85),Z4660,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2421,(R Z5588 u36 36),Z2421,Z2421⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z6734 u68 68) u71 71),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u80 (R u72 Z821 72) 80),Z4112,Z7848,(R u80 (R u72 Z821 72) 80)⟩,⟨(R u91 Z1585 91),Z5022,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2589,Z5844,Z2589,Z2589⟩,⟨Z3207,(R (R Z6887 u70 70) u71 71),Z3207,Z3207⟩⟩,⟨⟨(R u21 (R Z1065 u5 5) 21),Z4312,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u101 Z1896 101),Z5180,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u37 Z2708 37),(R Z6090 u70 70),(R u37 Z2708 37),(R u37 Z2708 37)⟩,⟨Z3314,(R Z7058 u71 71),Z3314,Z3314⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3620,Z7387,(R u1 Z89 1)⟩,⟨(R u74 Z1353 74),Z4532,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u37 Z2291 37),Z5431,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z2896,Z6552,Z2896,Z2896⟩⟩,⟨⟨Z666,Z3837,Z7735,Z666⟩,⟨Z1511,Z4696,Z1511,Z1511⟩,⟨(R u80 Z2465 80),(R Z5708 u36 36),(R u80 Z2465 80),(R u80 Z2465 80)⟩,⟨(R Z3103 u108 108),(R Z6775 u68 68),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z906,Z4158,Z906,Z906⟩,⟨(R u80 Z1651 80),Z5070,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2639,Z5946,Z2639,Z2639⟩,⟨Z3258,(R Z6930 u70 70),Z3258,Z3258⟩⟩,⟨⟨(R u24 Z1107 24),Z4352,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u104 (R u101 Z1986 101) 104),Z5255,(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,⟨Z2766,(R Z6133 u71 71),Z2766,Z2766⟩,⟨Z3372,(R Z7094 u71 71),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3666,Z7526,(R u101 (R u65 Z238 65) 101)⟩,⟨(R u91 Z1391 91),(R Z4572 u36 36),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2345,Z5490,Z2345,Z2345⟩,⟨(R u121 Z2939 121),Z6594,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u74 Z704 74),Z3879,Z7764,(R u74 Z704 74)⟩,⟨Z1528,Z4915,Z1528,Z1528⟩,⟨Z2541,(R Z5754 u36 36),Z2541,Z2541⟩,⟨Z3155,(R Z6836 u68 68),Z3155,Z3155⟩⟩,⟨⟨Z934,Z4224,Z934,Z934⟩,⟨Z1753,Z5103,Z1753,Z1753⟩,⟨Z2665,(R Z5992 u68 68),Z2665,Z2665⟩,⟨Z3275,(R Z6989 u70 70),Z3275,Z3275⟩⟩,⟨⟨(R u24 (R u21 Z1149 21) 24),Z4396,(R u24 (R u21 Z1149 21) 24),(R u24 (R u21 Z1149 21) 24)⟩,⟨(R u121 Z2093 121),Z5336,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2794,(R Z6158 u71 71),Z2794,Z2794⟩,⟨Z3447,(R Z7139 u71 71),Z3447,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3546,(R Z7172 u71 71),(R u1 Z17 1)⟩,⟨(R u24 Z1212 24),Z4452,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u44 Z2172 44),Z5383,(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨Z2839,Z6377,Z2839,Z2839⟩⟩,⟨⟨(R u74 Z506 74),Z3776,Z7564,(R u74 Z506 74)⟩,⟨(R u91 Z1427 91),Z4624,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2389,(R Z5550 u36 36),Z2389,Z2389⟩,⟨(R u121 Z2975 121),(R (R Z6715 u68 68) u70 70),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u80 Z806 80),(R Z4082 u36 36),Z7835,(R u80 Z806 80)⟩,⟨Z1552,Z4986,Z1552,Z1552⟩,⟨Z2577,Z5800,Z2577,Z2577⟩,⟨Z3195,(R Z6873 u68 68),Z3195,Z3195⟩⟩,⟨⟨(R u24 Z1007 24),Z4280,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R u104 Z1850 104),Z5146,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2690,(R Z6048 u70 70),Z2690,Z2690⟩,⟨Z3299,(R Z7026 u70 70),Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3579,Z7358,(R u65 Z34 65)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4502,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u44 Z2233 44),Z5406,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u24 Z2868 24),Z6515,(R u24 Z2868 24),(R u24 Z2868 24)⟩⟩,⟨⟨Z565,Z3817,Z7720,Z565⟩,⟨(R Z1499 u85 85),Z4668,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2430,Z5628,Z2430,Z2430⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z6742 u68 68) u71 71),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z830,Z4132,Z830,Z830⟩,⟨(R u91 Z1592 91),Z5036,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2593,Z5850,Z2593,Z2593⟩,⟨Z3211,(R (R Z6895 u70 70) u71 71),Z3211,Z3211⟩⟩,⟨⟨Z1095,Z4320,Z1095,Z1095⟩,⟨(R u101 Z1901 101),Z5188,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u37 (R u21 Z2716 21) 37),(R Z6096 u70 70),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨Z3319,(R Z7064 u71 71),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3637,Z7395,(R u1 Z99 1)⟩,⟨(R u91 Z1378 91),Z4542,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u101 Z2311 101),Z5450,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R Z2907 u88 88),Z6556,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨Z671,Z3854,Z7739,Z671⟩,⟨Z1515,Z4710,Z1515,Z1515⟩,⟨(R u104 Z2475 104),Z5728,(R u104 Z2475 104),(R u104 Z2475 104)⟩,⟨(R u57 Z3116 57),(R Z6796 u68 68),(R u57 Z3116 57),(R u57 Z3116 57)⟩⟩,⟨⟨Z916,Z4166,Z916,Z916⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5076,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2645,(R (R Z5958 u68 68) u71 71),Z2645,Z2645⟩,⟨Z3263,(R Z6950 u70 70),Z3263,Z3263⟩⟩,⟨⟨(R u24 Z1111 24),Z4360,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u101 Z1998 101),Z5304,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R Z2776 u38 38),(R Z6145 u71 71),(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3378,(R Z7123 u71 71),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u38 38),Z3699,Z7530,(R (R Z272 u5 5) u38 38)⟩,⟨(R u27 Z1395 27),(R Z4580 u36 36),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2353 u38 38),Z5505,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u121 Z2943 121),Z6662,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u80 Z713 80),Z3884,Z7768,(R u80 Z713 80)⟩,⟨Z1535,Z4931,Z1535,Z1535⟩,⟨Z2553,(R Z5770 u36 36),Z2553,Z2553⟩,⟨Z3172,(R Z6842 u68 68),Z3172,Z3172⟩⟩,⟨⟨(R u27 Z945 27),Z4242,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R Z1761 u102 102),Z5115,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2674,(R Z6006 u68 68),Z2674,Z2674⟩,⟨Z3279,(R Z6995 u70 70),Z3279,Z3279⟩⟩,⟨⟨(R u24 Z1154 24),Z4408,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u121 Z2109 121),Z5347,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R Z2803 u102 102),(R Z6162 u71 71),(R Z2803 u102 102),(R Z2803 u102 102)⟩,⟨Z3454,(R Z7143 u71 71),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3551,Z7317,(R u65 Z21 65)⟩,⟨(R u24 Z1223 24),Z4468,(R u24 Z1223 24),(R u24 Z1223 24)⟩,⟨Z2185,Z5390,Z2185,Z2185⟩,⟨Z2853,Z6387,Z2853,Z2853⟩⟩,⟨⟨(R u74 Z510 74),Z3784,Z7692,(R u74 Z510 74)⟩,⟨Z1446,Z4640,Z1446,Z1446⟩,⟨Z2404,Z5568,Z2404,Z2404⟩,⟨(R u121 Z2979 121),(R (R Z6722 u68 68) u70 70),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z4092,Z7840,(R u80 (R u72 Z811 72) 80)⟩,⟨(R u27 Z1560 27),Z4997,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2581,Z5816,Z2581,Z2581⟩,⟨Z3199,(R Z6877 u68 68),Z3199,Z3199⟩⟩,⟨⟨(R (R Z1036 u68 68) u88 88),Z4290,(R (R Z1036 u68 68) u88 88),(R (R Z1036 u68 68) u88 88)⟩,⟨(R u37 Z1879 37),Z5165,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2694,(R Z6068 u70 70),Z2694,Z2694⟩,⟨Z3303,(R Z7030 u70 70),Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3595,Z7364,(R u1 Z39 1)⟩,⟨Z1329,Z4512,Z1329,Z1329⟩,⟨(R u44 Z2242 44),Z5416,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u24 Z2877 24),Z6529,(R u24 Z2877 24),(R u24 Z2877 24)⟩⟩,⟨⟨(R u80 (R u74 Z603 74) 80),Z3822,Z7724,(R u80 (R u74 Z603 74) 80)⟩,⟨Z1503,Z4678,Z1503,Z1503⟩,⟨Z2435,(R Z5665 u36 36),Z2435,Z2435⟩,⟨(R u44 Z3072 44),(R (R Z6746 u68 68) u71 71),(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨(R u65 Z859 65),Z4142,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1606,Z5044,Z1606,Z1606⟩,⟨Z2618,Z5857,Z2618,Z2618⟩,⟨Z3239,(R (R Z6899 u70 70) u71 71),Z3239,Z3239⟩⟩,⟨⟨(R u24 (R u21 Z1099 21) 24),Z4328,(R u24 (R u21 Z1099 21) 24),(R u24 (R u21 Z1099 21) 24)⟩,⟨Z1958,Z5201,Z1958,Z1958⟩,⟨(R u101 Z2732 101),(R Z6113 u71 71),(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3327,(R Z7084 u71 71),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3644,Z7513,(R u65 Z129 65)⟩,⟨(R u91 Z1382 91),Z4552,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u101 Z2320 101),Z5462,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u57 Z2929 57),Z6562,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z691,Z3861,Z7756,Z691⟩,⟨Z1519,Z4720,Z1519,Z1519⟩,⟨(R u57 Z2490 57),Z5737,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨(R u121 Z3136 121),(R Z6802 u68 68),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z924,Z4180,Z924,Z924⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5081,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2649,(R Z5968 u68 68),Z2649,Z2649⟩,⟨Z3267,(R Z6956 u70 70),Z3267,Z3267⟩⟩,⟨⟨Z1139,Z4374,Z1139,Z1139⟩,⟨(R u104 (R u72 Z2047 72) 104),Z5320,(R u104 (R u72 Z2047 72) 104),(R u104 (R u72 Z2047 72) 104)⟩,⟨Z2780,(R Z6150 u71 71),Z2780,Z2780⟩,⟨Z3385,(R Z7127 u71 71),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R (R Z324 u5 5) u8 8),Z3743,Z7536,(R (R Z324 u5 5) u8 8)⟩,⟨(R u27 Z1399 27),Z4592,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2361,Z5516,Z2361,Z2361⟩,⟨(R u57 Z2947 57),Z6674,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z738,Z3891,Z7785,Z738⟩,⟨Z1539,Z4939,Z1539,Z1539⟩,⟨Z2558,(R Z5775 u36 36),Z2558,Z2558⟩,⟨Z3176,(R Z6846 u68 68),Z3176,Z3176⟩⟩,⟨⟨(R u91 Z973 91),Z4252,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R Z1787 u36 36),Z5122,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2678,(R Z6016 u68 68),Z2678,Z2678⟩,⟨Z3283,(R Z6999 u70 70),Z3283,Z3283⟩⟩,⟨⟨(R u21 Z1164 21),Z4416,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u44 Z2128 44),Z5356,(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨Z2811,(R Z6167 u71 71),Z2811,Z2811⟩,⟨Z3465,(R Z7160 u71 71),Z3465,Z3465⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3496,(R Z7165 u71 71),(R u1 Z6 1)⟩,⟨(R (R Z1199 u71 71) u88 88),Z4428,(R (R Z1199 u71 71) u88 88),(R (R Z1199 u71 71) u88 88)⟩,⟨Z2160,Z5369,Z2160,Z2160⟩,⟨Z2827,Z6290,Z2827,Z2827⟩⟩,⟨⟨(R u74 Z489 74),Z3750,Z7556,(R u74 Z489 74)⟩,⟨(R u27 Z1404 27),Z4604,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R Z2376 u102 102),Z5538,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨(R u57 Z2952 57),Z6693,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u80 Z751 80),Z4064,Z7791,(R u80 Z751 80)⟩,⟨Z1544,Z4957,Z1544,Z1544⟩,⟨Z2565,(R Z5785 u36 36),Z2565,Z2565⟩,⟨Z3183,(R Z6853 u68 68),Z3183,Z3183⟩⟩,⟨⟨Z985,Z4266,Z985,Z985⟩,⟨Z1811,Z5136,Z1811,Z1811⟩,⟨Z2683,(R Z6023 u68 68),Z2683,Z2683⟩,⟨Z3291,(R Z7006 u70 70),Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3569,Z7349,(R u65 Z27 65)⟩,⟨Z1254,Z4486,Z1254,Z1254⟩,⟨(R Z2221 u108 108),Z5399,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨Z2858,Z6394,Z2858,Z2858⟩⟩,⟨⟨(R u27 Z531 27),Z3795,Z7700,(R u27 Z531 27)⟩,⟨Z1470,Z4656,Z1470,Z1470⟩,⟨Z2415,Z5581,Z2415,Z2415⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z6729 u68 68) u70 70),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z4104,Z7845,(R u80 (R u72 Z818 72) 80)⟩,⟨(R u27 Z1572 27),(R Z5017 u36 36),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2586,Z5822,Z2586,Z2586⟩,⟨Z3204,(R Z6882 u68 68),Z3204,Z3204⟩⟩,⟨⟨(R u21 Z1044 21),Z4302,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z5175,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2700,(R Z6084 u70 70),Z2700,Z2700⟩,⟨Z3311,(R Z7035 u70 70),Z3311,Z3311⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3615,Z7384,(R u74 (R u65 Z70 65) 74)⟩,⟨(R u74 Z1350 74),Z4526,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2276,Z5428,Z2276,Z2276⟩,⟨Z2890,Z6536,Z2890,Z2890⟩⟩,⟨⟨(R Z643 u5 5),Z3830,Z7730,(R Z643 u5 5)⟩,⟨Z1508,Z4688,Z1508,Z1508⟩,⟨(R (R Z2459 u16 16) u40 40),Z5691,(R (R Z2459 u16 16) u40 40),(R (R Z2459 u16 16) u40 40)⟩,⟨Z3100,(R Z6770 u68 68),Z3100,Z3100⟩⟩,⟨⟨Z898,(R Z4152 u36 36),Z898,Z898⟩,⟨(R u80 Z1642 80),Z5061,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2630,Z5871,Z2630,Z2630⟩,⟨Z3251,(R Z6926 u70 70),Z3251,Z3251⟩⟩,⟨⟨(R u21 Z1104 21),Z4344,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u37 Z1973 37),Z5244,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2755,(R Z6130 u71 71),Z2755,Z2755⟩,⟨Z3353,(R Z7091 u71 71),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3661,Z7521,(R (R Z164 u8 8) u36 36)⟩,⟨(R u91 Z1388 91),(R Z4566 u36 36),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2333,(R Z5470 u36 36),Z2333,Z2333⟩,⟨(R u121 Z2934 121),Z6579,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u80 Z700 80),Z3875,Z7761,(R u80 Z700 80)⟩,⟨Z1525,Z4904,Z1525,Z1525⟩,⟨(R u121 Z2525 121),Z5750,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨(R u121 Z3144 121),(R Z6833 u68 68),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z931,Z4210,Z931,Z931⟩,⟨(R (R Z1735 u36 36) u38 38),Z5089,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2658,(R Z5989 u68 68),Z2658,Z2658⟩,⟨Z3272,(R Z6986 u70 70),Z3272,Z3272⟩⟩,⟨⟨(R (R Z1146 u70 70) u85 85),(R Z4384 u36 36),(R (R Z1146 u70 70) u85 85),(R (R Z1146 u70 70) u85 85)⟩,⟨(R u104 (R Z2058 u102 102) 104),Z5327,(R u104 (R Z2058 u102 102) 104),(R u104 (R Z2058 u102 102) 104)⟩,⟨Z2788,(R Z6155 u71 71),Z2788,Z2788⟩,⟨Z3443,(R Z7134 u71 71),Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3524,(R Z7169 u71 71),(R u1 Z11 1)⟩,⟨(R u24 Z1206 24),Z4444,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R Z2164 u108 108),(R Z5378 u36 36),(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨Z2831,Z6362,Z2831,Z2831⟩⟩,⟨⟨(R u74 Z501 74),Z3759,Z7561,(R u74 Z501 74)⟩,⟨(R u91 Z1424 91),Z4614,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2381 u102 102),(R Z5546 u36 36),(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨(R u57 Z2956 57),Z6704,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u80 Z760 80),Z4076,Z7795,(R u80 Z760 80)⟩,⟨Z1548,Z4979,Z1548,Z1548⟩,⟨Z2571,Z5797,Z2571,Z2571⟩,⟨Z3192,(R Z6870 u68 68),Z3192,Z3192⟩⟩,⟨⟨(R u24 Z1002 24),(R Z4274 u36 36),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1817,Z5141,Z1817,Z1817⟩,⟨Z2687,(R (R Z6030 u70 70) u71 71),Z2687,Z2687⟩,⟨Z3295,(R Z7023 u70 70),Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3575,Z7353,(R u65 Z31 65)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4496,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u44 Z2227 44),Z5403,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u24 Z2863 24),Z6496,(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩,⟨⟨(R u91 Z557 91),Z3813,Z7704,(R u91 Z557 91)⟩,⟨(R Z1495 u85 85),Z4662,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2424,Z5591,Z2424,Z2424⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z6737 u68 68) u71 71),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u80 Z822 80),Z4114,Z7849,(R u80 Z822 80)⟩,⟨(R u91 Z1586 91),Z5026,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2590,Z5847,Z2590,Z2590⟩,⟨Z3208,(R (R Z6890 u70 70) u71 71),Z3208,Z3208⟩⟩,⟨⟨(R u21 (R Z1066 u5 5) 21),Z4314,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u101 Z1897 101),Z5184,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u37 (R u21 Z2710 21) 37),(R Z6093 u70 70),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨Z3315,(R Z7059 u71 71),Z3315,Z3315⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3632,Z7388,(R u1 Z90 1)⟩,⟨Z1355,Z4536,Z1355,Z1355⟩,⟨(R u101 Z2304 101),Z5432,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u104 Z2897 104),Z6553,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨Z668,Z3839,Z7736,Z668⟩,⟨Z1512,Z4700,Z1512,Z1512⟩,⟨(R u104 Z2469 104),Z5721,(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨Z3105,(R Z6776 u68 68),Z3105,Z3105⟩⟩,⟨⟨Z907,Z4160,Z907,Z907⟩,⟨(R Z1654 u88 88),Z5071,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2641,(R (R Z5954 u68 68) u70 70),Z2641,Z2641⟩,⟨Z3259,(R Z6931 u70 70),Z3259,Z3259⟩⟩,⟨⟨(R u24 Z1108 24),Z4354,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u104 (R u101 Z1987 101) 104),Z5292,(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,⟨Z2768,(R Z6134 u71 71),Z2768,Z2768⟩,⟨Z3373,(R Z7118 u71 71),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3668,Z7527,(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u91 Z1392 91),(R Z4574 u36 36),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2348,Z5491,Z2348,Z2348⟩,⟨(R u121 Z2940 121),Z6596,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z707,Z3880,Z7765,Z707⟩,⟨Z1529,Z4916,Z1529,Z1529⟩,⟨Z2542,(R Z5757 u36 36),Z2542,Z2542⟩,⟨Z3158,(R Z6837 u68 68),Z3158,Z3158⟩⟩,⟨⟨Z935,Z4228,Z935,Z935⟩,⟨Z1754,Z5104,Z1754,Z1754⟩,⟨(R Z2670 u36 36),(R Z5993 u68 68),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3276,(R Z6990 u70 70),Z3276,Z3276⟩⟩,⟨⟨(R u24 (R u21 Z1150 21) 24),Z4398,(R u24 (R u21 Z1150 21) 24),(R u24 (R u21 Z1150 21) 24)⟩,⟨(R u121 Z2096 121),Z5337,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2797,(R Z6159 u71 71),Z2797,Z2797⟩,⟨Z3449,(R Z7140 u71 71),Z3449,Z3449⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3547,Z7310,(R (R u1 Z18 1) u5 5)⟩,⟨(R u24 Z1214 24),Z4456,(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨(R u44 Z2175 44),Z5386,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨Z2840,Z6379,Z2840,Z2840⟩⟩,⟨⟨(R u74 Z507 74),Z3778,Z7565,(R u74 Z507 74)⟩,⟨(R u91 Z1428 91),Z4628,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2392,Z5552,Z2392,Z2392⟩,⟨(R u121 Z2976 121),(R (R Z6717 u68 68) u70 70),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u80 (R u72 Z808 72) 80),(R Z4084 u36 36),Z7836,(R u80 (R u72 Z808 72) 80)⟩,⟨(R u27 Z1554 27),Z4994,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2578,Z5811,Z2578,Z2578⟩,⟨Z3196,(R Z6874 u68 68),Z3196,Z3196⟩⟩,⟨⟨(R u24 Z1008 24),Z4284,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u104 Z1856 104),(R Z5153 u36 36),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2691,(R Z6062 u70 70),Z2691,Z2691⟩,⟨Z3300,(R Z7027 u70 70),Z3300,Z3300⟩⟩⟩,⟨⟨⟨Z35,Z3589,Z7359,Z35⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4504,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u44 Z2235 44),Z5408,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨Z2870,Z6516,Z2870,Z2870⟩⟩,⟨⟨(R u44 Z574 44),Z3818,Z7721,(R u44 Z574 44)⟩,⟨Z1500,Z4672,Z1500,Z1500⟩,⟨Z2431,Z5636,Z2431,Z2431⟩,⟨Z3052,(R (R Z6743 u68 68) u71 71),Z3052,Z3052⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4134,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u91 Z1596 91),Z5038,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2594,Z5851,Z2594,Z2594⟩,⟨Z3219,(R (R Z6896 u70 70) u71 71),Z3219,Z3219⟩⟩,⟨⟨(R u24 (R u21 Z1096 21) 24),Z4322,(R u24 (R u21 Z1096 21) 24),(R u24 (R u21 Z1096 21) 24)⟩,⟨(R u101 Z1902 101),Z5189,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u37 (R u21 Z2719 21) 37),(R Z6098 u70 70),(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩,⟨Z3321,(R Z7065 u71 71),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3639,Z7396,(R u1 Z101 1)⟩,⟨(R u91 Z1379 91),Z4544,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u101 Z2313 101),Z5452,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 Z2915 57),Z6558,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z679,Z3858,Z7740,Z679⟩,⟨Z1516,Z4711,Z1516,Z1516⟩,⟨(R u104 (R u80 Z2476 80) 104),Z5734,(R u104 (R u80 Z2476 80) 104),(R u104 (R u80 Z2476 80) 104)⟩,⟨(R u57 Z3117 57),(R Z6797 u68 68),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z920,Z4168,Z920,Z920⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5077,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2646,(R (R Z5959 u68 68) u71 71),Z2646,Z2646⟩,⟨Z3264,(R Z6953 u70 70),Z3264,Z3264⟩⟩,⟨⟨Z1112,Z4364,Z1112,Z1112⟩,⟨(R u104 Z2043 104),Z5305,(R u104 Z2043 104),(R u104 Z2043 104)⟩,⟨(R Z2777 u38 38),(R Z6146 u71 71),(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3380,(R Z7124 u71 71),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R (R Z321 u5 5) u8 8),Z3727,Z7533,(R (R Z321 u5 5) u8 8)⟩,⟨(R u27 Z1396 27),(R Z4582 u36 36),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2354 u38 38),Z5506,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u121 Z2944 121),Z6665,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u74 Z716 74),Z3886,Z7782,(R u74 Z716 74)⟩,⟨Z1536,Z4932,Z1536,Z1536⟩,⟨Z2554,(R Z5771 u36 36),Z2554,Z2554⟩,⟨Z3173,(R Z6843 u68 68),Z3173,Z3173⟩⟩,⟨⟨(R u27 Z954 27),Z4244,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R Z1763 u102 102),Z5116,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2675,(R Z6007 u68 68),Z2675,Z2675⟩,⟨Z3280,(R Z6996 u70 70),Z3280,Z3280⟩⟩,⟨⟨(R u24 Z1155 24),Z4410,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2112,Z5348,Z2112,Z2112⟩,⟨(R Z2804 u102 102),(R Z6164 u71 71),(R Z2804 u102 102),(R Z2804 u102 102)⟩,⟨Z3456,(R Z7144 u71 71),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3563,Z7318,(R u65 Z22 65)⟩,⟨(R u24 (R Z1224 u8 8) 24),Z4470,(R u24 (R Z1224 u8 8) 24),(R u24 (R Z1224 u8 8) 24)⟩,⟨Z2207,Z5393,Z2207,Z2207⟩,⟨Z2854,Z6388,Z2854,Z2854⟩⟩,⟨⟨(R u74 Z511 74),Z3786,Z7693,(R u74 Z511 74)⟩,⟨Z1447,Z4644,Z1447,Z1447⟩,⟨Z2406,Z5569,Z2406,Z2406⟩,⟨(R u121 Z2980 121),(R (R Z6725 u68 68) u70 70),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z4094,Z7841,(R u80 (R u72 Z812 72) 80)⟩,⟨(R u27 Z1565 27),Z4999,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2582,Z5817,Z2582,Z2582⟩,⟨Z3200,(R Z6878 u68 68),Z3200,Z3200⟩⟩,⟨⟨(R Z1037 u88 88),Z4292,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u37 Z1880 37),Z5166,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2695,(R Z6077 u70 70),Z2695,Z2695⟩,⟨Z3305,(R Z7031 u70 70),Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3603,Z7366,(R u1 Z41 1)⟩,⟨(R Z1330 u10 10),(R Z4514 u36 36),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u44 (R Z2244 u36 36) 44),Z5420,(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,⟨(R Z2880 u40 40),Z6530,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨Z621,Z3823,Z7725,Z621⟩,⟨Z1504,Z4680,Z1504,Z1504⟩,⟨(R u44 Z2436 44),(R Z5669 u36 36),(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3074,(R (R Z6747 u68 68) u71 71),Z3074,Z3074⟩⟩,⟨⟨(R u65 Z866 65),Z4144,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u24 Z1615 24),Z5045,(R u24 Z1615 24),(R u24 Z1615 24)⟩,⟨Z2621,Z5863,Z2621,Z2621⟩,⟨Z3240,(R (R Z6900 u70 70) u71 71),Z3240,Z3240⟩⟩,⟨⟨(R u21 Z1100 21),(R Z4330 u36 36),(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u37 Z1969 37),Z5205,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u101 Z2734 101),(R Z6114 u71 71),(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3339,(R Z7085 u71 71),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3645,Z7516,(R u65 Z130 65)⟩,⟨(R u91 Z1383 91),(R Z4556 u36 36),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u101 Z2322 101),Z5463,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z2930 121),Z6564,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R (R Z692 u10 10) u16 16),Z3862,Z7757,(R (R Z692 u10 10) u16 16)⟩,⟨Z1520,Z4722,Z1520,Z1520⟩,⟨(R u57 Z2493 57),Z5739,(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨(R u121 Z3137 121),(R Z6803 u68 68),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z926,Z4182,Z926,Z926⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5082,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2651,(R Z5973 u68 68),Z2651,Z2651⟩,⟨Z3268,(R Z6957 u70 70),Z3268,Z3268⟩⟩,⟨⟨(R (R (R Z1142 u70 70) u85 85) u88 88),Z4376,(R (R (R Z1142 u70 70) u85 85) u88 88),(R (R (R Z1142 u70 70) u85 85) u88 88)⟩,⟨(R u104 Z2054 104),Z5321,(R u104 Z2054 104),(R u104 Z2054 104)⟩,⟨Z2781,(R Z6151 u71 71),Z2781,Z2781⟩,⟨Z3386,(R Z7128 u71 71),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z434 65) 74),Z3745,Z7537,(R u74 (R u65 Z434 65) 74)⟩,⟨(R u27 Z1400 27),Z4594,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2367,Z5525,Z2367,Z2367⟩,⟨(R u57 Z2948 57),Z6678,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z739,Z4050,Z7786,Z739⟩,⟨Z1540,Z4940,Z1540,Z1540⟩,⟨Z2560,(R Z5776 u36 36),Z2560,Z2560⟩,⟨Z3178,(R Z6847 u68 68),Z3178,Z3178⟩⟩,⟨⟨(R u91 Z977 91),Z4254,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R Z1788 u36 36),Z5125,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2679,(R Z6018 u68 68),Z2679,Z2679⟩,⟨Z3284,(R Z7000 u70 70),Z3284,Z3284⟩⟩,⟨⟨(R (R (R Z1195 u71 71) u85 85) u88 88),Z4418,(R (R (R Z1195 u71 71) u85 85) u88 88),(R (R (R Z1195 u71 71) u85 85) u88 88)⟩,⟨(R u44 Z2131 44),Z5359,(R u44 Z2131 44),(R u44 Z2131 44)⟩,⟨Z2813,(R Z6168 u71 71),Z2813,Z2813⟩,⟨Z3488,(R Z7161 u71 71),Z3488,Z3488⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3517,(R Z7166 u71 71),(R u1 Z7 1)⟩,⟨(R u24 Z1202 24),(R Z4432 u36 36),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u74 Z2161 74),(R Z5374 u36 36),(R u74 Z2161 74),(R u74 Z2161 74)⟩,⟨Z2828,Z6292,Z2828,Z2828⟩⟩,⟨⟨(R u74 Z497 74),Z3754,Z7557,(R u74 Z497 74)⟩,⟨(R u91 Z1421 91),Z4608,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2377 u102 102),Z5539,(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨(R u57 Z2953 57),Z6694,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u80 Z753 80),Z4066,Z7792,(R u80 Z753 80)⟩,⟨Z1545,Z4959,Z1545,Z1545⟩,⟨Z2567,(R Z5786 u36 36),Z2567,Z2567⟩,⟨Z3186,(R Z6854 u68 68),Z3186,Z3186⟩⟩,⟨⟨Z989,Z4268,Z989,Z989⟩,⟨Z1812,Z5137,Z1812,Z1812⟩,⟨Z2684,(R Z6024 u68 68),Z2684,Z2684⟩,⟨Z3292,(R Z7007 u70 70),Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3570,Z7350,(R u65 Z28 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4488,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2222,Z5400,Z2222,Z2222⟩,⟨Z2859,Z6396,Z2859,Z2859⟩⟩,⟨⟨(R u91 Z546 91),Z3799,Z7701,(R u91 Z546 91)⟩,⟨Z1476,Z4658,Z1476,Z1476⟩,⟨Z2418,Z5582,Z2418,Z2418⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z6730 u68 68) u70 70),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u80 Z819 80),Z4108,Z7846,(R u80 Z819 80)⟩,⟨(R u91 Z1580 91),(R Z5018 u36 36),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2587,Z5828,Z2587,Z2587⟩,⟨Z3205,(R Z6883 u68 68),Z3205,Z3205⟩⟩,⟨⟨(R u21 Z1046 21),Z4304,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R u101 Z1894 101),Z5178,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u37 Z2703 37),(R Z6086 u70 70),(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3312,(R Z7036 u70 70),Z3312,Z3312⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3616,Z7385,(R u65 Z71 65)⟩,⟨Z1351,Z4528,Z1351,Z1351⟩,⟨(R u37 Z2278 37),Z5429,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u104 Z2891 104),Z6546,(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R Z644 u5 5),Z3833,Z7731,(R Z644 u5 5)⟩,⟨Z1509,Z4690,Z1509,Z1509⟩,⟨(R u104 Z2463 104),Z5695,(R u104 Z2463 104),(R u104 Z2463 104)⟩,⟨(R Z3101 u108 108),(R Z6773 u68 68),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z901,Z4154,Z901,Z901⟩,⟨(R u80 Z1644 80),Z5066,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2632,Z5872,Z2632,Z2632⟩,⟨Z3252,(R Z6927 u70 70),Z3252,Z3252⟩⟩,⟨⟨(R u21 Z1105 21),Z4346,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u37 Z1974 37),Z5245,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2758,(R Z6131 u71 71),Z2758,Z2758⟩,⟨Z3357,(R Z7092 u71 71),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3663,Z7522,(R (R Z166 u8 8) u36 36)⟩,⟨(R u91 Z1389 91),(R Z4568 u36 36),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2341,Z5474,Z2341,Z2341⟩,⟨(R u121 Z2935 121),Z6590,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u80 Z701 80),Z3876,Z7762,(R u80 Z701 80)⟩,⟨Z1526,Z4905,Z1526,Z1526⟩,⟨(R u121 Z2529 121),Z5751,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨(R u121 Z3149 121),(R Z6834 u68 68),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z932,Z4212,Z932,Z932⟩,⟨(R Z1737 u38 38),Z5090,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2660,(R Z5990 u68 68),Z2660,Z2660⟩,⟨Z3273,(R Z6987 u70 70),Z3273,Z3273⟩⟩,⟨⟨(R (R Z1147 u70 70) u88 88),Z4390,(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨(R u57 Z2067 57),(R Z5330 u36 36),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2790,(R Z6156 u71 71),Z2790,Z2790⟩,⟨Z3445,(R Z7135 u71 71),Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3525,(R Z7170 u71 71),(R u1 Z15 1)⟩,⟨(R u24 Z1208 24),Z4446,(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z2170,(R Z5379 u36 36),Z2170,Z2170⟩,⟨Z2834,Z6363,Z2834,Z2834⟩⟩,⟨⟨(R u74 Z504 74),Z3763,Z7562,(R u74 Z504 74)⟩,⟨(R u91 Z1425 91),Z4616,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2382,(R Z5547 u36 36),Z2382,Z2382⟩,⟨(R u121 Z2973 121),Z6710,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z776 u71 71),Z4078,Z7833,(R Z776 u71 71)⟩,⟨Z1549,Z4983,Z1549,Z1549⟩,⟨Z2573,Z5798,Z2573,Z2573⟩,⟨Z3193,(R Z6871 u68 68),Z3193,Z3193⟩⟩,⟨⟨Z1005,(R Z4276 u36 36),Z1005,Z1005⟩,⟨(R u104 Z1845 104),Z5144,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2688,(R (R Z6032 u70 70) u71 71),Z2688,Z2688⟩,⟨Z3296,(R Z7024 u70 70),Z3296,Z3296⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3577,Z7356,(R u65 Z32 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4498,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u44 Z2229 44),Z5404,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨Z2864,Z6513,Z2864,Z2864⟩⟩,⟨⟨(R u91 Z558 91),Z3814,Z7718,(R u91 Z558 91)⟩,⟨Z1496,Z4664,Z1496,Z1496⟩,⟨Z2427,Z5595,Z2427,Z2427⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z6738 u68 68) u71 71),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z4116,Z7850,(R u80 (R u72 Z823 72) 80)⟩,⟨(R u91 Z1590 91),Z5029,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2591,Z5848,Z2591,Z2591⟩,⟨Z3209,(R (R Z6891 u70 70) u71 71),Z3209,Z3209⟩⟩,⟨⟨(R u21 (R Z1067 u5 5) 21),Z4316,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u101 Z1898 101),Z5185,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u37 Z2712 37),(R Z6094 u70 70),(R u37 Z2712 37),(R u37 Z2712 37)⟩,⟨Z3316,(R Z7062 u71 71),Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3633,Z7392,(R u1 Z91 1)⟩,⟨(R u27 Z1368 27),Z4538,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u101 Z2307 101),Z5443,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u104 Z2899 104),Z6554,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨Z669,Z3840,Z7737,Z669⟩,⟨Z1513,Z4704,Z1513,Z1513⟩,⟨(R u104 (R u80 Z2470 80) 104),Z5723,(R u104 (R u80 Z2470 80) 104),(R u104 (R u80 Z2470 80) 104)⟩,⟨(R u57 Z3106 57),(R Z6777 u68 68),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z908,Z4162,Z908,Z908⟩,⟨Z1659,Z5074,Z1659,Z1659⟩,⟨Z2642,(R (R Z5956 u68 68) u70 70),Z2642,Z2642⟩,⟨Z3260,(R Z6948 u70 70),Z3260,Z3260⟩⟩,⟨⟨(R u24 Z1109 24),Z4356,(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨(R u101 Z1995 101),Z5293,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2771,(R Z6135 u71 71),Z2771,Z2771⟩,⟨Z3375,(R Z7119 u71 71),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z3670,Z7528,(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u91 Z1393 91),(R Z4576 u36 36),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2350 u38 38),Z5493,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u121 Z2941 121),Z6598,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u80 (R u74 Z709 74) 80),Z3881,Z7766,(R u80 (R u74 Z709 74) 80)⟩,⟨Z1531,Z4921,Z1531,Z1531⟩,⟨Z2547,(R Z5761 u36 36),Z2547,Z2547⟩,⟨Z3160,(R Z6838 u68 68),Z3160,Z3160⟩⟩,⟨⟨Z936,Z4230,Z936,Z936⟩,⟨(R Z1759 u102 102),(R Z5105 u36 36),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R Z2672 u36 36),(R Z5995 u68 68),(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3277,(R Z6991 u70 70),Z3277,Z3277⟩⟩,⟨⟨(R u24 (R u21 Z1151 21) 24),Z4404,(R u24 (R u21 Z1151 21) 24),(R u24 (R u21 Z1151 21) 24)⟩,⟨(R u121 Z2102 121),Z5338,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R Z2800 u102 102),(R Z6160 u71 71),(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3451,(R Z7141 u71 71),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3548,Z7311,(R u65 Z19 65)⟩,⟨(R u24 Z1216 24),Z4460,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R u44 Z2179 44),Z5387,(R u44 Z2179 44),(R u44 Z2179 44)⟩,⟨Z2841,Z6385,Z2841,Z2841⟩⟩,⟨⟨(R u74 Z508 74),Z3780,Z7688,(R u74 Z508 74)⟩,⟨(R u91 Z1429 91),Z4632,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2401,Z5555,Z2401,Z2401⟩,⟨(R u121 Z2977 121),(R (R Z6720 u68 68) u70 70),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u80 Z809 80),Z4086,Z7837,(R u80 Z809 80)⟩,⟨(R u27 Z1558 27),Z4995,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2579,Z5812,Z2579,Z2579⟩,⟨Z3197,(R Z6875 u68 68),Z3197,Z3197⟩⟩,⟨⟨Z1019,Z4286,Z1019,Z1019⟩,⟨(R (R Z1868 u68 68) u108 108),(R Z5154 u36 36),(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨Z2692,(R Z6064 u70 70),Z2692,Z2692⟩,⟨Z3301,(R Z7028 u70 70),Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3591,Z7360,(R u1 Z36 1)⟩,⟨Z1307,Z4506,Z1307,Z1307⟩,⟨(R u44 Z2236 44),Z5409,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u24 Z2872 24),Z6518,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u44 Z585 44),Z3820,Z7722,(R u44 Z585 44)⟩,⟨Z1501,Z4674,Z1501,Z1501⟩,⟨Z2432,Z5644,Z2432,Z2432⟩,⟨(R u44 Z3066 44),(R (R Z6744 u68 68) u71 71),(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4136,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u91 Z1597 91),Z5039,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2600,Z5853,Z2600,Z2600⟩,⟨Z3233,(R (R Z6897 u70 70) u71 71),Z3233,Z3233⟩⟩,⟨⟨(R u24 (R u21 Z1097 21) 24),Z4324,(R u24 (R u21 Z1097 21) 24),(R u24 (R u21 Z1097 21) 24)⟩,⟨(R u101 Z1903 101),Z5191,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u37 (R u21 Z2720 21) 37),(R Z6100 u70 70),(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨Z3322,(R Z7066 u71 71),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3641,Z7397,(R u1 Z103 1)⟩,⟨(R u91 Z1380 91),Z4546,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u101 Z2316 101),Z5457,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 Z2916 57),Z6560,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z680,Z3859,Z7754,Z680⟩,⟨Z1517,Z4712,Z1517,Z1517⟩,⟨(R u80 Z2477 80),Z5735,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨(R u57 Z3118 57),(R Z6800 u68 68),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z921,Z4176,Z921,Z921⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z5078 u36 36),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2647,(R (R Z5960 u68 68) u71 71),Z2647,Z2647⟩,⟨Z3265,(R Z6954 u70 70),Z3265,Z3265⟩⟩,⟨⟨Z1114,Z4368,Z1114,Z1114⟩,⟨(R u104 (R u72 Z2044 72) 104),Z5315,(R u104 (R u72 Z2044 72) 104),(R u104 (R u72 Z2044 72) 104)⟩,⟨(R Z2778 u38 38),(R Z6147 u71 71),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3382,(R Z7125 u71 71),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R (R Z322 u5 5) u8 8),Z3729,Z7534,(R (R Z322 u5 5) u8 8)⟩,⟨(R u27 Z1397 27),(R Z4584 u36 36),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2356,Z5507,Z2356,Z2356⟩,⟨(R u121 Z2945 121),Z6666,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z724,Z3887,Z7783,Z724⟩,⟨Z1537,Z4935,Z1537,Z1537⟩,⟨Z2555,(R Z5772 u36 36),Z2555,Z2555⟩,⟨Z3174,(R Z6844 u68 68),Z3174,Z3174⟩⟩,⟨⟨(R u91 Z967 91),Z4246,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1765,Z5119,Z1765,Z1765⟩,⟨Z2676,(R Z6010 u68 68),Z2676,Z2676⟩,⟨Z3281,(R Z6997 u70 70),Z3281,Z3281⟩⟩,⟨⟨(R u24 Z1157 24),Z4412,(R u24 Z1157 24),(R u24 Z1157 24)⟩,⟨Z2117,Z5349,Z2117,Z2117⟩,⟨(R Z2805 u102 102),(R Z6165 u71 71),(R Z2805 u102 102),(R Z2805 u102 102)⟩,⟨Z3460,(R Z7158 u71 71),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3564,Z7319,(R u65 Z23 65)⟩,⟨(R u24 (R Z1225 u8 8) 24),Z4472,(R u24 (R Z1225 u8 8) 24),(R u24 (R Z1225 u8 8) 24)⟩,⟨(R Z2217 u108 108),Z5394,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨Z2855,Z6389,Z2855,Z2855⟩⟩,⟨⟨Z512,Z3787,Z7694,Z512⟩,⟨(R u21 Z1455 21),Z4648,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2408,Z5572,Z2408,Z2408⟩,⟨(R u121 Z2981 121),(R (R Z6726 u68 68) u70 70),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u80 (R u72 Z814 72) 80),Z4096,Z7842,(R u80 (R u72 Z814 72) 80)⟩,⟨(R u27 Z1566 27),Z5000,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2583,Z5819,Z2583,Z2583⟩,⟨Z3201,(R Z6879 u68 68),Z3201,Z3201⟩⟩,⟨⟨(R (R Z1038 u68 68) u88 88),Z4296,(R (R Z1038 u68 68) u88 88),(R (R Z1038 u68 68) u88 88)⟩,⟨(R u37 Z1882 37),Z5172,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2696,(R Z6078 u70 70),Z2696,Z2696⟩,⟨Z3306,(R Z7032 u70 70),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3604,Z7367,(R u1 Z42 1)⟩,⟨(R Z1331 u10 10),(R Z4516 u36 36),(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R u44 (R Z2245 u36 36) 44),(R Z5421 u36 36),(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨Z2886,Z6531,Z2886,Z2886⟩⟩,⟨⟨Z628,Z3824,Z7726,Z628⟩,⟨Z1505,Z4682,Z1505,Z1505⟩,⟨Z2438,Z5683,Z2438,Z2438⟩,⟨Z3089,(R Z6765 u68 68),Z3089,Z3089⟩⟩,⟨⟨Z883,Z4146,Z883,Z883⟩,⟨(R u24 Z1621 24),Z5048,(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨Z2623,Z5866,Z2623,Z2623⟩,⟨Z3245,(R Z6918 u70 70),Z3245,Z3245⟩⟩,⟨⟨(R u21 Z1101 21),(R Z4332 u36 36),(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u37 Z1970 37),Z5235,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u101 Z2738 101),(R Z6125 u71 71),(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3341,(R Z7086 u71 71),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u71 71),Z3647,Z7517,(R (R Z139 u68 68) u71 71)⟩,⟨(R u91 Z1384 91),(R Z4558 u36 36),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2325,(R Z5464 u36 36),Z2325,Z2325⟩,⟨(R u121 Z2931 121),Z6566,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R (R Z694 u10 10) u16 16),Z3866,Z7758,(R (R Z694 u10 10) u16 16)⟩,⟨Z1521,Z4724,Z1521,Z1521⟩,⟨(R u57 Z2497 57),Z5747,(R u57 Z2497 57),(R u57 Z2497 57)⟩,⟨(R u121 Z3138 121),(R Z6804 u68 68),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z927,Z4184,Z927,Z927⟩,⟨Z1712,Z5084,Z1712,Z1712⟩,⟨Z2652,(R Z5974 u68 68),Z2652,Z2652⟩,⟨Z3269,(R Z6958 u70 70),Z3269,Z3269⟩⟩,⟨⟨(R (R Z1143 u85 85) u88 88),Z4378,(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,⟨(R u104 (R u72 Z2055 72) 104),Z5323,(R u104 (R u72 Z2055 72) 104),(R u104 (R u72 Z2055 72) 104)⟩,⟨Z2783,(R Z6152 u71 71),Z2783,Z2783⟩,⟨Z3388,(R Z7131 u71 71),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z437 65) 74),Z3746,Z7553,(R u74 (R u65 Z437 65) 74)⟩,⟨(R u27 Z1401 27),Z4596,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2368,Z5529,Z2368,Z2368⟩,⟨(R u57 Z2949 57),Z6681,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z742,Z4052,Z7787,Z742⟩,⟨Z1541,Z4945,Z1541,Z1541⟩,⟨Z2562,(R Z5779 u36 36),Z2562,Z2562⟩,⟨Z3179,(R Z6850 u68 68),Z3179,Z3179⟩⟩,⟨⟨(R u91 Z979 91),Z4256,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R Z1789 u36 36),Z5127,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2680,(R Z6020 u68 68),Z2680,Z2680⟩,⟨Z3286,(R Z7003 u70 70),Z3286,Z3286⟩⟩,⟨⟨(R (R Z1196 u85 85) u88 88),Z4420,(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨Z2148,Z5360,Z2148,Z2148⟩,⟨Z2815,Z6251,Z2815,Z2815⟩,⟨Z3489,(R Z7162 u71 71),Z3489,Z3489⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39227 ok39227)
