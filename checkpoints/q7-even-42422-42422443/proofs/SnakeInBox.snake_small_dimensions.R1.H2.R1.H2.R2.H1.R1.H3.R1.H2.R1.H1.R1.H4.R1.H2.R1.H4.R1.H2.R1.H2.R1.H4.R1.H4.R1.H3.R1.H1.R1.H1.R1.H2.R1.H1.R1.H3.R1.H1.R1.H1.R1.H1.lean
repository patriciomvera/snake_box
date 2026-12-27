import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s34060 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309861) (lf 57349) (lf 57349)) (node (lf 125906229469349) (lf 16644137080) (lf 125906229469349) (lf 125906229469349)) (node (lf 114912455614601) (lf 9298275991627431346204) (lf 114912455614601) (lf 114912455614601)) (node (lf 130857387704518) (lf 7231790286609372577804) (lf 130857387704518) (lf 130857387704518))) (node (node (lf 40134926082057) (lf 3391829) (lf 40134926082057) (lf 40134926082057)) (node (lf 91277957943850287122137102) (lf 1026926277485690944) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14698569875) (lf 9372062974519473537064) (lf 14698569875) (lf 14698569875)) (node (lf 62129722499121) (lf 107761669537806) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 46731190542357) (lf 3375485) (lf 46731190542357) (lf 46731190542357)) (node (lf 16711622837) (lf 1135030260728823904) (lf 16711622837) (lf 16711622837)) (node (lf 1117015867118911640) (lf 138555109113976) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 68727732019261) (lf 120956614574106) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 15944730714125) (lf 1116999920441557020) (lf 15944730714125) (lf 15944730714125)) (node (lf 17114325151) (lf 7895918118056491204636) (lf 17114325151) (lf 17114325151)) (node (lf 140202699612319) (lf 9445363544462503018504) (lf 140202699612319) (lf 140202699612319)) (node (lf 70926889590849) (lf 7305757420083579682852) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 1138823) (lf 3211569) (lf 1138823) (lf 1138823)) (node (lf 15503532199) (lf 1144009972192886830) (lf 15503532199) (lf 15503532199)) (node (lf 1925327) (lf 138549069316126) (lf 1925327) (lf 1925327)) (node (lf 16040943843) (lf 122055186694156) (lf 16040943843) (lf 16040943843))) (node (node (lf 1269899) (lf 3162463) (lf 1269899) (lf 1269899)) (node (lf 62126769446959) (lf 1026930679290298440) (lf 62126769446959) (lf 62126769446959)) (node (lf 16443482325) (lf 138550545711156) (lf 16443482325) (lf 16443482325)) (node (lf 8389599349) (lf 103364025614356) (lf 8389599349) (lf 8389599349))) (node (node (lf 117110136348821) (lf 13087473688) (lf 117110136348821) (lf 117110136348821)) (node (lf 104466222637210) (lf 1135033563021803622) (lf 104466222637210) (lf 104466222637210)) (node (lf 16846151899) (lf 954865383100809274) (lf 16846151899) (lf 16846151899)) (node (lf 139105067049149) (lf 120958090969136) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 121508719730843) (lf 1008913529518686238) (lf 121508719730843) (lf 121508719730843)) (node (lf 9445602264933595545776) (lf 95667980976156) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 123710025212113) (lf 6936669400828223897608) (lf 123710025212113) (lf 123710025212113)) (node (lf 141303956119745) (lf 8707755018878469062716) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 1409392645) (lf 3506491) (lf 1409392645) (lf 1409392645)) (node (lf 10920724715757726105608) (lf 107214464221236) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 7449862223) (lf 109962437656616) (lf 7449862223) (lf 7449862223)) (node (lf 16913375460) (lf 8117459182130410602508) (lf 16913375460) (lf 16913375460))) (node (node (lf 13892837519) (lf 3539303) (lf 13892837519) (lf 13892837519)) (node (lf 101716973625493) (lf 1035944471856726100) (lf 101716973625493) (lf 101716973625493)) (node (lf 14967038151) (lf 116561655005256) (lf 14967038151) (lf 14967038151)) (node (lf 16980549813) (lf 103364025614356) (lf 16980549813) (lf 16980549813))) (node (node (lf 10671546503) (lf 107212585173016) (lf 10671546503) (lf 10671546503)) (node (lf 11658900734477227950108) (lf 7084306412609045069848) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 12839366271999406669852) (lf 1008916275210747976) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 9445872510601273245884) (lf 122058944790596) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 52231030431759) (lf 954855489308098600) (lf 52231030431759) (lf 52231030431759)) (node (lf 11953868501719538221060) (lf 7379481341585722294300) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 15772475619) (lf 140746616209416) (lf 15772475619) (lf 15772475619)) (node (lf 3211529) (lf 130855037943876) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1105927) (lf 3162439) (lf 1105927) (lf 1105927)) (node (lf 163831125229602) (lf 1035935129162006586) (lf 163831125229602) (lf 163831125229602)) (node (lf 1513262256791076936) (lf 9150449844055423057960) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 140203773452463) (lf 90169483231246) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 114361021612168) (lf 3359091) (lf 114361021612168) (lf 114361021612168)) (node (lf 1368215) (lf 117657073221718) (lf 1368215) (lf 1368215)) (node (lf 16711868569) (lf 136353804124246) (lf 16711868569) (lf 16711868569)) (node (lf 8389615707) (lf 103364428267546) (lf 8389615707) (lf 8389615707))) (node (node (lf 10404224882845128286226) (lf 837755301926486044) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 8523358271) (lf 9150368770466037219352) (lf 8523358271) (lf 8523358271)) (node (lf 69825498701915) (lf 1008923971792142422) (lf 69825498701915) (lf 69825498701915)) (node (lf 1153061709118423230) (lf 140751448047696) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 319523) (lf 13087752250) (lf 319523) (lf 319523)) (node (lf 127008023109831) (lf 9371846795140289593372) (lf 127008023109831) (lf 127008023109831)) (node (lf 130307497435301) (lf 114358336749576) (lf 130307497435301) (lf 130307497435301)) (node (lf 3227925) (lf 9445723872015111913552) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 155655) (lf 3424553) (lf 155655) (lf 155655)) (node (lf 1026919682362613922) (lf 17046790270) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 13490495625) (lf 6420223629252828135454) (lf 13490495625) (lf 13490495625)) (node (lf 1071983720075411622) (lf 9445399575458545303564) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 9740205152083657170950) (lf 3408215) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 131404458762415) (lf 105562445316160) (lf 131404458762415) (lf 131404458762415)) (node (lf 64327672045637) (lf 109962840309806) (lf 64327672045637) (lf 64327672045637)) (node (lf 1007733) (lf 8781650056275731136526) (lf 1007733) (lf 1007733))) (node (node (lf 83418980840614172431630340) (lf 3506557) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12416524441) (lf 1035953271707844708) (lf 12416524441) (lf 12416524441)) (node (lf 8255152219) (lf 900815590502498350) (lf 8255152219) (lf 8255152219)) (node (lf 68727329366109) (lf 103365099356196) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 51129237069837) (lf 1144021518205829148) (lf 51129237069837) (lf 51129237069837)) (node (lf 96718788228421268288241712) (lf 92369446043676) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 9371954918371161194654) (lf 78074452492296) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 70926621089889) (lf 103365904662576) (lf 70926621089889) (lf 70926621089889)))) (node (node (node (lf 1204363) (lf 3391797) (lf 1204363) (lf 1204363)) (node (lf 15503581351) (lf 900818890849321012) (lf 15503581351) (lf 15503581351)) (node (lf 1925339) (lf 9297942726354516951070) (lf 1925339) (lf 1925339)) (node (lf 68726792478821) (lf 140746884644876) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 17985404941) (lf 3342687) (lf 17985404941) (lf 17985404941)) (node (lf 1369155863667154984) (lf 1117002668079775816) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 16443416725) (lf 117660227125306) (lf 16443416725) (lf 16443416725)) (node (lf 8389566565) (lf 120956211920916) (lf 8389566565) (lf 8389566565))) (node (node (lf 7822230218758660702340) (lf 864774700667502616) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 137451705688218) (lf 138547794247792) (lf 137451705688218) (lf 137451705688218)) (node (lf 9224371956933029675162) (lf 9298059838636526469184) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141304224653533) (lf 130853695766576) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 121508719730829) (lf 1134993976845107230) (lf 121508719730829) (lf 121508719730829)) (node (lf 1153027620096901296) (lf 109961632350236) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 141302345490641) (lf 9445426594857286320136) (lf 141302345490641) (lf 141302345490641)) (node (lf 1157564758855778496) (lf 129754989428796) (lf 1157564758855778496) (lf 1157564758855778496)))) (node (node (node (lf 4630683653) (lf 3309885) (lf 4630683653) (lf 4630683653)) (node (lf 92919941079177) (lf 1135014320561684532) (lf 92919941079177) (lf 92919941079177)) (node (lf 14966989007) (lf 11275206696) (lf 14966989007) (lf 14966989007)) (node (lf 69826572574823) (lf 120955675049996) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 14026924173) (lf 3260781) (lf 14026924173) (lf 14026924173)) (node (lf 134702322458773) (lf 1117009265149542484) (lf 134702322458773) (lf 134702322458773)) (node (lf 118211661586583) (lf 136352864600136) (lf 118211661586583) (lf 118211661586583)) (node (lf 9298276040562678857908) (lf 108861583835156) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1261038683667218452) (lf 1135014318682636312) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 106115557138589) (lf 9297915701458217795608) (lf 106115557138589) (lf 106115557138589)) (node (lf 139103322218715) (lf 1117002666804641864) (lf 139103322218715) (lf 139103322218715)) (node (lf 14093889002893577273406) (lf 140750642741316) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 105014032031887) (lf 1026927928699289640) (lf 105014032031887) (lf 105014032031887)) (node (lf 1026937276696404162) (lf 9371729701549977747484) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1876069) (lf 96766150443016) (lf 1876069) (lf 1876069)) (node (lf 3195149) (lf 8781587036667273412678) (lf 3195149) (lf 3195149)))) (node (node (node (lf 2617368583) (lf 3162443) (lf 2617368583) (lf 2617368583)) (node (lf 1433647) (lf 1135009370007896122) (lf 1433647) (lf 1433647)) (node (lf 14027448521) (lf 900812291967615016) (lf 14027448521) (lf 14027448521)) (node (lf 1076488969238724782) (lf 108861181181966) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 10109185061857406386195) (lf 3506547) (lf 10109185061857406386195) (lf 10109185061857406386195)) (node (lf 3825639465) (lf 1135024763170685014) (lf 3825639465) (lf 3825639465)) (node (lf 16711852233) (lf 15033303136) (lf 16711852233) (lf 16711852233)) (node (lf 17114833147) (lf 120956614574106) (lf 17114833147) (lf 17114833147))) (node (node (lf 10404369013426501148690) (lf 900805696709787676) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 4228243487) (lf 864774698855563288) (lf 4228243487) (lf 4228243487)) (node (lf 52232909938719) (lf 9298276029010826690656) (lf 52232909938719) (lf 52232909938719)) (node (lf 70927023841401) (lf 130856648556636) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 124255955353763) (lf 13423370312) (lf 124255955353763) (lf 124255955353763)) (node (lf 8486466154191170060422) (lf 9298113862040845713436) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1062975421309026468) (lf 122054918258696) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3408153) (lf 140751448047696) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 548883) (lf 3195179) (lf 548883) (lf 548883)) (node (lf 1026919682362613892) (lf 954858787842981934) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 745551) (lf 109961766567966) (lf 745551) (lf 745551)) (node (lf 8255283307) (lf 9445426597056309575692) (lf 8255283307) (lf 8255283307))) (node (node (lf 110511187370119) (lf 3539287) (lf 110511187370119) (lf 110511187370119)) (node (lf 855780697969049742) (lf 1135012668542779456) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 12544308434414017740820) (lf 11677859886) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2056437) (lf 6493947549655459119124) (lf 2056437) (lf 2056437))) (node (node (lf 99516071190675) (lf 3408255) (lf 99516071190675) (lf 99516071190675)) (node (lf 1531963) (lf 1135032459752079460) (lf 1531963) (lf 1531963)) (node (lf 6107586587) (lf 1008901981559586862) (lf 6107586587) (lf 6107586587)) (node (lf 114852675792889672121417788) (lf 122056797306916) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 51131384569877) (lf 810734803673841694) (lf 51131384569877) (lf 51131384569877)) (node (lf 106115691421873) (lf 7379454319987958022172) (lf 106115691421873) (lf 106115691421873)) (node (lf 1843297) (lf 6051198663690790535176) (lf 1843297) (lf 1843297)) (node (lf 141304359002361) (lf 120958090969136) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 1597587) (lf 3408183) (lf 1597587) (lf 1597587)) (node (lf 22542605918217) (lf 963877534721294388) (lf 22542605918217) (lf 22542605918217)) (node (lf 1695823) (lf 1008893185466564638) (lf 1695823) (lf 1695823)) (node (lf 1639378441600868458) (lf 8707601870102859120652) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 1215997190170861574) (lf 3375461) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 12953460905) (lf 1144024265844047944) (lf 12953460905) (lf 12953460905)) (node (lf 9003002017000365523092) (lf 138550948364346) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7852564533) (lf 130851816718356) (lf 7852564533) (lf 7852564533))) (node (node (lf 2080579607) (lf 954870333587488792) (lf 2080579607) (lf 2080579607)) (node (lf 68723839311931) (lf 1135043454868357240) (lf 68723839311931) (lf 68723839311931)) (node (lf 68725718605909) (lf 9298167925027583557696) (lf 68725718605909) (lf 68725718605909)) (node (lf 139104664527037) (lf 122058407919676) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 990895282651873420) (lf 11275427880) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 811075) (lf 125354795368476) (lf 811075) (lf 811075)) (node (lf 17248821457) (lf 107761266884616) (lf 17248821457) (lf 17248821457)) (node (lf 3227907) (lf 8191291225207982391364) (lf 3227907) (lf 3227907)))) (node (node (node (lf 11074084997) (lf 3522881) (lf 11074084997) (lf 11074084997)) (node (lf 101716168319113) (lf 878307492936286266) (lf 101716168319113) (lf 101716168319113)) (node (lf 16040714439) (lf 7379481348182792060968) (lf 16040714439) (lf 16040714439)) (node (lf 69826438291503) (lf 8781650055176219508748) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 11879424137) (lf 3211631) (lf 11879424137) (lf 11879424137)) (node (lf 1098979476296204436) (lf 1144030862913814612) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 14430150857) (lf 123159530176596) (lf 14430150857) (lf 14430150857)) (node (lf 206716307144760) (lf 120956211920916) (lf 206716307144760) (lf 206716307144760))) (node (node (lf 10268893321) (lf 878288799225069596) (lf 10268893321) (lf 10268893321)) (node (lf 864795044787683484) (lf 109961363914776) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 139103053717661) (lf 9372062992111659581512) (lf 139103053717661) (lf 139103053717661)) (node (lf 141304358887647) (lf 1622086) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 855771350710796430) (lf 1134999474403246120) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1026937276495052932) (lf 837755300114546716) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 59930162274341) (lf 7674728314962298044424) (lf 59930162274341) (lf 59930162274341)) (node (lf 3326221) (lf 8707863110767084290118) (lf 3326221) (lf 3326221)))) (node (node (node (lf 11208302727) (lf 3342667) (lf 11208302727) (lf 11208302727)) (node (lf 26941189316623) (lf 900825487919087680) (lf 26941189316623) (lf 26941189316623)) (node (lf 6107603027) (lf 9150593959243499175976) (lf 6107603027) (lf 6107603027)) (node (lf 70926084202605) (lf 1163278) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 10403111059) (lf 3408249) (lf 10403111059) (lf 10403111059)) (node (lf 4362543129) (lf 1026943869671735392) (lf 4362543129) (lf 4362543129)) (node (lf 15101141145) (lf 136354743648356) (lf 15101141145) (lf 15101141145)) (node (lf 17114816747) (lf 8191147086930162090010) (lf 17114816747) (lf 17114816747))) (node (node (lf 120407194820755) (lf 963856091493089308) (lf 120407194820755) (lf 120407194820755)) (node (lf 12953575599) (lf 1116976278525575192) (lf 12953575599) (lf 12953575599)) (node (lf 105784551419033653416149022) (lf 1135043453861691504) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 70927023808625) (lf 130856782774366) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 10773132748219717271556) (lf 14362894422) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 40136939708425) (lf 1008892085954936860) (lf 40136939708425) (lf 40136939708425)) (node (lf 1892455) (lf 130851011411976) (lf 1892455) (lf 1892455)) (node (lf 3195163) (lf 130856648556636) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 1138821) (lf 3359023) (lf 1138821) (lf 1138821)) (node (lf 6912598055) (lf 1116988374428614702) (lf 6912598055) (lf 6912598055)) (node (lf 876635) (lf 125354929586206) (lf 876635) (lf 876635)) (node (lf 909419) (lf 107761535320076) (lf 909419) (lf 909419))) (node (node (lf 13490266249) (lf 3244381) (lf 13490266249) (lf 13490266249)) (node (lf 1071961176664227982) (lf 954873081494143048) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14295916693) (lf 105565196386356) (lf 14295916693) (lf 14295916693)) (node (lf 2056403) (lf 8707556838504631844884) (lf 2056403) (lf 2056403))) (node (node (lf 99516339658901) (lf 878287699444989976) (lf 99516339658901) (lf 99516339658901)) (node (lf 11585104751533025091610) (lf 126453166243942) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 14832853203) (lf 1135002771931398190) (lf 14832853203) (lf 14832853203)) (node (lf 141304224768221) (lf 140748495257636) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 103914386186389) (lf 954849991749959710) (lf 103914386186389) (lf 103914386186389)) (node (lf 141300197728441) (lf 756690506821730332) (lf 141300197728441) (lf 141300197728441)) (node (lf 70925010313297) (lf 8117233999950018412552) (lf 70925010313297) (lf 70925010313297)) (node (lf 141304358772929) (lf 130853695766576) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 872488965) (lf 3522871) (lf 872488965) (lf 872488965)) (node (lf 31339370061833) (lf 1026927929504596020) (lf 31339370061833) (lf 31339370061833)) (node (lf 5436465167) (lf 95668786282536) (lf 5436465167) (lf 5436465167)) (node (lf 138554371817700) (lf 8781496932788888633356) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 9961593105864873598982) (lf 3359079) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 11363716799950966136868) (lf 1008922874092453972) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 1540278906820018198) (lf 12885819456) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 16712114389) (lf 90169885884436) (lf 16712114389) (lf 16712114389))) (node (node (lf 10671562903) (lf 1026904287253135384) (lf 10671562903) (lf 10671562903)) (node (lf 35738221977629) (lf 1144052853146370172) (lf 35738221977629) (lf 35738221977629)) (node (lf 53332555767837) (lf 1144019866925006912) (lf 53332555767837) (lf 53332555767837)) (node (lf 9445872513900345131196) (lf 140750105870396) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 17044242358287) (lf 837761898996252712) (lf 17044242358287) (lf 17044242358287)) (node (lf 1859779) (lf 138548935098396) (lf 1859779) (lf 1859779)) (node (lf 7181492323) (lf 122054918258696) (lf 7181492323) (lf 7181492323)) (node (lf 3514795) (lf 9445723865418042146884) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221601413) (lf 3227973) (lf 13221601413) (lf 13221601413)) (node (lf 792726454291169416) (lf 963872584167505978) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 16040714383) (lf 7379562412976084877352) (lf 16040714383) (lf 16040714383)) (node (lf 110621361578709332299202606) (lf 140746884644876) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 96766553849992) (lf 3375473) (lf 96766553849992) (lf 96766553849992)) (node (lf 1515687) (lf 1026938372113596502) (lf 1515687) (lf 1515687)) (node (lf 16711950551) (lf 138552693194836) (lf 16711950551) (lf 16711950551)) (node (lf 17249018041) (lf 129752305074196) (lf 17249018041) (lf 17249018041))) (node (node (lf 828746454143238280) (lf 13087506460) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1135012671898681500) (lf 10201464856) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 1135028616763703452) (lf 1135023662652325972) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 140204578824383) (lf 120960238452816) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 999903581552427150) (lf 11678081070) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 98531217785703672605851654) (lf 864776897878818844) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 130307497681061) (lf 108860778528776) (lf 130307497681061) (lf 130307497681061)) (node (lf 3260687) (lf 8781713137456840015942) (lf 3260687) (lf 3260687)))) (node (node (node (lf 13355835527) (lf 3260753) (lf 13355835527) (lf 13355835527)) (node (lf 4228243471) (lf 963875882702389312) (lf 4228243471) (lf 4228243471)) (node (lf 14698586323) (lf 1116985074618597416) (lf 14698586323) (lf 14698586323)) (node (lf 70926084202545) (lf 6936714440123032567822) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 1220629) (lf 3506553) (lf 1220629) (lf 1220629)) (node (lf 8120639513) (lf 123154631360608) (lf 8120639513) (lf 8120639513)) (node (lf 1008923978503880856) (lf 138553901154406) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 16846119099) (lf 8191237158922709663770) (lf 16846119099) (lf 16846119099))) (node (node (lf 8043618172539944263818) (lf 1035913685531148316) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12819325087) (lf 86871887822876) (lf 12819325087) (lf 12819325087)) (node (lf 140202833862871) (lf 5460866824533992112136) (lf 140202833862871) (lf 140202833862871)) (node (lf 70927023743041) (lf 2097280) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 10773348927599102173188) (lf 15302418532) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 114912455614661) (lf 9150611967044938924060) (lf 114912455614661) (lf 114912455614661)) (node (lf 1612349146650951718) (lf 8117206980551277395980) (lf 1612349146650951718) (lf 1612349146650951718)) (node (lf 3490077) (lf 140752387571806) (lf 3490077) (lf 3490077)))))) (node (node (node (node (node (lf 155653) (lf 3326245) (lf 155653) (lf 155653)) (node (lf 125905424130181) (lf 16644595832) (lf 125905424130181) (lf 125905424130181)) (node (lf 13490512009) (lf 9372062967922403770396) (lf 13490512009) (lf 13490512009)) (node (lf 130857387704486) (lf 8117234002149041668108) (lf 130857387704486) (lf 130857387704486))) (node (node (lf 9740061028098481635332) (lf 3424597) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 97318524477583) (lf 1026927930309902400) (lf 97318524477583) (lf 97318524477583)) (node (lf 8043744303020015894674) (lf 9372080988917983051816) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 70926083956785) (lf 114358739402766) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 46732801155093) (lf 3391869) (lf 46732801155093) (lf 46732801155093)) (node (lf 12953526441) (lf 1135030264486920288) (lf 12953526441) (lf 12953526441)) (node (lf 1794139) (lf 139654620758136) (lf 1794139) (lf 1794139)) (node (lf 70926889492573) (lf 122056126218266) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 33537051025429) (lf 1134992877333479452) (lf 33537051025429) (lf 33537051025429)) (node (lf 1581121) (lf 8264852999531353325596) (lf 1581121) (lf 1581121)) (node (lf 140202699579551) (lf 5460875831733246869512) (lf 140202699579551) (lf 140202699579551)) (node (lf 70926889525345) (lf 8117450188125295378468) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 1204359) (lf 3309873) (lf 1204359) (lf 1204359)) (node (lf 11745419427) (lf 878304193998700596) (lf 11745419427) (lf 11745419427)) (node (lf 1695883) (lf 139648580960286) (lf 1695883) (lf 1695883)) (node (lf 16846282987) (lf 1146892) (lf 16846282987) (lf 16846282987))) (node (node (lf 1155085) (lf 3211615) (lf 1155085) (lf 1155085)) (node (lf 62126769446953) (lf 1035937874786959432) (lf 62126769446953) (lf 62126769446953)) (node (lf 14832803989) (lf 139650057355316) (lf 14832803989) (lf 14832803989)) (node (lf 8121131109) (lf 107762072190996) (lf 8121131109) (lf 8121131109))) (node (node (lf 6641530511650192507012) (lf 810731505138958360) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 137451705696443) (lf 1144040762276560998) (lf 137451705696443) (lf 137451705696443)) (node (lf 14967070875) (lf 9298113878533520130106) (lf 14967070875) (lf 14967070875)) (node (lf 141304224719085) (lf 122057602613296) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 103914386137229) (lf 1035914785042776094) (lf 103914386137229) (lf 103914386137229)) (node (lf 1153027620231151800) (lf 98966515908636) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 141302345490653) (lf 7231817306008113594376) (lf 141302345490653) (lf 141302345490653)) (node (lf 1157564759124410592) (lf 114361826410556) (lf 1157564759124410592) (lf 1157564759124410592)))) (node (node (node (lf 2483134469) (lf 3522875) (lf 2483134469) (lf 2483134469)) (node (lf 10920724719606218145800) (lf 1116991672963498036) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 6375989263) (lf 116559507521576) (lf 6375989263) (lf 6375989263)) (node (lf 1957999) (lf 108861046964236) (lf 1957999) (lf 1957999))) (node (node (lf 7600842271574514024582) (lf 3178861) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 103915996881045) (lf 1035944475614822484) (lf 103915996881045) (lf 103915996881045)) (node (lf 14967038103) (lf 123158724870216) (lf 14967038103) (lf 14967038103)) (node (lf 16443547861) (lf 7674728321559367811092) (lf 16443547861) (lf 16443547861))) (node (node (lf 14429708439) (lf 1116976279800709144) (lf 14429708439) (lf 14429708439)) (node (lf 106115557187765) (lf 8264898033328603856920) (lf 106115557187765) (lf 106115557187765)) (node (lf 12839492374438441861148) (lf 9150593976835685220424) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2089087) (lf 1605700) (lf 2089087) (lf 2089087))) (node (node (lf 10551960982613777399830) (lf 954870334661230632) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 11953940559313576148996) (lf 8264925057125391384604) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15504007331) (lf 7231862342004387381256) (lf 15504007331) (lf 15504007331)) (node (lf 3227913) (lf 140750642741316) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1006706695) (lf 3211591) (lf 1006706695) (lf 1006706695)) (node (lf 163834346455074) (lf 102263910432826) (lf 163834346455074) (lf 163834346455074)) (node (lf 1513271052884099144) (lf 9298023796645367906344) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 140203773255855) (lf 96766553096206) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 114361021595784) (lf 3391859) (lf 114361021595784) (lf 114361021595784)) (node (lf 104465954029718) (lf 117660831318102) (lf 104465954029718) (lf 104465954029718)) (node (lf 15101239497) (lf 138552827412566) (lf 15101239497) (lf 15101239497)) (node (lf 8389615675) (lf 107762474844186) (lf 8389615675) (lf 8389615675))) (node (node (lf 10404368998033204142098) (lf 878304192388087836) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 4228341807) (lf 9297942723055982067736) (lf 4228341807) (lf 4228341807)) (node (lf 69825498701911) (lf 1117015860944175200) (lf 69825498701911) (lf 69825498701911)) (node (lf 1153061708313116862) (lf 122060555403356) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 11208532131) (lf 12886040640) (lf 11208532131) (lf 11208532131)) (node (lf 8486466157489772093634) (lf 8265096193911231774748) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 134705543946405) (lf 8191345235418162102280) (lf 134705543946405) (lf 134705543946405)) (node (lf 3277077) (lf 122059750096976) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 286727) (lf 3457321) (lf 286727) (lf 286727)) (node (lf 1026913085091496068) (lf 17047249022) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 14027399305) (lf 7084306415907579953182) (lf 14027399305) (lf 14027399305)) (node (lf 1925227) (lf 84671790792716) (lf 1925227) (lf 1925227))) (node (node (lf 9740205152083657170948) (lf 3424599) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 131403519221903) (lf 107215269527616) (lf 131403519221903) (lf 131403519221903)) (node (lf 51132995510293) (lf 116559910174766) (lf 51132995510293) (lf 51132995510293)) (node (lf 958547) (lf 130851414065166) (lf 958547) (lf 958547))) (node (node (lf 83418980840616371454885892) (lf 3539325) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 16711622825) (lf 125353654616164) (lf 16711622825) (lf 16711622825)) (node (lf 6241869851) (lf 9371846805035894243374) (lf 6241869851) (lf 6241869851)) (node (lf 68726792364093) (lf 107763145932836) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 51131384569883) (lf 756691608145297438) (lf 51131384569883) (lf 51131384569883)) (node (lf 11806492703664705601592) (lf 6420223628153316507676) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 9371954918371161129118) (lf 9445372551661757775880) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 70926621089857) (lf 107763951239216) (lf 70926621089857) (lf 70926621089857)))) (node (node (node (lf 1335435) (lf 3424565) (lf 1335435) (lf 1335435)) (node (lf 15503515783) (lf 954862086377865268) (lf 15503515783) (lf 15503515783)) (node (lf 1794187) (lf 864777997390446622) (lf 1794187) (lf 1794187)) (node (lf 68727060930661) (lf 6936714439023520940044) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 147336437276676) (lf 3375457) (lf 147336437276676) (lf 147336437276676)) (node (lf 106114751783081) (lf 1117002671837872200) (lf 106114751783081) (lf 106114751783081)) (node (lf 134705007206597) (lf 125356808634426) (lf 134705007206597) (lf 134705007206597)) (node (lf 8389566549) (lf 122055723565076) (lf 8389566549) (lf 8389566549))) (node (node (lf 7822230220957683957892) (lf 878307490654584856) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1548349) (lf 138551552344176) (lf 1548349) (lf 1548349)) (node (lf 1810525) (lf 9371846814931498893376) (lf 1810525) (lf 1810525)) (node (lf 141304224653501) (lf 107764756545596) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 846763051944411276) (lf 1135014319085289502) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 565315) (lf 116558702215196) (lf 565315) (lf 565315)) (node (lf 15101305041) (lf 90169080578056) (lf 15101305041) (lf 15101305041)) (node (lf 1157563659344150720) (lf 140750105870396) (lf 1157563659344150720) (lf 1157563659344150720)))) (node (node (node (lf 4630814725) (lf 3350935) (lf 4630814725) (lf 4630814725)) (node (lf 97318121824393) (lf 1144013270727770164) (lf 97318121824393) (lf 97318121824393)) (node (lf 16040730831) (lf 136350717116456) (lf 16040730831) (lf 16040730831)) (node (lf 62129856897071) (lf 8781641047976964751372) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 11879440521) (lf 3309933) (lf 11879440521) (lf 11879440521)) (node (lf 846777897163456660) (lf 1117009268907638868) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 122609976533143) (lf 138551887888456) (lf 122609976533143) (lf 122609976533143)) (node (lf 2039929) (lf 8191291198819703324692) (lf 2039929) (lf 2039929))) (node (node (lf 10330428896601853558792) (lf 1143997877564981272) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 139101174472885) (lf 98966247473176) (lf 139101174472885) (lf 139101174472885)) (node (lf 139103053766813) (lf 1135017065582559304) (lf 139103053766813) (lf 139103053766813)) (node (lf 14093889002892771967038) (lf 114362497499206) (lf 14093889002892771967038) (lf 14093889002892771967038))) (node (node (lf 122606218076303) (lf 92368305782824) (lf 122606218076303) (lf 122606218076303)) (node (lf 954873085387358340) (lf 7379508363183486566428) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 59930162520133) (lf 7231970428395444469768) (lf 59930162520133) (lf 59930162520133)) (node (lf 3244301) (lf 9445669823322025230406) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4764852231) (lf 3195211) (lf 4764852231) (lf 4764852231)) (node (lf 4228259887) (lf 1135014320964337722) (lf 4228259887) (lf 4228259887)) (node (lf 15101206729) (lf 9150485872852442087464) (lf 15101206729) (lf 15101206729)) (node (lf 1144045712696787118) (lf 114358739402766) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 10134659219) (lf 3539315) (lf 10134659219) (lf 10134659219)) (node (lf 3825639449) (lf 1135024766928781398) (lf 3825639449) (lf 3825639449)) (node (lf 14295834777) (lf 136354475212896) (lf 14295834777) (lf 14295834777)) (node (lf 16980599019) (lf 1261594) (lf 16980599019) (lf 16980599019))) (node (node (lf 102815008792731) (lf 900827138327379996) (lf 102815008792731) (lf 102815008792731)) (node (lf 8523341871) (lf 9298023787849274884120) (lf 8523341871) (lf 8523341871)) (node (lf 69825364451359) (lf 9372063005305799114848) (lf 69825364451359) (lf 69825364451359)) (node (lf 70927023841393) (lf 140752253354076) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 1351717) (lf 14228217940) (lf 1351717) (lf 1351717)) (node (lf 8486466157489704943750) (lf 9371900838335818137628) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1099004218327990436) (lf 8781650052977196253192) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3490073) (lf 8781650099156684619868) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 548899) (lf 3244331) (lf 548899) (lf 548899)) (node (lf 1368103) (lf 963865987097739310) (lf 1368103) (lf 1368103)) (node (lf 876623) (lf 116558836432926) (lf 876623) (lf 876623)) (node (lf 893035) (lf 90169349013516) (lf 893035) (lf 893035))) (node (node (lf 10268778629) (lf 3490139) (lf 10268778629) (lf 10268778629)) (node (lf 1071961176731410598) (lf 1135014321366990912) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 102762974726246480931749908) (lf 136351119769646) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2007267) (lf 6936669407425293664276) (lf 2007267) (lf 2007267))) (node (node (lf 99516339626131) (lf 3441023) (lf 99516339626131) (lf 99516339626131)) (node (lf 4094124059) (lf 1135032463510175844) (lf 4094124059) (lf 4094124059)) (node (lf 8255135771) (lf 9150593962542034059310) (lf 8255135771) (lf 8255135771)) (node (lf 114852565098911132447113276) (lf 1343524) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 51131384569869) (lf 878300893987373086) (lf 51131384569869) (lf 51131384569869)) (node (lf 141300197744829) (lf 7822176177757792567324) (lf 141300197744829) (lf 141300197744829)) (node (lf 53332690051153) (lf 6936642379230459625480) (lf 53332690051153) (lf 53332690051153)) (node (lf 141304359002337) (lf 122057602613296) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 1597603) (lf 3424567) (lf 1597603) (lf 1597603)) (node (lf 26940786663433) (lf 1008905281906409524) (lf 26940786663433) (lf 26940786663433)) (node (lf 5436465223) (lf 9298194927933650157598) (lf 5436465223) (lf 5436465223)) (node (lf 1639378441399517284) (lf 8117360102938608271372) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 1216014782356905990) (lf 3391845) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 105564995961000) (lf 1144024269602144328) (lf 105564995961000) (lf 105564995961000)) (node (lf 1761367) (lf 139650460008506) (lf 1761367) (lf 1761367)) (node (lf 7852433461) (lf 140747421515796) (lf 7852433461) (lf 7852433461))) (node (node (lf 5838675991) (lf 963853892469833752) (lf 5838675991) (lf 5838675991)) (node (lf 33539064504349) (lf 1135043458626453624) (lf 33539064504349) (lf 33539064504349)) (node (lf 51133398294557) (lf 9371954901322555981888) (lf 51133398294557) (lf 51133398294557)) (node (lf 139104664395965) (lf 1540156) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 8117414155484147122316) (lf 13087604776) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1614019) (lf 126454307012636) (lf 1614019) (lf 1614019)) (node (lf 1153045214564942032) (lf 108860778528776) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3252619) (lf 114362363281476) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13221568645) (lf 3547567) (lf 13221568645) (lf 13221568645)) (node (lf 101716705222793) (lf 900822189384204346) (lf 101716705222793) (lf 101716705222793)) (node (lf 13893165199) (lf 9297942731852075089960) (lf 13893165199) (lf 13893165199)) (node (lf 110621361578709332567834702) (lf 9445732841830971326476) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 14026907785) (lf 3285391) (lf 14026907785) (lf 14026907785)) (node (lf 1098981675319459988) (lf 1144030866671910996) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 16711868629) (lf 125358553464916) (lf 16711868629) (lf 16711868629)) (node (lf 206716776947768) (lf 8707854076080038838292) (lf 206716776947768) (lf 206716776947768))) (node (node (lf 10268876937) (lf 756690508633669660) (lf 10268876937) (lf 10268876937)) (node (lf 1135012671898730676) (lf 116558433779736) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 1135030266232520916) (lf 9372081006510169096264) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 141304358887615) (lf 129755660517446) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 999886538786652302) (lf 1135014319756378152) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1630279) (lf 9150422815860589019164) (lf 1630279) (lf 1630279)) (node (lf 64328208785445) (lf 8117450172732132589576) (lf 64328208785445) (lf 64328208785445)) (node (lf 3162383) (lf 129755660517446) (lf 3162383) (lf 3162383)))) (node (node (node (lf 13355786375) (lf 3178833) (lf 13355786375) (lf 13355786375)) (node (lf 61026184060943) (lf 900827140743299136) (lf 61026184060943) (lf 61026184060943)) (node (lf 6107619411) (lf 9298167911833444024360) (lf 6107619411) (lf 6107619411)) (node (lf 62129856946257) (lf 129751902421006) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 14161207443) (lf 3424633) (lf 14161207443) (lf 14161207443)) (node (lf 8120705081) (lf 1026943873429831776) (lf 8120705081) (lf 8120705081)) (node (lf 16711950489) (lf 138553766936676) (lf 16711950489) (lf 16711950489)) (node (lf 17114816731) (lf 96767358402586) (lf 17114816731) (lf 17114816731))) (node (node (lf 120409073901723) (lf 1008892087766876188) (lf 120409073901723) (lf 120409073901723)) (node (lf 12953575583) (lf 1134990677303492632) (lf 12953575583) (lf 12953575583)) (node (lf 105785658228184424664121374) (lf 1144050653250650224) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 70927023808609) (lf 140752387571806) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 10773348927599102173218) (lf 15033524320) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 44535120453641) (lf 9150593952646429409308) (lf 44535120453641) (lf 44535120453641)) (node (lf 61029808365639) (lf 140746616209416) (lf 61029808365639) (lf 61029808365639)) (node (lf 3277083) (lf 140752253354076) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 1204357) (lf 3440943) (lf 1204357) (lf 1204357)) (node (lf 11342766243) (lf 1116999921649516590) (lf 11342766243) (lf 11342766243)) (node (lf 1486246157188972610) (lf 126454441230366) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 16040960235) (lf 108861046964236) (lf 16040960235) (lf 16040960235))) (node (node (lf 7379454317793297612932) (lf 3277149) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1450033) (lf 963880280748900424) (lf 1450033) (lf 1450033)) (node (lf 121510330785989) (lf 109963242962996) (lf 121510330785989) (lf 121510330785989)) (node (lf 1859795) (lf 9445426601454356086804) (lf 1859795) (lf 1859795))) (node (node (lf 99516071190661) (lf 756688309610414104) (lf 99516071190661) (lf 99516071190661)) (node (lf 105016045559963) (lf 126456924340326) (lf 105016045559963) (lf 105016045559963)) (node (lf 16846135515) (lf 9298276001523035996206) (lf 16846135515) (lf 16846135515)) (node (lf 141304224768189) (lf 107763951239216) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 121506572230805) (lf 963857191004717086) (lf 121506572230805) (lf 121506572230805)) (node (lf 141300197728433) (lf 9150341751067296202780) (lf 141300197728433) (lf 141300197728433)) (node (lf 1585337444088922204) (lf 8191020976244990836744) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 141304224751841) (lf 140749300564016) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 1409359877) (lf 3359035) (lf 1409359877) (lf 1409359877)) (node (lf 89462576903014139050622984) (lf 1035926879670681652) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 6375989319) (lf 98967321215016) (lf 6375989319) (lf 6375989319)) (node (lf 15906717924) (lf 107761535320076) (lf 15906717924) (lf 15906717924))) (node (node (lf 10671480967) (lf 3408231) (lf 10671480967) (lf 10671480967)) (node (lf 11363716799950966136852) (lf 1008922877850550356) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 14967038163) (lf 136352327729216) (lf 14967038163) (lf 14967038163)) (node (lf 16712114357) (lf 8117360107336654782484) (lf 16712114357) (lf 16712114357))) (node (node (lf 14429659287) (lf 1026927927625547800) (lf 14429659287) (lf 14429659287)) (node (lf 68723839311925) (lf 1144052856904466556) (lf 68723839311925) (lf 68723839311925)) (node (lf 68725987057693) (lf 9298276011418640646208) (lf 68725987057693) (lf 68725987057693)) (node (lf 9445872513900345000124) (lf 108864805060676) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 34636696870927) (lf 864783496760524840) (lf 34636696870927) (lf 34636696870927)) (node (lf 1613893) (lf 139648446742556) (lf 1613893) (lf 1613893)) (node (lf 15504023779) (lf 1114120) (lf 15504023779) (lf 15504023779)) (node (lf 3547567) (lf 122058944790596) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074183301) (lf 3260741) (lf 11074183301) (lf 11074183301)) (node (lf 828755251310133384) (lf 1008908580441292858) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1712209) (lf 7896071247040891846696) (lf 1712209) (lf 1712209)) (node (lf 140203773485287) (lf 81373390077966) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 114358739894408) (lf 3441009) (lf 114358739894408) (lf 114358739894408)) (node (lf 1515671) (lf 1026938375871692886) (lf 1515671) (lf 1515671)) (node (lf 15101255833) (lf 139652204838996) (lf 15101255833) (lf 15101255833)) (node (lf 140754200461496) (lf 130851816718356) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 1269787) (lf 783712106397941788) (lf 1269787) (lf 1269787)) (node (lf 1564735) (lf 136349643374616) (lf 1564735) (lf 1564735)) (node (lf 1135030266232471708) (lf 1144030862041284692) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 140203773386943) (lf 1704016) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 8191210140077751713934) (lf 13087653934) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 98531217821732469624815622) (lf 9150449837458353291292) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 125909316706469) (lf 8781541966586139164680) (lf 125909316706469) (lf 125909316706469)) (node (lf 3293455) (lf 9445795924111591833670) (lf 3293455) (lf 3293455)))) (node (node (node (lf 13355901063) (lf 3293521) (lf 13355901063) (lf 13355901063)) (node (lf 7449468943) (lf 963877535526600768) (lf 7449468943) (lf 7449468943)) (node (lf 14295916691) (lf 1134999473396514856) (lf 14295916691) (lf 14295916691)) (node (lf 62129856716849) (lf 96766553096206) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 29138736029715) (lf 3539321) (lf 29138736029715) (lf 29138736029715)) (node (lf 12953526453) (lf 123158389456992) (lf 12953526453) (lf 12953526453)) (node (lf 1117015867253227672) (lf 16643981424) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 9372081034554964132026) (lf 107762474844186) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 8043618171440365453450) (lf 85771236016156) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 17114325179) (lf 6862900449926877265948) (lf 17114325179) (lf 17114325179)) (node (lf 140202833862863) (lf 76974940848136) (lf 140202833862863) (lf 140202833862863)) (node (lf 70927023611969) (lf 130857722298476) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 99517145063587) (lf 1138800) (lf 99517145063587) (lf 99517145063587)) (node (lf 13490512069) (lf 1116978477548830748) (lf 13490512069) (lf 13490512069)) (node (lf 131407143526599) (lf 5682263784414951669772) (lf 131407143526599) (lf 131407143526599)) (node (lf 3440927) (lf 8781713150650979549278) (lf 3440927) (lf 3440927)))))) (node (node (node (node (node (lf 286725) (lf 3375401) (lf 286725) (lf 286725)) (node (lf 125906229436549) (lf 16912572540) (lf 125906229436549) (lf 125906229436549)) (node (lf 14027399365) (lf 9372080982320913285148) (lf 14027399365) (lf 14027399365)) (node (lf 127008761233574) (lf 8191020978444014092300) (lf 127008761233574) (lf 127008761233574))) (node (node (lf 9740205143286557491204) (lf 3490133) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 131403519221927) (lf 1035933476740448320) (lf 131403519221927) (lf 131403519221927)) (node (lf 1744981) (lf 102266258800686) (lf 1744981) (lf 1744981)) (node (lf 13577380161132323242032) (lf 120955809267726) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 46732801187861) (lf 3416479) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953526425) (lf 1144037459983581280) (lf 12953526425) (lf 12953526425)) (node (lf 6376104027) (lf 139654889193596) (lf 6376104027) (lf 6376104027)) (node (lf 70926889492541) (lf 129752707727386) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 51129237069845) (lf 1135014318951071772) (lf 51129237069845) (lf 51129237069845)) (node (lf 70922862567473) (lf 9150296715071022415900) (lf 70922862567473) (lf 70922862567473)) (node (lf 9371954918371161194702) (lf 78074452492296) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 70926889525313) (lf 107763145932836) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 1335431) (lf 3326257) (lf 1335431) (lf 1335431)) (node (lf 15503515811) (lf 864790093830291508) (lf 15503515811) (lf 15503515811)) (node (lf 1794243) (lf 7084333437505344225310) (lf 1794243) (lf 1794243)) (node (lf 1126030764565946594) (lf 129751768203276) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 147336437276676) (lf 3277151) (lf 147336437276676) (lf 147336437276676)) (node (lf 1369155862660497448) (lf 109960491827272) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 16443416773) (lf 105565599039546) (lf 16443416773) (lf 16443416773)) (node (lf 8121131093) (lf 108861583835156) (lf 8121131093) (lf 8121131093))) (node (node (lf 7822122132367603810436) (lf 878300893584719896) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1126004373065261210) (lf 136348770959472) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14698569883) (lf 1135009369001164858) (lf 14698569883) (lf 14698569883)) (node (lf 141304224719069) (lf 1441840) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 121506572181645) (lf 86870747643934) (lf 121506572181645) (lf 121506572181645)) (node (lf 1153027620231151792) (lf 102265050841116) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 15101321425) (lf 8191047997842755108872) (lf 15101321425) (lf 15101321425)) (node (lf 1157564759124410560) (lf 120958896275516) (lf 1157564759124410560) (lf 1157564759124410560)))) (node (node (node (lf 4630618117) (lf 3178813) (lf 4630618117) (lf 4630618117)) (node (lf 10920724719606218129416) (lf 1116999922052169780) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 7449731087) (lf 123156577386536) (lf 7449731087) (lf 7449731087)) (node (lf 62129856929895) (lf 114358605185036) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 9597722761) (lf 3195245) (lf 9597722761) (lf 9597722761)) (node (lf 134702859460773) (lf 116557561593940) (lf 134702859460773) (lf 134702859460773)) (node (lf 14430036119) (lf 125357748158536) (lf 14430036119) (lf 14430036119)) (node (lf 16443547829) (lf 107762072190996) (lf 16443547829) (lf 16443547829))) (node (node (lf 7895918115861830975622) (lf 1116999920173121560) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 106115557187741) (lf 756688307798474776) (lf 106115557187741) (lf 106115557187741)) (node (lf 12839492372788973043740) (lf 9298167929425630068808) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 70927023726687) (lf 129755526299716) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 87421577519247) (lf 963862688562855976) (lf 87421577519247) (lf 87421577519247)) (node (lf 97926681115941660810297348) (lf 783712104586002460) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15772442787) (lf 90169080578056) (lf 15772442787) (lf 15772442787)) (node (lf 3326217) (lf 114362497499206) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4764803079) (lf 3227975) (lf 4764803079) (lf 4764803079)) (node (lf 163834346553390) (lf 107214866874426) (lf 163834346553390) (lf 163834346553390)) (node (lf 1513271053890756686) (lf 9371810772940340330536) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 1144045712696983758) (lf 103363622961166) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 1204243) (lf 3424627) (lf 1204243) (lf 1204243)) (node (lf 1515577) (lf 1117010364661170262) (lf 1515577) (lf 1515577)) (node (lf 16711950549) (lf 139652339056726) (lf 16711950549) (lf 16711950549)) (node (lf 8523833435) (lf 108861986488346) (lf 8523833435) (lf 8523833435))) (node (node (lf 10404369013426501156891) (lf 864776899690758172) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 4228341791) (lf 9371729699350954491928) (lf 4228341791) (lf 4228341791)) (node (lf 53332690001951) (lf 1135030259722092640) (lf 53332690001951) (lf 53332690001951)) (node (lf 1148555359906676926) (lf 1802332) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 15235063971) (lf 13087801408) (lf 15235063971) (lf 15235063971)) (node (lf 7896134315035445444742) (lf 8412670146501176623132) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1099008066820260036) (lf 120955406614536) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3293461) (lf 129756331606096) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 548871) (lf 3506473) (lf 548871) (lf 548871)) (node (lf 8412526037914533249156) (lf 810743599766863918) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 936859236700815496) (lf 756691606333358110) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7449976939) (lf 6936669403027247153164) (lf 7449976939) (lf 7449976939))) (node (node (lf 10268778631) (lf 3473751) (lf 10268778631) (lf 10268778631)) (node (lf 131403384938639) (lf 1116998270033264704) (lf 131403384938639) (lf 131403384938639)) (node (lf 64327135043605) (lf 123156980039726) (lf 64327135043605) (lf 64327135043605)) (node (lf 811091) (lf 140747018862606) (lf 811091) (lf 811091))) (node (node (lf 83418980840616371656237060) (lf 3359103) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 16711622809) (lf 125357412712548) (lf 16711622809) (lf 16711622809)) (node (lf 8255168603) (lf 9298113871936450363438) (lf 8255168603) (lf 8255168603)) (node (lf 114852675792889672658419772) (lf 114360215797796) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 33537050976269) (lf 10604339230) (lf 33537050976269) (lf 33537050976269)) (node (lf 11806492703664705568816) (lf 6862945485923151052828) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 9371954918370892693662) (lf 5682263782215928414216) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 70926620958785) (lf 108863462883376) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 1597579) (lf 3506485) (lf 1597579) (lf 1597579)) (node (lf 8486285992611741450374) (lf 954870335466537012) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1925259) (lf 954849989938020382) (lf 1925259) (lf 1925259)) (node (lf 13429788193594314408036) (lf 7231862344203410636812) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 85771370446980) (lf 3473761) (lf 85771370446980) (lf 85771370446980)) (node (lf 11879702697) (lf 1135017066589290568) (lf 11879702697) (lf 11879702697)) (node (lf 121510330671253) (lf 12483166266) (lf 121510330671253) (lf 121510330671253)) (node (lf 8389566517) (lf 1212436) (lf 8389566517) (lf 8389566517))) (node (node (lf 7822230220957885309060) (lf 900803497686532120) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 35738222026805) (lf 139647305891952) (lf 35738222026805) (lf 35738222026805)) (node (lf 53332555817045) (lf 1008911877164236864) (lf 53332555817045) (lf 53332555817045)) (node (lf 141304224522429) (lf 108864268189756) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 990878240020267148) (lf 1144001176099864606) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 581699) (lf 117658213859356) (lf 581699) (lf 581699)) (node (lf 17248821469) (lf 96766150443016) (lf 17248821469) (lf 17248821469)) (node (lf 3162371) (lf 8781713131959281877052) (lf 3162371) (lf 3162371)))) (node (node (node (lf 9463472261) (lf 3408193) (lf 9463472261) (lf 9463472261)) (node (lf 101716705222821) (lf 1144021519816441908) (lf 101716705222821) (lf 101716705222821)) (node (lf 14027448463) (lf 138549740404776) (lf 14027448463) (lf 14027448463)) (node (lf 69826572574767) (lf 9445723834631716569100) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 14026924169) (lf 3342701) (lf 14026924169) (lf 14026924169)) (node (lf 1098981675520925860) (lf 1135023663659057236) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 999917328870719638) (lf 139651399532616) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 206716776947828) (lf 114359142055956) (lf 206716776947828) (lf 206716776947828))) (node (node (lf 1261038683667218440) (lf 1144021517937393688) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 139101174472861) (lf 102264782405656) (lf 139101174472861) (lf 139101174472861)) (node (lf 139103322218709) (lf 1144024264971518024) (lf 139103322218709) (lf 139103322218709)) (node (lf 141304358985967) (lf 120959567364166) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 122606218043535) (lf 107213658914856) (lf 122606218043535) (lf 122606218043535)) (node (lf 1026930679425286276) (lf 7822230220953321111580) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 59930162520101) (lf 103363220307976) (lf 59930162520101) (lf 59930162520101)) (node (lf 3260685) (lf 120959567364166) (lf 3260685) (lf 3260685)))) (node (node (node (lf 9597689991) (lf 3260747) (lf 9597689991) (lf 9597689991)) (node (lf 3288719375) (lf 1144016569262653498) (lf 3288719375) (lf 3288719375)) (node (lf 123159329751240) (lf 9298113868637915480104) (lf 123159329751240) (lf 123159329751240)) (node (lf 1144045712428351662) (lf 120955809267726) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 10403094675) (lf 3252619) (lf 10403094675) (lf 10403094675)) (node (lf 8120639541) (lf 1144031962425442390) (lf 8120639541) (lf 8120639541)) (node (lf 16711852185) (lf 138553498501216) (lf 16711852185) (lf 16711852185)) (node (lf 16980599003) (lf 129752707727386) (lf 16980599003) (lf 16980599003))) (node (node (lf 120407060603027) (lf 954848892238331932) (lf 120407060603027) (lf 120407060603027)) (node (lf 8523341855) (lf 9371810764144247308312) (lf 8523341855) (lf 8523341855)) (node (lf 69825364418591) (lf 9372081019704308629600) (lf 69825364418591) (lf 69825364418591)) (node (lf 70927023841377) (lf 1818718) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 55528088969251) (lf 14228676692) (lf 55528088969251) (lf 55528088969251)) (node (lf 1646665) (lf 8265105201110486532124) (lf 1646665) (lf 1646665)) (node (lf 9003074083391570215076) (lf 9445732839631948070920) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3522841) (lf 9445732885811436437596) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 9518817198302440767492) (lf 3309867) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 3154452519) (lf 95666840666158) (lf 3154452519) (lf 3154452519)) (node (lf 745539) (lf 117658348077086) (lf 745539) (lf 745539)) (node (lf 7449960547) (lf 96766418878476) (lf 7449960547) (lf 7449960547))) (node (node (lf 11342651529) (lf 3178845) (lf 11342651529) (lf 11342651529)) (node (lf 1071953480082833550) (lf 1144019867797536832) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14832804051) (lf 138550143057966) (lf 14832804051) (lf 14832804051)) (node (lf 2007251) (lf 8117261028144852451348) (lf 2007251) (lf 2007251))) (node (node (lf 117108525670547) (lf 3473791) (lf 117108525670547) (lf 117108525670547)) (node (lf 8254890043) (lf 1144039659006836836) (lf 8254890043) (lf 8254890043)) (node (lf 104576584825608357357961242) (lf 9298167915131978907694) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 114852675792886373586534460) (lf 129753378816036) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 10478164998020038606868) (lf 864777999202385950) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 141300197744817) (lf 8264898035527627112476) (lf 141300197744817) (lf 141300197744817)) (node (lf 70925010329693) (lf 7231790284410349322248) (lf 70925010329693) (lf 70925010329693)) (node (lf 141304359002305) (lf 8781650074967428808752) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 7158066364012550996100) (lf 3473719) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26940786647049) (lf 1008913530995081268) (lf 26940786647049) (lf 26940786647049)) (node (lf 6376005711) (lf 1134993975838375966) (lf 6376005711) (lf 6376005711)) (node (lf 1639378441600868452) (lf 8117414146134136815628) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 1216014783430647814) (lf 3457381) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 1482805) (lf 963886877818667092) (lf 1482805) (lf 1482805)) (node (lf 52232641470535) (lf 109964048269376) (lf 52232641470535) (lf 52232641470535)) (node (lf 16980582645) (lf 7231862348601457147924) (lf 16980582645) (lf 16980582645))) (node (node (lf 5838725143) (lf 1008889888743620632) (lf 5838725143) (lf 5838725143)) (node (lf 68723570860085) (lf 1144050654123114616) (lf 68723570860085) (lf 68723570860085)) (node (lf 68725718605853) (lf 1116998268758130752) (lf 68725718605853) (lf 68725718605853)) (node (lf 139104127525053) (lf 129754989428796) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 990895282651824268) (lf 810740301231980584) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 1630403) (lf 10469900316) (lf 1630403) (lf 1630403)) (node (lf 1859683) (lf 114358336749576) (lf 1859683) (lf 1859683)) (node (lf 3318163) (lf 9445669822222513602628) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10000375941) (lf 3178821) (lf 10000375941) (lf 10000375941)) (node (lf 6789194545579406164104) (lf 954865384912748602) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 16040845519) (lf 7084360464600666636328) (lf 16040845519) (lf 16040845519)) (node (lf 110620845065368920025317422) (lf 129751768203276) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 14027202701) (lf 3309935) (lf 14027202701) (lf 14027202701)) (node (lf 1396149973103722518) (lf 1008923973604081750) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 14430150809) (lf 14227996756) (lf 14430150809) (lf 14430150809)) (node (lf 17249018101) (lf 9445723839029763080212) (lf 17249018101) (lf 17249018101))) (node (node (lf 12416393365) (lf 878294296783290396) (lf 12416393365) (lf 12416393365)) (node (lf 1135012671898730652) (lf 123155503644696) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1008927827197329564) (lf 1008922872280514644) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 141304358756543) (lf 130855172161606) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 999903581552459926) (lf 1144006673658003496) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 56630687899719) (lf 9371783744745506291740) (lf 56630687899719) (lf 56630687899719)) (node (lf 13134604257418382426148) (lf 8191237149027105013768) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3211535) (lf 130855172161606) (lf 3211535) (lf 3211535)))) (node (node (node (lf 10134610055) (lf 3211601) (lf 10134610055) (lf 10134610055)) (node (lf 3154436111) (lf 954868683447631936) (lf 3154436111) (lf 3154436111)) (node (lf 6107586579) (lf 9371954888128416448552) (lf 6107586579) (lf 6107586579)) (node (lf 62129856946225) (lf 130851414065166) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 14161240211) (lf 3449251) (lf 14161240211) (lf 14161240211)) (node (lf 3825541145) (lf 1035951068926492768) (lf 3825541145) (lf 3825541145)) (node (lf 16711753881) (lf 139653278580836) (lf 16711753881) (lf 16711753881)) (node (lf 17114816699) (lf 103364428267546) (lf 17114816699) (lf 17114816699))) (node (node (lf 6862900449933387776138) (lf 1008913529384468508) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 17114341567) (lf 1143997876692451352) (lf 17114341567) (lf 17114341567)) (node (lf 105785658228184424395685918) (lf 1144052852273938544) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 70927023808577) (lf 1933420) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 10773348921001831055364) (lf 15033983072) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 44535120437257) (lf 9298167905236374257692) (lf 44535120437257) (lf 44535120437257)) (node (lf 1612349146651181094) (lf 5460875833932270125068) (lf 1612349146651181094) (lf 1612349146651181094)) (node (lf 3293467) (lf 129757271130206) (lf 3293467) (lf 3293467))))) (node (node (node (node (lf 1335429) (lf 3457327) (lf 1335429) (lf 1335429)) (node (lf 11745435815) (lf 1135002772938129454) (lf 11745435815) (lf 11745435815)) (node (lf 1695939) (lf 10604118046) (lf 1695939) (lf 1695939)) (node (lf 15906726115) (lf 114358605185036) (lf 15906726115) (lf 15906726115))) (node (node (lf 1155211) (lf 3293533) (lf 1155211) (lf 1155211)) (node (lf 35737416622121) (lf 1008916277022687304) (lf 35737416622121) (lf 35737416622121)) (node (lf 117112149942421) (lf 116560312827956) (lf 117112149942421) (lf 117112149942421)) (node (lf 137455329886418) (lf 90169885884436) (lf 137455329886418) (lf 137455329886418))) (node (node (lf 117110136316053) (lf 878294296514854936) (lf 117110136316053) (lf 117110136316053)) (node (lf 138001528627387) (lf 1117019160754192486) (lf 138001528627387) (lf 138001528627387)) (node (lf 14832853147) (lf 837768494254080052) (lf 14832853147) (lf 14832853147)) (node (lf 139105067180253) (lf 108863462883376) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 103914386186381) (lf 963877533244899358) (lf 103914386186381) (lf 103914386186381)) (node (lf 141300197695665) (lf 9297915703657241051164) (lf 141300197695665) (lf 141300197695665)) (node (lf 1585337444088922192) (lf 81372987424776) (lf 1585337444088922192) (lf 1585337444088922192)) (node (lf 141304224751809) (lf 8781713125362212110384) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 2483101701) (lf 3391803) (lf 2483101701) (lf 2483101701)) (node (lf 10920724719606218145828) (lf 1035935128759353396) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 7449731143) (lf 102265856147496) (lf 7449731143) (lf 7449731143)) (node (lf 16913375466) (lf 8707745985290935238668) (lf 16913375466) (lf 16913375466))) (node (node (lf 11745222791) (lf 3424615) (lf 11745222791) (lf 11745222791)) (node (lf 11363716797751741415444) (lf 1026937272601968724) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 14430134471) (lf 138551351017536) (lf 14430134471) (lf 14430134471)) (node (lf 16980549861) (lf 96766955749396) (lf 16980549861) (lf 16980549861))) (node (node (lf 10671546515) (lf 1035911486507892760) (lf 10671546515) (lf 10671546515)) (node (lf 11658630518499585720348) (lf 85772107743256) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 68725718556701) (lf 9372062987713613070400) (lf 68725718556701) (lf 68725718556701)) (node (lf 9445872513899808129212) (lf 114362363281476) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 52228882915343) (lf 878307491728326696) (lf 52228882915343) (lf 52228882915343)) (node (lf 55531042054213) (lf 6862972507520915324956) (lf 55531042054213) (lf 55531042054213)) (node (lf 15772459235) (lf 129751499767816) (lf 15772459235) (lf 15772459235)) (node (lf 3383707) (lf 9445732872617296904260) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13221666949) (lf 3293509) (lf 13221666949) (lf 13221666949)) (node (lf 828759099802173576) (lf 1008913531397734458) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 62128917192777) (lf 8265006128515753967656) (lf 62128917192777) (lf 62128917192777)) (node (lf 140203773485231) (lf 81373390077966) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 936845489046913160) (lf 3457393) (lf 936845489046913160) (lf 936845489046913160)) (node (lf 1564839) (lf 1035945571368353878) (lf 1564839) (lf 1564839)) (node (lf 16711868617) (lf 123159664394326) (lf 16711868617) (lf 16711868617)) (node (lf 2056315) (lf 140747421515796) (lf 2056315) (lf 2056315))) (node (node (lf 32437673631771) (lf 810733704162213916) (lf 32437673631771) (lf 32437673631771)) (node (lf 4362592315) (lf 138548666662936) (lf 4362592315) (lf 4362592315)) (node (lf 1826911) (lf 9298276022413756923988) (lf 1826911) (lf 1826911)) (node (lf 1153061709118554334) (lf 129756331606096) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 1335331) (lf 12080734260) (lf 1335331) (lf 1335331)) (node (lf 127008023060679) (lf 900805694897848348) (lf 127008023060679) (lf 127008023060679)) (node (lf 134706081079493) (lf 8117504215927661133832) (lf 134706081079493) (lf 134706081079493)) (node (lf 3326223) (lf 8191345275000580702288) (lf 3326223) (lf 3326223)))) (node (node (node (lf 13356032135) (lf 3342673) (lf 13356032135) (lf 13356032135)) (node (lf 61026049777679) (lf 1008911878976176192) (lf 61026049777679) (lf 61026049777679)) (node (lf 14698602707) (lf 1144006672785473576) (lf 14698602707) (lf 14698602707)) (node (lf 70926084186193) (lf 103363622961166) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 46730922074131) (lf 3187075) (lf 46730922074131) (lf 46730922074131)) (node (lf 12416622761) (lf 1117015862219309152) (lf 12416622761) (lf 12416622761)) (node (lf 1117010369560772760) (lf 16912449648) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 2072701) (lf 8191246166121964421146) (lf 2072701) (lf 2072701))) (node (node (lf 8043618172539877081226) (lf 107212853608476) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12819226783) (lf 7084261378811794538524) (lf 12819226783) (lf 12819226783)) (node (lf 140202833862815) (lf 8190984947447971807240) (lf 140202833862815) (lf 140202833862815)) (node (lf 70926889590897) (lf 140753327095916) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 125905424130211) (lf 917571) (lf 125905424130211) (lf 125905424130211)) (node (lf 110514274869385) (lf 1134992876326748188) (lf 110514274869385) (lf 110514274869385)) (node (lf 127008828350631) (lf 81373255860236) (lf 127008828350631) (lf 127008828350631)) (node (lf 3490079) (lf 130857722298476) (lf 3490079) (lf 3490079)))))) (node (node (node (node (node (lf 548869) (lf 3408169) (lf 548869) (lf 548869)) (node (lf 810740302977712260) (lf 16913031292) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 114912455598217) (lf 92369580261406) (lf 114912455598217) (lf 114912455598217)) (node (lf 130857387475110) (lf 81373255860236) (lf 130857387475110) (lf 130857387475110))) (node (node (lf 9740205152082650513412) (lf 3359063) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 105015240155279) (lf 1035935129564659776) (lf 105015240155279) (lf 105015240155279)) (node (lf 51132995625029) (lf 105564793733166) (lf 51132995625029) (lf 51132995625029)) (node (lf 13577380161132323012656) (lf 122055320911886) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 83418980840616371656237074) (lf 3441021) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 16711688377) (lf 1144037463741677664) (lf 16711688377) (lf 16711688377)) (node (lf 6241869907) (lf 7379562416274619760686) (lf 6241869907) (lf 6241869907)) (node (lf 70926889361469) (lf 96768029491236) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 33537051025421) (lf 1144000076588236828) (lf 33537051025421) (lf 33537051025421)) (node (lf 11806208975238779568176) (lf 9371657643955939688476) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 8265145767599913156766) (lf 7231763262812585050120) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 70926889394241) (lf 120957285662756) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 1597575) (lf 3375413) (lf 1597575) (lf 1597575)) (node (lf 11745419399) (lf 878307492533633076) (lf 11745419399) (lf 11745419399)) (node (lf 1925315) (lf 783713204097630238) (lf 1925315) (lf 1925315)) (node (lf 1941613) (lf 130851279847436) (lf 1941613) (lf 1941613))) (node (node (lf 17985282052) (lf 3318163) (lf 17985282052) (lf 17985282052)) (node (lf 1369155863667154990) (lf 109964249923656) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 14295802005) (lf 116560715481146) (lf 14295802005) (lf 14295802005)) (node (lf 8121131061) (lf 114359142055956) (lf 8121131061) (lf 8121131061))) (node (node (lf 7822230220957885309074) (lf 837753102903230488) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 137451571470490) (lf 136352529055856) (lf 137451571470490) (lf 137451571470490)) (node (lf 16846119067) (lf 900825486107148352) (lf 16846119067) (lf 16846119067)) (node (lf 141304224719037) (lf 129754184122416) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 121508719730837) (lf 1116979578335592478) (lf 121508719730837) (lf 121508719730837)) (node (lf 1153027620231119024) (lf 105563585773596) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 17248821471) (lf 84671522357256) (lf 17248821471) (lf 17248821471)) (node (lf 1157564759124213952) (lf 122058407919676) (lf 1157564759124213952) (lf 1157564759124213952)))) (node (node (node (lf 2483200005) (lf 3277117) (lf 2483200005) (lf 2483200005)) (node (lf 97318121824421) (lf 1135006071473012788) (lf 97318121824421) (lf 97318121824421)) (node (lf 14027448519) (lf 125355600674856) (lf 14027448519) (lf 14027448519)) (node (lf 62129856929839) (lf 9445669791436188024844) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 11879440525) (lf 3244397) (lf 11879440525) (lf 11879440525)) (node (lf 134702859460757) (lf 116561319690324) (lf 134702859460757) (lf 134702859460757)) (node (lf 122609976631495) (lf 13422690376) (lf 122609976631495) (lf 122609976631495)) (node (lf 16443416757) (lf 9445615752638705991700) (lf 16443416757) (lf 16443416757))) (node (node (lf 1253401) (lf 1134990678310223896) (lf 1253401) (lf 1253401)) (node (lf 139101174472891) (lf 9150341748868272947224) (lf 139101174472891) (lf 139101174472891)) (node (lf 12839492374438441811996) (lf 9371954905720602493000) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 14093889002893577404478) (lf 130855037943876) (lf 14093889002893577404478) (lf 14093889002893577404478))) (node (node (lf 122606218076311) (lf 1008898684836642856) (lf 122606218076311) (lf 122606218076311)) (node (lf 11953940565910645915652) (lf 9150368772665060474908) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 8634112179769926238370) (lf 7231916385199915925512) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3178765) (lf 8707800060372300988486) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1543626759) (lf 3457353) (lf 1543626759) (lf 1543626759)) (node (lf 163834346553378) (lf 1116994971498381370) (lf 163834346553378) (lf 163834346553378)) (node (lf 1513271053890756680) (lf 7822320299542938452008) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 1144045712696983726) (lf 107761669537806) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1812111379) (lf 3473779) (lf 1812111379) (lf 1812111379)) (node (lf 4362543157) (lf 1117010368419266646) (lf 4362543157) (lf 4362543157)) (node (lf 15101239449) (lf 125359358771296) (lf 15101239449) (lf 15101239449)) (node (lf 8523833403) (lf 114359544709146) (lf 8523833403) (lf 8523833403))) (node (node (lf 10404369013426366930962) (lf 878307490923020316) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 8523341883) (lf 9150395792063801491480) (lf 8523341883) (lf 8523341883)) (node (lf 69825498701855) (lf 1144037459111051360) (lf 69825498701855) (lf 69825498701855)) (node (lf 2105473) (lf 129757136912476) (lf 2105473) (lf 2105473))) (node (node (lf 15235080355) (lf 13422911560) (lf 15235080355) (lf 15235080355)) (node (lf 8486430125394151096454) (lf 9150539909450900865052) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1099008066820260004) (lf 9445723832432693313544) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3375385) (lf 130855843250256) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 286739) (lf 3162411) (lf 286739) (lf 286739)) (node (lf 1026919682161262724) (lf 878307492130979886) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 647235) (lf 102265185058846) (lf 647235) (lf 647235)) (node (lf 7315742819) (lf 8117261023746805940236) (lf 7315742819) (lf 7315742819))) (node (node (lf 92919001325703) (lf 3490135) (lf 92919001325703) (lf 92919001325703)) (node (lf 131404458745999) (lf 1116999922857476160) (lf 131404458745999) (lf 131404458745999)) (node (lf 12544308438262509879316) (lf 125356003328046) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1666398940121808978) (lf 84672327663636) (lf 1666398940121808978) (lf 1666398940121808978))) (node (node (lf 86321931657363) (lf 3383707) (lf 86321931657363) (lf 86321931657363)) (node (lf 9150449853405299277976) (lf 1117018065000661092) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 6376087579) (lf 9371900848231422787630) (lf 6376087579) (lf 6376087579)) (node (lf 114852675792889672658288700) (lf 120957285662756) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 51129237020685) (lf 13087522846) (lf 51129237020685) (lf 51129237020685)) (node (lf 11806492703664571351088) (lf 7084306414808068325404) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 9371950412022486253726) (lf 81372987424776) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 70926084087873) (lf 114361021104176) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 1335443) (lf 3359031) (lf 1335443) (lf 1335443)) (node (lf 1384489) (lf 963869285632622644) (lf 1384489) (lf 1384489)) (node (lf 1053962173398139018) (lf 9298113863140357341214) (lf 1053962173398139018) (lf 1053962173398139018)) (node (lf 1639371844329750628) (lf 90169349013516) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 1171471) (lf 3514795) (lf 1171471) (lf 1171471)) (node (lf 12953460911) (lf 1135017070347386952) (lf 12953460911) (lf 12953460911)) (node (lf 134704470204565) (lf 136351925076026) (lf 134704470204565) (lf 134704470204565)) (node (lf 7852564565) (lf 129752305074196) (lf 7852564565) (lf 7852564565))) (node (node (lf 1237015) (lf 954846693215076376) (lf 1237015) (lf 1237015)) (node (lf 35738222026781) (lf 139651063988336) (lf 35738222026781) (lf 35738222026781)) (node (lf 68725987057755) (lf 9150593972437638709312) (lf 68725987057755) (lf 68725987057755)) (node (lf 139104664527069) (lf 120958896275516) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 990895282651873428) (lf 1144021518340046878) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 680003) (lf 123155772080156) (lf 680003) (lf 680003)) (node (lf 141302345474257) (lf 103363220307976) (lf 141302345474257) (lf 141302345474257)) (node (lf 3195139) (lf 108864805060676) (lf 3195139) (lf 3195139)))) (node (node (node (lf 10000343173) (lf 3440961) (lf 10000343173) (lf 10000343173)) (node (lf 97318121808009) (lf 864793392365174842) (lf 97318121808009) (lf 97318121808009)) (node (lf 14966972615) (lf 139649252048936) (lf 14966972615) (lf 14966972615)) (node (lf 61030076833839) (lf 122055186694156) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 14027202703) (lf 3162479) (lf 14027202703) (lf 14027202703)) (node (lf 1098981675520925844) (lf 1135023667417153620) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 15101255893) (lf 117661971955796) (lf 15101255893) (lf 15101255893)) (node (lf 1693423836756607032) (lf 9445669795834234535956) (lf 1693423836756607032) (lf 1693423836756607032))) (node (node (lf 10268893333) (lf 711654512359882780) (lf 10268893333) (lf 10268893333)) (node (lf 139100905971869) (lf 105563317338136) (lf 139100905971869) (lf 139100905971869)) (node (lf 139103322218653) (lf 9298276015816687157320) (lf 139103322218653) (lf 139103322218653)) (node (lf 141304358985951) (lf 122059079008326) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 122608365592719) (lf 1116985075893731368) (lf 122608365592719) (lf 122608365592719)) (node (lf 8412670170696942895236) (lf 8412553052910864777244) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 64328745918533) (lf 8781496930589865377800) (lf 64328745918533) (lf 64328745918533)) (node (lf 3293453) (lf 122059079008326) (lf 3293453) (lf 3293453)))) (node (node (node (lf 10134560903) (lf 3293515) (lf 10134560903) (lf 10134560903)) (node (lf 7449485359) (lf 1144021520219095098) (lf 7449485359) (lf 7449485359)) (node (lf 5839167571) (lf 1008898683024703528) (lf 5839167571) (lf 5839167571)) (node (lf 9372022478413690945710) (lf 122055320911886) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 14161191059) (lf 3375481) (lf 14161191059) (lf 14161191059)) (node (lf 4362543145) (lf 1144031966183538774) (lf 4362543145) (lf 4362543145)) (node (lf 16711950537) (lf 139653010145376) (lf 16711950537) (lf 16711950537)) (node (lf 16980598971) (lf 130852219371546) (lf 16980598971) (lf 16980598971))) (node (node (lf 102815008776339) (lf 954870333855924252) (lf 102815008776339) (lf 102815008776339)) (node (lf 12953575611) (lf 1008889886931681304) (lf 12953575611) (lf 12953575611)) (node (lf 105785658228184424664186958) (lf 9298276032309361573990) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 70927023841345) (lf 129757271130206) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 55528894308389) (lf 14362435670) (lf 55528894308389) (lf 55528894308389)) (node (lf 44535120453701) (lf 9371909845535072895004) (lf 44535120453701) (lf 44535120453701)) (node (lf 1099008066820014244) (lf 129751499767816) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3162395) (lf 129757136912476) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 1106053) (lf 3326251) (lf 1106053) (lf 1106053)) (node (lf 6912548903) (lf 107214061568046) (lf 6912548903) (lf 6912548903)) (node (lf 876611) (lf 123155906297886) (lf 876611) (lf 876611)) (node (lf 8255299691) (lf 103363488743436) (lf 8255299691) (lf 8255299691))) (node (node (lf 13490135177) (lf 3195229) (lf 13490135177) (lf 13490135177)) (node (lf 1071961176731410574) (lf 1144021520621748288) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14295916741) (lf 102266661453876) (lf 14295916741) (lf 14295916741)) (node (lf 2056419) (lf 84672327663636) (lf 2056419) (lf 2056419))) (node (node (lf 86321931657349) (lf 3506559) (lf 86321931657349) (lf 86321931657349)) (node (lf 8254873627) (lf 1144039662764933220) (lf 8254873627) (lf 8254873627)) (node (lf 14967087323) (lf 9298194936729743179822) (lf 14967087323) (lf 14967087323)) (node (lf 141304224768237) (lf 130852890460196) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 86322065875085) (lf 900806796221415454) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115557171377) (lf 8486258964412544385052) (lf 106115557171377) (lf 106115557171377)) (node (lf 70925010329681) (lf 7674512142180183867400) (lf 70925010329681) (lf 70925010329681)) (node (lf 141304358969537) (lf 129754184122416) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 1089541) (lf 3506487) (lf 1089541) (lf 1089541)) (node (lf 31338833158153) (lf 1026919680415924276) (lf 31338833158153) (lf 31338833158153)) (node (lf 7449747535) (lf 9372080983420424912926) (lf 7449747535) (lf 7449747535)) (node (lf 139104127639781) (lf 103363488743436) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 1216014783430770703) (lf 3539301) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 33538661720085) (lf 963886881576763476) (lf 33538661720085) (lf 33538661720085)) (node (lf 1540282755446358038) (lf 123158187999296) (lf 1540282755446358038) (lf 1540282755446358038)) (node (lf 16712114405) (lf 8117306064141126238228) (lf 16712114405) (lf 16712114405))) (node (node (lf 10268893331) (lf 1008913529116033048) (lf 10268893331) (lf 10268893331)) (node (lf 68723570860061) (lf 1144050657881211000) (lf 68723570860061) (lf 68723570860061)) (node (lf 68725987057749) (lf 1135012667536048192) (lf 68725987057749) (lf 68725987057749)) (node (lf 9445872513900345131228) (lf 130854501072956) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1302559) (lf 878300894658461736) (lf 1302559) (lf 1302559)) (node (lf 1728707) (lf 136349911810076) (lf 1728707) (lf 1728707)) (node (lf 6913040483) (lf 120955406614536) (lf 6913040483) (lf 6913040483)) (node (lf 3416479) (lf 120959433146436) (lf 3416479) (lf 3416479)))) (node (node (node (lf 11074117765) (lf 3195205) (lf 11074117765) (lf 11074117765)) (node (lf 828759099802173604) (lf 954870335869190202) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 14966972559) (lf 8264952085320225423400) (lf 14966972559) (lf 14966972559)) (node (lf 110621361578709332567638062) (lf 130851279847436) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 14027202697) (lf 3342703) (lf 14027202697) (lf 14027202697)) (node (lf 1564857) (lf 1008923977362178134) (lf 1564857) (lf 1564857)) (node (lf 15101255881) (lf 136353669906516) (lf 15101255881) (lf 15101255881)) (node (lf 16712114361) (lf 122055723565076) (lf 16712114361) (lf 16712114361))) (node (node (lf 12416393353) (lf 10470121500) (lf 12416393353) (lf 12416393353)) (node (lf 1135011022429913244) (lf 125354526933016) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 1135030266232520860) (lf 1117009263874408532) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 140204578824415) (lf 140750776959046) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 999903581552459918) (lf 1144021519011135528) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 98530627489893313900199942) (lf 8265006121918684200988) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 130307497681093) (lf 107761266884616) (lf 130307497681093) (lf 130307497681093)) (node (lf 3244303) (lf 140750776959046) (lf 3244303) (lf 3244303)))) (node (node (node (lf 11208351879) (lf 3244369) (lf 11208351879) (lf 11208351879)) (node (lf 7449468967) (lf 954870336271843392) (lf 7449468967) (lf 7449468967)) (node (lf 14430150867) (lf 9298194933431208296488) (lf 14430150867) (lf 14430150867)) (node (lf 70926084202577) (lf 140747018862606) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 945840594210685075) (lf 3473785) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 8120639529) (lf 1035951072684589152) (lf 8120639529) (lf 8120639529)) (node (lf 1117015867253227720) (lf 136354877866086) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 16846250171) (lf 7674728324857902694426) (lf 16846250171) (lf 16846250171))) (node (node (lf 8043492070650799079562) (lf 1026927927893983260) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12819325103) (lf 9298275989428408090648) (lf 12819325103) (lf 12819325103)) (node (lf 140202833862875) (lf 9372081032898448162936) (lf 140202833862875) (lf 140202833862875)) (node (lf 70927023743073) (lf 1949806) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 10773348927598900822020) (lf 15301959780) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1477220814650114056) (lf 9371954881531346681884) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 1612345298024710182) (lf 78074720927756) (lf 1612345298024710182) (lf 1612345298024710182)) (node (lf 3326235) (lf 130856782774366) (lf 3326235) (lf 3326235))))) (node (node (node (node (lf 1597573) (lf 3178801) (lf 1597573) (lf 1597573)) (node (lf 11342766215) (lf 1135014320159031342) (lf 11342766215) (lf 11342766215)) (node (lf 1794255) (lf 136350046027806) (lf 1794255) (lf 1794255)) (node (lf 16846266603) (lf 120955675049996) (lf 16846266603) (lf 16846266603))) (node (node (lf 1171595) (lf 3342685) (lf 1171595) (lf 1171595)) (node (lf 62125695688745) (lf 1026930675532202056) (lf 62125695688745) (lf 62125695688745)) (node (lf 14832804037) (lf 136351522422836) (lf 14832804037) (lf 14832804037)) (node (lf 2007157) (lf 96766955749396) (lf 2007157) (lf 2007157))) (node (node (lf 117108525670533) (lf 10201686040) (lf 117108525670533) (lf 117108525670533)) (node (lf 138001394393243) (lf 1135033559263707238) (lf 138001394393243) (lf 138001394393243)) (node (lf 14967070931) (lf 1008905280094470196) (lf 14967070931) (lf 14967070931)) (node (lf 139105067180221) (lf 114361021104176) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 121506572230797) (lf 1008893187278503966) (lf 121506572230797) (lf 121506572230797)) (node (lf 869299194305118384) (lf 9371702679952213475356) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15101321437) (lf 84671522357256) (lf 15101321437) (lf 15101321437)) (node (lf 141304224555201) (lf 107764756545596) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 4630585349) (lf 3440955) (lf 4630585349) (lf 4630585349)) (node (lf 10920688686960707141640) (lf 98965375549492) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 5302181903) (lf 105564391079976) (lf 5302181903) (lf 5302181903)) (node (lf 138554371817700) (lf 9445615748240659480588) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 11745353871) (lf 3457383) (lf 11745353871) (lf 11745353871)) (node (lf 103916265447589) (lf 1026937276360065108) (lf 103916265447589) (lf 103916265447589)) (node (lf 14430134423) (lf 139650862661696) (lf 14430134423) (lf 14430134423)) (node (lf 16980549845) (lf 8117414150532183326740) (lf 16980549845) (lf 16980549845))) (node (node (lf 14429642899) (lf 83572212760600) (lf 14429642899) (lf 14429642899)) (node (lf 11658900736126696767516) (lf 92369177608216) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 12839492374438441861204) (lf 9372081002112122585152) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 9335178535360133824700) (lf 120959433146436) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 52228882882575) (lf 900812293779554344) (lf 52228882882575) (lf 52228882882575)) (node (lf 11953940565910847266882) (lf 7084333436405832597532) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 15369789603) (lf 130851011411976) (lf 15369789603) (lf 15369789603)) (node (lf 3178761) (lf 129755526299716) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13221798021) (lf 3342661) (lf 13221798021) (lf 13221798021)) (node (lf 828759099802157192) (lf 1026927929907249210) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 12396716473473078771784) (lf 864783494948585512) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 140203773452495) (lf 84671925010446) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 114361021612172) (lf 3482023) (lf 114361021612172) (lf 114361021612172)) (node (lf 1564823) (lf 1035945575126450262) (lf 1564823) (lf 1564823)) (node (lf 14430052505) (lf 125358687682646) (lf 14430052505) (lf 14430052505)) (node (lf 8523849851) (lf 96767358402586) (lf 8523849851) (lf 8523849851))) (node (node (lf 50031738724379) (lf 878300893853155356) (lf 50031738724379) (lf 50031738724379)) (node (lf 4362592287) (lf 139648178307096) (lf 4362592287) (lf 4362592287)) (node (lf 53332690034775) (lf 9372081013107238862932) (lf 53332690034775) (lf 53332690034775)) (node (lf 1153061709118554302) (lf 130855843250256) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 303139) (lf 13087703092) (lf 303139) (lf 303139)) (node (lf 127007083520135) (lf 9150485866255372320796) (lf 127007083520135) (lf 127007083520135)) (node (lf 134706081079461) (lf 8191291192222633558024) (lf 134706081079461) (lf 134706081079461)) (node (lf 3391763) (lf 120960238452816) (lf 3391763) (lf 3391763)))) (node (node (node (lf 1122313) (lf 3375445) (lf 1122313) (lf 1122313)) (node (lf 61027123585039) (lf 1008913531800387648) (lf 61027123585039) (lf 61027123585039)) (node (lf 14430134419) (lf 9298275998224501112872) (lf 14430134419) (lf 14430134419)) (node (lf 70926084186161) (lf 7674728318260832927758) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 29139004497941) (lf 3219847) (lf 29139004497941) (lf 29139004497941)) (node (lf 12416622745) (lf 1117015865977405536) (lf 12416622745) (lf 12416622745)) (node (lf 1117015867253129368) (lf 17046683760) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 68727732019293) (lf 108861986488346) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1286173) (lf 1116978478823964700) (lf 1286173) (lf 1286173)) (node (lf 17114325167) (lf 7822131141761518780444) (lf 17114325167) (lf 17114325167)) (node (lf 140202699612375) (lf 76974940848136) (lf 140202699612375) (lf 140202699612375)) (node (lf 70926889590881) (lf 140753461313646) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 125906229436579) (lf 1597552) (lf 125906229436579) (lf 125906229436579)) (node (lf 14027399367) (lf 1144000075715706908) (lf 14027399367) (lf 14027399367)) (node (lf 131407143297191) (lf 6936642381429482881036) (lf 131407143297191) (lf 131407143297191)) (node (lf 3227941) (lf 140753327095916) (lf 3227941) (lf 3227941)))))))
set_option maxRecDepth 524288 in
private def p34060 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb6c16b80a1013e284c55e8a2512461dec0988a4b2126264255ec01900521b6c180830d02520c1c55e8a75125229c456cc10321652af600c80290db60c04186812905b60b5c050809f0ef62b740988abd1332424c5684ad5921e22e255ec13102062af48598ab0957b1ba43b085832166265a509c029003204a421580a1013e423c2a981311426294c0818abd152226a43bd81db0b062ce255ec7870a6e2b545384a53959a1e1c53a4a13948e1e1c5124297938e10ac01080190d6a1ae435d8297145628bc52384dd09b2138404d8a291466154c49180810a6e379214bc02b0d76006435b820d0d721ad44e3842b0052008450984dd09b2138404d855302520a5c529892f925e2af454c81ef01023712529ca5303de24e45888a9f020614dc56ac0811b31294e56a894794a6251a56ac1031d6e364429b80811559284e01586bb00321adc10686b90d6a271c2158ab515b22ba40f78a1315aa154c529c5371f0d284e35b8ad903de1ae455a802b0d7600641068029004213cc27781291266026c54d810301023642493c307124e134c27289cf94f22b543c78ae0924f273c1838927156a29d426c8ab90f1e2b124e7c301060e289451784d91466268e3c78a3e924f0c1c16c82d7138e027c4938a5314f2268c4e7821514260a643308ae10ef22bb2529c9c715ba040c014801906020c3409483070042137404d90b50032008418684dd013613644e3892715ba040c3598029060204a417282db05b20b5c21180a1013e00b485b86970c0a41bc0ed8a530f1e1e1c49e86e91651294e54e8d83133d24f63c3877b14da1bbc59c4927924e00a400c8301061a04a416d82d70142027c52981db127942de16b80a10652136456e81030d660b9485b8a6d160a1de457c4a6d8ef629b40a4832d0fd60aec3dc882ca16f0b5c05083290032008418684dd0136136418086d7138e00ac3af87610cc212ec34e85bb041a0a5c3c78a63142a08544e74add861a0c1c494893309b22a8e49a878f127d249e014801906020c34094830705ae028410b90b7139e249c4d1c2d70142296419486f50dde2bb43b78ae8927b008400c893d15ba268c08184dd01362a8c6c1c0811b05294e014801906020c34094802114a624f456e810309ba026c8598aa294a700a400c8301061a04a418382d70142085c85b89cf2172249e26c8a53124e423c377832894a7040c52950b985b60b5c21584230142027c52c83290dea07442c74a53861a0b5c05080210032137426c809b21662a74529877b06521bd455850b7861a0c1c010801914f224a426e8103013642d653890b3810236724e7c6b3061a0b941ae832d05aa20bc3de88270576040c48f49c7939e271c4e550af82920b5481987e6911311bc4449018938f008400c90af138e13cc277809b216242cc4dd83070db61a4435a907713a21dac4ea50b38f0a1de44e889d50d6a1ba436d82d70ec142c604f809d0b4a036a857c78f0f0626ec4e88307215b1ad436d48dd91be2372855c3750dd242a609b8760a14f0d340d850a58dd21a7209bc42b0846028404f802d0056008400c8587026e0742851c6c505a1427685182b29b3742741594d838142027c6c18d9b037a3632851c37f0ec60a141714297803200b41e6893515722bc45198a9d077a07bc14b50a183a2161a84fca8d0f1e2bf284ec9290f0a1de44a3894b21371ba41bf8760a13337f484bc1891d5117e632583d50bf142563dc87eaa127160c0ed50918dea1a724eec9f703de2772847c935128e1e1c494508d82a6026a808c6f52021422e04f809d01bd42263748760a10f22e44878804a10b184c3185083921e221a6e1c6e90ebd0a5e0408dc2852b0a5416e8296a103078c11647e391a61f8a3a0c51d02ed1cf63a086910e7917be37783268bd308942e18602875317a434985ee874b0ea416b83a4a0ff34cc6b3878b1ad541f669a8d710ede35ca83dc0ed02ed41e636185e4a0ef1e6483ac3750ec141ce184825ca0e30e741ca82e2a0df13041f248c7918e21664768858a0db0b741d0506b80b20f3240dc28105aa206c47a883287cf0ed41f35069966a2bf43bd8a8c903b0dac3a58281122a237c40e425f8442181a12cc25905b2097a09bc139026e161c2158034a0cf08a4832c5bb0c05418e0219061814e0a9482fc7c911fe208282ec8fd101d1ece05387cb0f6621641e1505b8a8641663e6905791a6226a82ac3ab0ba20f0a829c3ab0ba2012c1e148158d7a1a723dac7b51029414630d842ea09f012c1d583c303ee2174400c8a71001413628f869ca097186c31d481191fe2042824c2730169411e05a9023a0462042822c523085d407e021901f014d410e2258668a083012c11a83f1207f0194043503d8c3209bc131503b860a0e9a81cc4b711131a3c444890511c5218647e8860a06f19d431750358c2618ba819c90f105d40c640788fd0f8d40be03580b4a02f0e043749016a05b02d42098262a0571f1c814c8fd0fa5409e47e87eea04b1fc4811c8ff0fa9408646588a70f9d407e0fa901d8f961ffe47687fea03714dc355870ea03311bc25b50178afa1e4c3b0501588aa19b2809c22105c540461bd8328a01f0dec37a8324a01b1164061500b83fa080c01a50098cc2401e1148608a00b0884301413b899a04ec28050038b6e1752800c5b70be92d9e17382f116cd) (ReplayFast.packedGroup 6 0x274010801907061e2c1799093127e2b847c38131029a036c3f3809b0f7a138c4439019158942663749077213142864dd878b139542664f1878b13f5424e4ca878b134929660ae8eea9267028404f89329173085c36888ef0f7a20bc44388b905aa17d434684b714b20d944cd508f921e23ba7c3c09f013a268a548ca910f021df45444a9196521e2c5484ad985ee2b62405c8df10153e1609b8a050efa27ea4e8c9d10efa272a7c1cacd0efa2b12780cd9b013e0abc75fc3a705b20a4275cc10112713ade050809f0afa074a523c0a10dea0ca24c1c9830efa25ea4b0ca470efa28fa4adc2f90d4e2cc44ad8961129e08541b1813105aa20bc3de88ef0da13a4e0918d829b8b04cc098899a9b3728543be8a1c9b3327cc09b8d918f1227ea582ca950f1a2c12427c84f11e723d44794a6994d21df45314d8392a626d4598c0ff12712c7e01480190dd21cec35f86c102512c5635e873a96232c44582877115f12c463c4877316592c0684a88f895eb1dcc3ba8a7c95e30bb43538aa2924702844914add8dd21ce256cc24315831b4455cc80b11be23da55ac2fb059d2ab63c68a8895470aec4148a9f8f6e23c43684a9d8da20ae4542ca9911e129b61c081d094b70ccc76041d786e607420e9c1d305be075a529c1ad12fe28ce49c892f925e063c500c1851c1524e6050809d1271238647082ba93bb1a5c39b49c79d26062475f49a380fe036a4cfc6c10e75251e36086e90e7521465988a8d0f0a2c921c3c891070e1eee3dd8850927b14e47b24939a1323a3a09bc137140124d62d58554925f028404e8ed11e020604724492386de0c8218bc0a1013a369c6bf81891bc90a5e363834b0a9a1cea09bc13703b60a5c35c84e50db624bc5194297826e0a5c4e3831703b628cc49186db125f0c1c4d18a2492471ad45238783147d223644688bf91be22fa18bc1db145612cc211802d0042006427984ef01360f941e589231452020455a8a3b125a0c5c51b492d8d6e2ba416c86da862f0ef46eb41db8d760c0436d4137938e00b401580290042006415a81db0db61adc35c83d1041a04dc27984ef0252026c497831712722b6454f431783de267c49e892c826f00ac15a801903b61b6c35b820d0d721ad44e38935026e2b343c18ac4826f271c14b81db0db61a7c35b86b50d7200ac15a8019041a24d418b842b0aa600b41e8869105d212cc014894716221db458a83750ec204dc094893913ba294a4a3c42b0aa612cc0f7899f128e13d4556876d15620dd4854494783de0ba415a8029003204a44a38a538266040c15e8eb7104e16544e7c7bd154524d6016801907a20ad40148ab915e207bc4cf8a9d09ea04a449e8934862f00b400c83d1056a00a418b8ab915e207bc4cf8a9d09ea04a4847893d82063ae218bc317005a00641e882e90f0e294c58881ef127a423c27a8aad133f0ef47c2493d8266040c15e88e19536052218bc42b0aa600b400c83d1056a00a453a8a7d15022a440f785371f060ef453884f50252423c0818eb683b7271c15a8297096610ac21180a1013e00a400c82d705b60c1c36b830d139e13bc274812903b629d453e892902060c5c54a8ac114ea29f42158553152214dc7684317896610ac21187430ac6161476b41db896600b4014842b0906006415a812905b60b5c56e8133127a2ae423786b302060c5c34b81db14b61bbc8488b010ede2c120edc6b305d2028404f832d0576397474b88270f7a221c80c855d037a076c4cf431785d20284194869d14b616d419682bb1d2e209c18b87bd11c21a3a49ec13305b60b6416b82e9096602843c7877b127a2a141948ac502661acc081814914da1f9c3b087bd0aba2a8e4439018950b04cc34b8aa30c0a11bc08183d3029212e4508d0830fcd24f63bd802d005210ac24182e914221a5c55186b302062a14848893c9547294c3748ad0950b1e1c17486b30206052453687e70dd21ef458f8a69105e085c5514a1188461dec21582e901420ca450885870ec22a1256ec42b0846028404f908f126a1dec4a58ac18dd242843b04aa386ba0b5254dca990fd12a1656886b3020629b24e7c30d060e0b6415a82970966271c211802d0056008400c809b07ca273c2728a9b1546020455a8add150a2ba41068ac115012b760408423004200b41f282d915b92ba62dd860495bb108c016801908da2b743c78af51bb2378430283ef0b760f346eb4add856a00ac00c8b190c0a16ec1068b0b158307bc6e24ab587aa3762551ca71153a1e3c5524a9b954624a24e7c2970966008400c830d01360c1c4e382b5013e0274014812909f2273c85880d91b3624fa426c84d153324144144a558b56036a508c0a1013e07424e7c02d0966108c01083e505b20b5c1748133139e2a6453a8081142205343f387bd105e0b541b0835d06be2b4452a89990afa284e37a87609423085c10a8ac11422181c3308ac50ef22b424e7c2db05ae028404f8103216642c40ed899712673b5c72e81bd1d2d249e3de882f05a90a5e4e380290042006414b86db061a0c0449384e509b213bc0948ab5145e24cc54d809b15b1249e14b86db060e249c26e89ce924f0a5c36d8927061a0c1c4e380210032026c50984d3139d2af6427880991ea2022509c6db06020c3401480190252284c5198ab9126a2b6454e4a138db60c3427c8301060e)) (q (ReplayFast.packedGroup 6 0x22e611e888185aa40cc402482f8d820b42414c13520311fae57a8b048f73292c0828ad08923064c76041d78322383a0a6c7b9127104be0978137014202740a68491035a16ac2a787eb03ae2a423f5c09d013e1fac06d4819842a2b623f5c07f21160a6c4b086a713a22a441578ad9042a366a304c37b148d1246050809f0fd6074c26d84f109ce03e408c815309221a943538a2a8923182424889c1138a26d43dbc46f153e028404e882911020aec247832b0a5606c2248c6090846008401683e5013e027440c8991145628a4517813508de1b4447788f10f7a1edc4438881203212e4248856d07e20f541de8a4b147628dc2dd9009141a085456c829b01b120664f5881906562a8a40cc0a1013a06c4295881913dd1fae050809d0b3e06b40a990b08c130bdc17689b4829b04dc09784e7029a25b435284db12e2254c17b86d111de1ef44438997130506e603f8158829b1fac09784db09ce04dc04f809d029a06e40a7815502a6182485888b901b2428417b909d026a20bc35286d111de1ef444390190ada2a543c58b2c925f1ba43ae48b994f21e2c570487f826a028404f86a508de123c43f87bd110e12e44ae89791dc60fbc7734609825e04dc27384db0372054c8588608905f2b443ba8a748c13028404f81d3212506e6050809f037105363f5812f09b6139c09b80a1013e05340dcc9390a56167c0e989b105ee24cc4cc86a50da223c4482899b08de2204247414d825e0c140a684e7003200b427883cb09b6108c01083e508560284014815302560d2c49183a306ea0dcc2c781b9137e27144dc89d5131605742b68ef91dfa0fc46d241b98052006409784e702560c14360834b07460dc41b9837505ba248c0a9802d09e2136c211802107ca04dc04f809d14aa0bdc211842d0e761a5c504866b0ee218245628a15134a2b8458c86a50ca204d42b688b8829b1fac09784e7026e10ac2ac8f83026e2a4409b812f1272274426d81b9029a1a9417b8b3915da14f440cc46f0da2123c4788281920a22020dcc1370d4a04bc0a7815513a20bdc0a98eb706ea291c17183a3074e084c195829b21623c0483b876314d20d8c36e86430da223bc3de8819105e20ec14082d5063206e44c647eb825e1fac49789528fd704bc26d84e7026e0bdc3f5892f12da25c435286d111de1ef44438997932e253c09a90190aba15b44c386e920ee25943c5897a932f028404f81d3027215f40e8898706e61dd44b24979826a06f480c495d9cd60fbc733494b9c3638641f78e1c925f139c00c802d09e20f2c26d842300420f94050809f013a1ee42d5859f03a624bc0c08df71c3638647108e1d037a0fbc4cb492f89e2136c2118021005a0f94273801907961ee42d580a11dc63b9c77283ef13cd1fae09784e7026e10ac2ac89830f7303e4050809d125d0a5e49989ac83af028404e8349035504be09b8297025e075c59c877d16590c5e580814a83af04dc097814d8ee21da4594412f852e04dc097894b0ee224fa097c12f00fe366404f809d14aa04dc6cc829712f228cc3f5814d1562075c598895c83af25e40a68ab1025e366451984e3139602045148b3112d105360978979052e366409b8029003228cc09284e3139602044dd412f826e0be44bc8d990052006418b8a33025e03e4091812502960d2c17d84cf07460dcc6e2412f9b3225e409b82f9062e28cc050809f156205340a5812f02621ee40eb894e8f73028404f8021003224e46c7859f0136074c26b8dc4829b36644bc813705f20c5c51982970142027c3dc837303a204bc0a647b985f21ee43f5c9870ee225ea3dcc0ff132204c40a64317826e0be43f587b911f20c5c6c1c6a50da10c5e14b8137062e2b443b88ac49467153c5194ab186960bec4f1c6c1059d0c5e09b8979052e366401080190a9a138c04d8a3313c61dc418b49e3965a133c4f14a338142027485349e38fd61ee447c87e70f7a221c17c80a1013e2b8436881330d1612dc2ae856d03a626924e5c297026e27543b889ca93772ac43b88aa4862f0c5c4c34979852e366409b897913c603e458f89bb0f161dd459649bb952a24a451989ba963f028404e802900320494094834f036128ce17c80a1013e138c2678a7114f20204099814b0fce1fac3de87b9110e23e4368868b096e15742b681d31329278e4bc891f013a02840d687751466261a4bcc0a1013e00a400c859f0a9e15340e9812512b61dd44a5898715a2246c4d6495b8052006409280a1013e074c4b28a751252246c4ca42979b3204dc01480191f0a1ba414b859f0a9e153475b9077024a424c4ad896514ea246c494495b80520064092878b127e25ec562891b820224ca14bc1371b323e14050809d213215742d285790afa3e1c14b891b13760dd44ad8b1f074606c417d8d8292b7246c0148019069a0d2c7494297826e36647c290990b4a15f42ae85791f0e0a5c4f1491f814202740d68a3312c90a5e37480290032247c6e28eb912b61afc14b873b13220d3409189789d73027c04e8021003204c44ad84e30136036a4bccb3112ad256e37483750ebe190c52382f70052006475c834d069604944ae895b0d4e2cc433088b912f13ae61ba86e90142027458f83a303621cec17d869f0da223bc3de888712ba2cc44b6901912e1256e04e80a1035a0d2c4ad895d94563ae44ae4f87813e) (ReplayFast.packedGroup 6 0xdec50949e780a610241e749d58dbe1dac326874693a304644e5c2ff059d214654888508fa71f4c47e87be90e321c420d49c590ae21d24e0c045135b029c4d4c461134b1f44425887c932b0de4190498d814e1f2c04387c391da1f0a4c3c29104521992494c9a7013a027c06f892906ea1e644ca83a69253269c04f809d01be398c0508edf085a108c49481bd1e4616a47cd89870cd63ca413d8a21143a1dac50a4929813e027406f89a7134a16a4494898c934b027c04e80df134e02840e989a5135226b43b585b11f35269e04f809d134e037a486d08f121926fe3ea89bb91fe231209bc767026d213642682ba9373128c0d549a7813a108c04f846d081603624cac303060a027400c8021013e0364235809a930f027c1b88ebe82bb057418c497f85b60b5c0e849298142027c494490f921e24324b8c50f037a058a4adc2df074d252e0738162926721fc053485791fe215a494c373074e0b6c0e8491f82c6246e81387c6910f221c05248e189461552443c3c110ff1f44425885e90770d2c091482f90ca23b43eb482b914223f443947bd91ea20aa3dcc10305751ede487883a8c1308041a843a18312367a1c3c2210c0904de1d0812f0142027409b838715121edc27286bf09ce15342678b25127e2b8417c877502662cb4374873b065618241a78a3f0d4e06b407c88e08c13405c4d2860914c6247c4bd47b7826e04bc1d080a1013e00b40148019158a1edc29585ab0b3e153c0e9897b134a1ee407c812509e613c426d8b2507962a9443f8ae08f73028404f81d3134a2b14211809d005a008400c89330202041449f8a3f061213c426d882f07960f94552820112962c2c0c089b88f6f028404e87b9035a1ee409b812f07420e1c54480f9158a028404e81b1163e0d3c27984db147e2c9457082e70d661eda3dcc137025e0e841c38a89014200a400c897b029a04942798b250eea2cb4304901714c629644d24387870e1ee415883a48f732b14519897b0142027c0148019069604ac51f8105029a167c0e9893313490e1e519897b00520064273854d1236139c49f854d146625ec21680a1005200642f7873d14c61ef40918a3f01fe296a09bc3a1025e10b4211809f005a00a40108019070e28cc09b84e50d7e139c2a684e3099e0f943dc89290e7a1ef409188868f7b1ef431d48879466221c2a6814c925328cc44380290032246e1a5812302991ee637483750e6e27046e1863b0cd20a5e1108ae8826f04bc1c38303026e0dd415883a6826f04bc1c38303074228cc2168423005a00a4010801912f20a5c360834b15621ef4166812509e2136c31d83e5074a1ce412386970c0a28243b88136852f28cc44380a1013e00a400c812b1236167c0e989290ee21ee414b49298142027c0e98ac91486269c0828932923700a400c8a3302560534443c97f0ee2261a3dec6bd06060d2c10082cc870f0e1c1d0812f005a00a400c8979151a1dc454a86e9202e265448d86930d3e1afc36086bd14ea28941e88a8105da1b4447787bd110e256c3b0897105ba18141e989bb14f2135c26d8a71125204a41de81031d8926ee09a846f0971256e2ae8579105229e248dd017132a182452786e912f22a3421680a1005a006448d8a7112b61d844b882dd13960f344df8a810a9e15344b28a7502ba26e61de8efa92b7028404e859f0e760cac48f8965035a0d3c07c8af11449250e54282ba923f028452c491b89c613c448d859f163e247a48dc4e3005a00a421584d7090613c4374842d12e21a742dd89bf0a9e256a1c3c3a1025e10ac01680290f1626e4374860912f2299c1ae89bb09c613c426b8ac912862b9424182f1026611bc4e2876112e20b741c0837f134e286448d82a10d261b043028a4307a60cb41c384b8938b028404e859f163e294a48dc97912862b24374842d005200644b8869d0b7626fc2a7897f024a246a4dfc6e9137d26ee4bc89bb044227124e5c423005a00842dd8ae90d3a12f41f249c59376182453386e9084600b4014802100323adc4d389c520de0f9449784cf09b612f42fd8ac912861a743608a430252040c49949c5814218145748693138a29644bf49c5885a153c4dfc63b0e6d26ee4b88579026f008421183e715522c7409b8ae492e31ba4216842312e126e63bc878b025e25e459a43a1825e0e844bc895c87430e840978303069a26ec35e86db13722c944bd89c5162126e6097830313761af436d83a1069a26fc4e28b111371271635e834b069a10b4211809f005a00a401080190dd20dd43b08dc3138219a411085bb15d241bc26083fb2156179409187350299270610e82ab052126fe4b9878912fd26ee1d0812f00320d2c015820f060626ec1588256937710b421182dd043a08843348dc3162242b459289b9966a1ddc57e49b585ba0e9a4c5c6a71315266e260858693330c2404a8158932f125434e499186e60e9a4c5c2ed1539260e34c873a874304bc1d08979861642b24b8c761125e25b61bf866892bb257457c8aad1649257684f896d0f1229f21d0c12f12e20e8457e877712ba2cd21d0c12f162225b43c483a114f925c60978af9164a1e3458883a1151125b63c5878d15f1258616e82d704b91fae3f5906892bb2c941d0909e92a70c2c36d43a186060dd415883a0826f0f547a8412f826e36440974939a11e221a097c12f13e5))) (q (q (ReplayFast.packedGroup 6 0x3f1c21b8fd88cdf19d43408fc8881f0ecc1e5408b881e022c7a8843f1cf9103e0458f5108763e9c2188b1d081e05fc0458f51087a03243378f37158a16944dc4ac59c2e294e79781891dc119be58e80cd019210c414d840f02fe027c0458f51087a145c2d085550aae1afc37e8a530cde2b12529cfad1c72294c6e7440f81163d442078af896031f043e4c8ff0f912be621d8fa6881f2c74064840e895b0edc217440f8116385c7a88b1d0116103c2568fa89197169423644ad8b4a10c457c80a908261f3c45388cb095a18c2578c3b300be0f32256c29b0dfa2b8479c87031e5d103e0458fa9011638dc58e80cd1ea2022c28b85a108622be420980a90f9e229c46586310dfa12b47cf840f07e23732256c5170aa6155c04f83b3095a10bc0d586230396162c552865d15e12be621e8f3694970284525489b9136234c42d4af58a2e1552546c6f30ec129f6385863094eb31fc63987731905276e76c848b1f7d203e57c880e82171d4c147866a81173d44045810a864b0de4192474f8db2055427d410b88763db2045cb1d1ea210f421f843101161694085874f1ce205fc4dc80c9104526e629181cb013e05e42c58aa514f9208e41181930316382a411ce1f030e3ba23a7c8231ed2064c713410b82fe145c2ab85550d7e1d3c56289b916021ce431187570dde16140a184a313b60274217803102f6074416e837d0215276e6fb818d1cb526e635f829b013e19be58083a50e721a5c3118757085e02fc33783871366279414e89da8e9f145c73a874f0192389a3a7c09f02fe061c0c68eef1d62072c83d408b81163d4421f8e7082171a5c31186050cdd022e58e80c91ea210fc3a78e7301161d3c0858b1d14ea3d9c14d8431151a0e9439e8f7d070a1c1c65e47e1873e0b64302408b8fc206dc58e85a10e9e042c7a8843f086239cc0e781cb1dda022c7be838513721bf41898b2c81173bb40458719064a0c4c65647e18e9e042c2188a5b05360e943f08f7c9373145c4dc4a258946154a3a7c10b163a3d4421f874f15ea289453ac1cb14e92bd62098df7145239b2512c431019a2894546c5a9151928962098a251b6e28a46bd4a8d8ea2162c2918a7583622ed2512c29b074a1cf45128a531c520e1465e4a258e0a1c2c7b5474f82162c747a8843f086228943a78a751b0a1684205846c94eb0a6c03f80d88e9f06dc2d0841303961d3c53a86311196229c3e780cd015235ea53ac4310dfa1c1404580cd1b811d3e20984110e9e18c452988c314ea382a3a7c09f0a2e10c437e808b0e9d28962d08517087e10c42098a5b144a37dc6c88e76944b104c0668a251af636446e04a25813e0a6c1d2874f14a638a43f0c38519711d3e21886fd0e0a38a444387e11e91042e58e8f5102161d3c21f843d10463dec0db84131cea389c7b481cb0e163bbc54686308e9f3d4421e843f1cea3d4458e810b019210f421f8e8b0b42145c21e81cb1ef610f44dc86fd0e9d26e62a989b90aad042e58e8f51087a10fc085882381923a2a085cf51087a3ff40858f51087a1d3c21e870b1ed1042e58e8f510216032421e843f1d15042e7a8843d087e39d47a8843d02163ff23f0c3f1081d042e7a8843d02161d3e72b84131449042e7a8843d1c4e2c740668f51087a36fc2188b1d0b42145c37e85530aae1c142c58f51087a00e405487cf0f96229c47688230fc23dfc04f85170eaa1d3c25181ab1d62042c153826915e1042e242833b15ea042a6ccc385067d22f647a88bc904b212c4124d918e0a2892598c0171661306e23b869c91c3167c47048e391c61a3a596c41116592ce602a8197166b03b40954b31804a081a3fec8af0ff92cb619f8165204e2112594c43d08663d7a592c43b1fc52c7658e8f508117022c0e58a5a963b10cc7ad4ae18ea22b8258cc7570d392c462358d2696171504582c89710e9231646288ff10e92b863d387a3060e0e7c0e7828f0b1610a4335408b813e296c0e78ae08113022c0008088910f0ecc5828552881f011420785570aa605fc2428886960b12ac24d8ae496031d4423684d10b092bf647687e08fdf1fbc57cc8fd10a9222e47a888a95e3030c0118af095eb0394578c32302f929c63a88a7095db16b42ab4ae595ba10ba570c5170b461d442a9858508ee128456e842f07721a7419086fa95bb188c310869c94cf027c5334ad1802e00941054ac98766014c20483cc958b145c52d8add0b152ab6018842e9553051c0924aa58eb6162a551c7510cd52a7e35a873e953b1bbc1914a9587721a72548c5950a852a3620888c3119623f445387ef0f9e058c00180aa95130b040944a81a0ba230a53ec6f50645211e46988468fa3212c3e84a79901e23f440f489791fe225a53ac8fd0fde0c4c0b24a4f88b6293a538c5a70b1529a628b858a94cf030c531c06d01c5296e28b87510b46162a52cc45b01c1295605080ed0e81294e01c8a42949f0a6c0714a4b81da148c0bb4a478072029a521c41314550f7660883dd183528fe01c8086947704941a481288fe7234c3f94a378e361c9c34e4a3380e60ff41f34a2f807228ae50e80a694531c2c0c98a258c6240840544a2193e6227250ed0210c6128664538822942b01144434a138052006c0564a0d80ba12b41e54a09842e40024f9c8a71195163602f83ce8b13163420f858893df1084214858693d7) (ReplayFast.packedGroup 6 0x1f8c3e6510f837a2392881d1031db1443622181bd016d442e0fd8034a213048c3638124a20f029c882c87f0785440e3ea87c9014d440630f90ff8c3a1a7287ec63d085e43ee37e85030a8943e6073818112e143de103820b0bbe0b3a87ac02f01ca081c15a8108a1e70f6413485f10cd13f1e30c81df1f8d43c630c8a470fa221c2096c12d03e143be4dc869d0c3e10ba876c619106543ae30c8836a1d30ecc21750e7897a120a867c443219d43960778482a1c700bc10550e18bc22bc2869c23521a608426cdcd9b059d437e1ec882f1db104b615a8127825a006c09350dd948e2c0451f50d78bbe176486b50db8a4a1a72256c72f0e3a26e4256869ca1b3079443085c70be20f6286bc9b90aae155438e8996a1ab0ddc54e494b8302252a820d04121a72c0452350d1831e122c50a50cf837a02ca866d0292171371602f85e11b89432e4518570a19340ac76c50c78e5218e2474c7cf0f8e1ed481488e8a18b002c05a50c387fa178475f5031a06240f2860c48b078142fe85c90bd8faa1f2405450bb8f8e02aa37ac05f0bc20f421bdc37b0dea1d9245ac5d5116a21a285cc26d1db142de3c8873aa16b111413d8904906322fc41850b1894e0f427e4c4451f9142ae2e4863aa153143c43887f702c5429e30f861d2143125c252869ca13f217c84ec7d10149426643088548ffb1ff448b8748a12f1afc39d506ba0d6423a058c00b0161424e3a88584a11f039c0c28162864b1be41924141827a050401a5087a05202ca83dc0591b8941be381867f0c6918a63148544a0d71fbc780506983be098a823c8550a1620ca822c455208940ce207902f8d86179a806c7030cfe18c2804c4c107c53f6e1368fd90faa02d27ecc8110c2609b441b801304c53a2e74583c291ff09b482388fe9fa30fc41e04fcb84c6205c4384fc980c6412245dc8b311753f1e13d82629f5b14144384fa188a601e413480c29f0f078c01a41658a16059224ec49d0d393e160c7804101553e0e02e83d09e9710642a14f398bb6178c34e4f0189160f1a77ec6b70b76179a77cc7bb0d1d3b9e813850b02c600444194ee581ce059a639c0ed02ed2be601c80a4954b143c4724a5b80c602ca48fc45107c9241603180b49207114c03c80c291ff184c136826491fb162c47ac6f506f60c8a476c2731db100260de8971001202ca129c60d04e6195a05cc00b0171092e125825305c523ae03187c7205202d2474c0b50016098a473c03918e51ece02287b291cb010448f48e388662be2038c3ab00e1042e22c810a91bf115455148cf88aa2a92457c181212d220e227906e87830eac1e043c587560f121e3c3ab078d0efe1d583be87870eac1e143db875a0f6a1ecc3ad07b10f5e1d683d690a7115452d484390a6210a3f6c8530fd921ae47a886a8fbf23d43ef484b91ea220a40bc84b102d200e42588028fef212c3fb47dd90961f7241bc8ff106d005647f80148a2b22bc28a488f915e223a442c8af11091fe645787f8916b237c45a486791be219a459c90511c503a648280e8914f241448148a1920a22ca41ec9051079212645388488f6323b43d8486591da2192419c8fd10651eb647e87ac912723f4467486f91fa2282347c8eb0d1d21b6474868e90d72394347486991ce1a3a28ac8930a29106e436841a906f21ac20d483590de106a419c86908350b5641b82d4906320d416a47df90660b523d7c83105a903a63ef80e8802b1ebc00a47b18f6200523d6c7ad00293b6621f902e9d7f014c1e649e78766279a4eac36b13a916361d9858c8e8302843a04179814205e20bac0a102e905ee050817a82fb02840be43eb876a0faa1f1c3b507c53ae604f900c8187027c0614b6785e62d9a0bbc0a102ed120e1db8482815b027405643e9876a0fa21f2c3b507c9171e1dc85c687930ecc1e443d187660f421e7c3b3079d0f361d983cc941b0ecc506412f8ece04ba75bc3b320d5234e2428554914b234c452491f8302039c48f80aa9d2717fc1164e8b90ae1f02735c451085d26e628d89b89c730ed41fd8a0c9337113c4cd4e0f883e15526e7c2832101235645388d49b8b0ecc24f83d09b3f1d1432b43cb80a60ecc24f84090795366e02d820a9b2301ac1d687c10faa218c0428087016602d41eb813306d208546394071808a17443d9406f80de01c41714c858c1a195a639ca3f010a22e617a88b8965b421c11e4b29918e18ba592c3ef008a2c9423147c590961f12592c8750f92029257cc3f308c52b861d9849f00be0f2a337c70b0a8508460328a3e811719bc7d1808b08661a047d04209842200741044a9f838a0b8a4dcc5190d3919be337808b13722c947e289b9886610d43408fd0907338740c38ee68fe30b5442988388fc31e9c54f87a88cdf022c57c85a70cdd1cfe47f87f08cdf19bc3a889b9053610c45708b29039e02fc335866d0c42188c39f86b50fc21ea2594c431137219bc14d8ae10ea2162c21485210cd6199439f828d0d26181258ec02f025126e604589b915f32be42198b2c9373145c045829b0862168c337875114b62b844dc8585036e072c05f86fd0e4a1c641928c7308662ca458e4c7381163d2c3408f52965b3d7433f8fe8965305fc2aa847715b92c767738313165a0a846424af995f23f1c3418fda95f319fc3408fca93731d4452d80bf0cd519be0458b290cde)) (q (ReplayFast.packedGroup 6 0x2e9464b83391949328694f8cbd19420cb4658529fa53e329419a8c98a53f0cc419d8c96a53b00fc745929aa5170474945529b87ea00fc0425299808a029a94bc43901694a564398462a527174471d4009a04e40a42218008a5231f2443a8462a237011488d528f8bf60faa946c7f30f9a02aa945c6c705a138be71785d11ca9486e36f921b0e1e4a264538910a50f243c4555285887202da941c43908c54a062318049247d2d765da8bb10c562ee25abcb5d16b218ac5ab527f8d4e461a93ec8f311b549ee3db8900a4f3011449983c0a4ef10cc2315275807a49ce0318086a4e3016c09147b387561eca937c0e7030649b6886926ba04a25c28d7c05b235e0492934c44b08d9499e3068437106549963408464a10f018c84387c68aeb06dc2598574a4c70d0419f82e70579498633a8630a4bf06dc2c3525d831e3e1492dd0590a8149662629012a4af141421a8836a4ab134c1f2525380d60f62928c4c1212502c613682a71042207c408902901624632927d0570a8d287650e80aaa49b01ac1eb508f8a16423a925c89b0a8949263fb889ea48f226c2a05245934a1192921c61304cd490603283d6a47f27141e0523d831248ee02280a48c530eac022848b031e02943e387cb0f9a20cc42c90570c520f1a91cc017246f067c05652358806026c27083e4a467085c120523183b6081a917c6a30d9948b61148602a45715e483b468b82660bac0a487e70fd2420c54c84b70d160aea55ec52302f1088e01a822305c50e3655e838c8dd71bac376842ea2d701748b5436b86d61d1a914c017004a083a913c26f04c948961f78460a4470eac1fa87b2a4431b9c18c521f8d5614f4387521d86920e8a90dc6df0e8d486679f87031e89485e7ba8f790e063d9290ac76f07170d841c55213869e2742908c131241f040c0a4520d882621dc231520b8d02238a904c43908c6474c05a52078c3618f2548c505152146c60de850f236202ca596c7cb0f92216482a8b2d0785481628b920388aa10ba900c9b90e3a154a8ffc043014d1a36230823102661a3280ac751202947f68e188e2a3f7182c31e51f987021d928fbc483095547362d691cca3eb22ec2fa468d8b26166434651f384f61f5476c51f189064402445c833118618c2346c68511b622f444585f50d1a12da8f7c42123db27bc2c283810ebd07860f0821904c543fe87f820a965b01943e08863010a021c1ec82f5165947ae30d8638a3d322ec504503980ca141481c5179a2f231ca450c23d114217528f3c52d07814796214863aa3c714742aa48a19142201a8f0c4290aa9477e2d19092a3bb01540d280ac895f12542509100893b12bc24e51db8a46065c639509388aa424a8ecd0870f7d462e40887c90c2620dc0538503000a462c0bd415f90221f2430988370152029c0af800504cd475e82b853ea1ff077400a44ab8c8218ec37590fe8937187c30e84ab09361a728ead08710e5474e3ee887c9007200c46651d18f8a21f2074c01501d21eba8e7c7510b1147363948552a3972a740be51c98bc20f448e3d0a70c7547160ef81f4a387219443b51c188ae161a8dfc9a5014d46f62858836a153039c85451bb8082029a8dcd029103d46de005918c95cb0ed457251b58a46076247fc43f11fd46ce30d866aa3631f744384a4b8396292a8d7c0eb05c546b61e1885d10be20043e281f50016021a8d5c5c90dfa18fa8cfc60d233e459a8d4c0350226083a40dc3631035469e21e90eaa34b1f140435099a1320f0a8d1c5bb0d394686290851f22e9467e4f98834a33b012c2e883c6a337184c419519980d610fc0595197898a0f92554c03f07822aa404250398a12141c01f83f107ae0214099903895531214554503987820f0c1eb83d9091216dc81c48e18a2e069447051958c2620da8c9c7510cc945ae253916a95cb1144572519184e602da8c7c26d231b184c131518b8622099a890c17b224205da8c4c073076a100c4415049888a41228c3c2ed0d9d461613d8ed8a3070b84149480f901e0f0a8c0c5c107d545fe4378894a2fb155c2aa86bf0dd61a728bdc5170982167c1f5865b0b0945e61bc817aa183012486051778a4e14948bac5d70bba1a728b9c7d5137640da8b8cfc720463b628b7c65511aa1f6a865c73f219545b624f916b87f6103a8b4c2250b8607a28b3c5d1206d45962cf8552a2c718342818832a06f183481b515580a60ecc75f840f0bae429c8aa90a0a2c3055c0a882e2a2bf1af42f3515d888220ca8adc3bd15054566146828f05c5455e0e681cf05c54556293842ea2a7066c8a8c0ed02f5453e217817b0dee0c8a8a6c5170aa5452e0ff8034a2930c64347c8430d1d451e16b81d4a28b078c17151438b5a154a544c155151145061ec83db087612da533c28f14cd44fe30c8262a27b01d403b82e2953f072454f45118a22144c247888510d944ee880842e965b085c5968a08a273017489bc4a7081d44d6012820ca2672b74822513182aa053c171512fa04602da88ac3b522294236027908ca25b014404d824f01bd44ae03e82e2a25303b402784a302a60492893c4bb09054496059902ba0560292891c61b208b0284822512186f22a7288fc5e1209544760318084a237441405251198b2a14fa816c26d03be40b207dc1df03e203ec3d8511780ae02b288ac61b1cd5444e43f8f00a223) (q (ReplayFast.packedGroup 6 0x4fd6210863ca7e7186413353f1a04a05a29f7d3ef08c5366e6cd8208a7df27141e15129833644a29f6c13903b14fae17d83a6a7d319d432a53e78a0a15c29f2c82b0ae54f8e3d887d6a7c31b142f2496d92da19929bcc05126f14f7e0769333006940162dd9004a7bb100c846531f80b64c7a889c04522263e129edc59908c9234e97c88d3247528561d58a14a7b301640564a55833629529ebc3fd1d7d4f562038ebea7a7146c8ba529b80ca4a6a9e8c43307e64bba8b2c51722c94f3e28e81a10ab14f36282925ca797112497853c9a2c2026a9e3c44707c94f16479883ea787113c21753c187de414a8dbc873205221d4408826d236e4c629dfc7ff10254ef60888034a77710d42c98460a773066c5544a95876e2a529dbc19701da2aa29dac03d276708d499353b1880a3ada0fac083001607d29d7c5c9206d4eb603c8882a7570eb4282843b10654ea633486670702188c9d3c57d0ec142c602e90b0a587150421a905725854e9602983fd081d0c9642a885f10b240a43e28877016a021c14f846282e705cc19253a3846a018c01e902d010d49361f8924ca743016424f840ea73f110c059539d80aa02b2816c7bf20521f04408902ca34b469442f539b8a0a4572336c44f08aa1802333c66d0842199a9ccd381150a49fa97fc59324ce225497f539781da05d27c3c3b500fa3e1a9cac4c30b0d3cc632e8663085d3b8677081bd1e614e4e371870e8d631ac415d539181420274562c82315894e3e2b28828a71b1b1c08e89caa6ab04649aa538b8d464e2617b86cea70f0be495246d385ee1b4a9b0c36726c1096e03f825a930f10b4211809f130e0a529c2c1db06a54c6e0ef931a909f1edc413438987121a9c42753838d421b3a9c0c6a705714dfe17d937d8d820b329bdc11903554de6127820aa6af02849ab43198dc60c629bbc76f26eb1b7c3a4518786ee0ca21c7c785071d213e4279186a10f421c57c5373820649729b8d05d204e09941308419001e059a9b7c6cf0e1e4db645388f0a25f11148978fc6a66b111499a536ba3a6443298dc0a7203b40740fb491b8a164c6c48d80a8a6d31cb42ab53678dce1d229b2c2fd0d8a080416853638b92446a9b0c6e70ace1d22034c06700d21f7a1c6c37307450bbe177838d04794d7e18082cea6bb0c0435d82cca1e710fc8794341830e0c4c0558341108f211c3e6535b8e5618f29acc7c301054d5e1bb8320a6ab028404e81aaa6a71cd431e5351801a02d28dcd1b9054d4d3e15282ef054d4d360d49116a697077c81e533b8e4a4cea9a4c7330d394d1e28b8449268d0aa611a82a8a68f16842c55345898a17fc17153419f9209cc9a05295a0524a52953c443254d4d0e98c9341a3720a9299fc69d15ba0ee4902433f870a0cfa913c619244d4cf61848254a6771c6434e532780ca0fcc993533985c20952993d32711c50b2e17f82caa62701e443d931311aa10643295009889e402299ad33501694b4e26092d2960b2c142a150af920a085403180b3007202140988369215d4cde2138034a3b347640424417882e1f1a99ac7db11aa195a999c0250bd20f9a998c65511af205c46b532f888e1004996c07307cd4cae2dd8600a65310e40318463264f4744043532590ea119220bd02921690cfe383833e882b1054008841726420c4c3fa93238f6a099a990c3130316059a98fc2c3040d292e0cc8a4aa63b09240f18206a63706240b15059a0b202a298cc26d01694c5e2ef85d90d394c569228f84a627114c43d887311aa21bc2b9856f036e12cc06183eb04d217c432c53118b2610d4232530f85da0af2986c70b0c1a2872985c2170b6e17da984c45900f217ec1f35307886e19cc2324aad8142149c18f8aaca5e710fc9795305886e118a30bc60d0c2e22d2981c9130e9143ce035902910c243cc05a5301841608240f282c50d39106e3098313083620d43f987b502ce003c92150558096415442e87b513e617440ef8613209e490c31982b506221bf41ab52ff8a0a19ba97ec6810c261194462862ea5f700fc1fa83c0a5f301141e052f787f20f2297ac5b70c2222ec80052f390c240a4035924d016612cc92f41e183c24002978c5ab08d94bbe03283d891a705fc46952ed87824bae44d853ea13b150c44fd09d113d4ba607a8482a5cf16a42364883876a0fec44152e580f24b8e1da8882872f0e5c15952e18e56190292dd25b01514b7e28b91cc9037206c133520f85d6483a895c07b2255478e0cf91e2a5bb0b8412e52db80121f1a96cc4470892133296bcfe507de3f4a96ac18d1e694b4e28b844f0b0942be17a90aea5a3061c00452cf80b20f42964c3ff25914b3603283f101090076017801d02512c7602d8b1d041d4b2e1f6911aa593130427b52c7818e3952247c46f091d4b161b992baa58721e423052c186e6075416d83a2935326a40524e6b876a39aa95fc0630872296c3e9929aa57b01e422983e4a5770c141d152b9877a3efa556caad02f54ade1fd83c8a56b0fd42305135802e44d2959c4370cf6118a958ca8505794abe47786cea55b016c094802f04194aae21f924ca55310e423052a7837a296a952c6a50d9d4a8e2a686bf0e6d4a862be83810ec532960d480ac99333ce402f83d09747329464c8ba3065a2e9a64ccca5065e0ccc64c529f80c64764043528d81ce01049468166994b) (ReplayFast.packedGroup 6 0x424c3a885ff0a46147c29085891dd61a740db81cd0fde1b5417181551d591b269598f770d02118c21a8079013e4852298cdbb1eea022c43a887b10e6286446a88bb0d925254364803f10ae0f0c2e585cf25f61a041d585309df33d948608eac8a6320444dd9085232a14c477c8f688d93215c97d89bb0d0250e42098435007e0f0c2e48485210a3d947b690c11d5a5264364543990ae4bec34089bb075642148ca85311ec922ee6dd8f75011622eca1c9495886e3ddaa1ccdbb1eea022c45d887510ae4bec43d88d5143221cc340803f10ae0f0c2e585cf102226ec1d58ef91eed22ee9a6887510ae4bec24280790d02027c45d8435242b45ec7b648bb93760eac8ca90850a061bf42a985ad1e661c147bc408b8116482c7a8408b90ea21ec43989bb1022215c50c88d5295a022c26188bb007e0f0c2e585cf242a4bea45dc4c3007e21d442b83c30b924bec2428f6911764304a4c8eb0811752b401f887510ae0f0c2e492fb090a26ec34083ab0c865254a1c8f4d2932184c842808b0a6220daa56c03f10ea215c1e185cb0b9e4bec43d88d5143220444dd88730d020eac9a6808b295a3be445d52158d020eac77c48bb807e21d442b83c30b96173c97d887310c226ec3408f551e6e4854993924125de18c42378a090e0222eaa56c6432959525601f887510ae0f0c3099494a95b00fc43a885707863d4490a949482ab055425484faa95703bc89354a9845e4c9a3a7c1e50b8d1b2603c86fd08b213040e783eb251e17fc3a7900d0e163eac76085a7212601d428f852105c61a7416086d90d911d3e7d28ed10e0a01d47f982e30b4e1d3a8bdc3b522f548560329214a94f11cc45d54a58b2636e2a51c07909820faaa50c70b293f1834318549d8eae1beaa4cc0572931526e13782a6a2f745ec90246618cc20faaa4cc1a3058604ac017820e81fb03f43d65151832e454290ac433007e21d4439887710ae21843e192fb07864bbc92080870d5e085c23792f4a41b1a049064ef98c1a09bc91388330c620a9c9a786570dc60cc42388ef92429525e16092aca92b172c2e7803f0d020eac9058433264e21d443989bb10ae20dc430863125f611c437091e925dd524ea2880e2a9231abc801d00320022b544584b298c1a19d4594548f8cea3f9aa46d46510b9522e2859266a3070b7c8c15489a0ba4632a43c69b0bc952162e88f12a90720448c6548195721b3a594c04b0ba22ca2a3fcab9048151f6128824905c551ee0cc817aa8f3072c7104379827a0de2a3bc1a70aa951d623988bb03c151ce3099068a41b414c02585d110b2483459454718a16062c20d546f8ce63e62a36c67b1ff951ae1898f32a8af1864a2b415788a601b420183e70bfe0f94262805102ae026c1289013153e519a7d0c1b71f4151a60178206839f073ca33c28f120551964f98613206a1ed440091c5053e41a2401c8030c6507d640087c303e9516614781cf1d71299e3098a66a33f0eac8cf4a818b3e145c0d4855494cf2a04a2c415782ae458454f8a6695032a04834546393e618caa30c83d0f5d517e3a28d38a8bb03b40cb8124a4e303b40cc9270a8b714740bc54098a465022a2cc5d10c5d515e1378654a8ab0dcc1cf437986f205bc0ea4de19f8a0fc46f0544da89a388aa29c3f51b7551460628e22a89f454c2aa8733137151360628dbb07ea3d6a8a9c5570ab612844dc4ee98a3a454a747c18d1d4d22be4578e8f031e3ba2747c8af1d1d452e102914aa1c7006c8714a53849a0b0410448238146208c529544b83263d62a24c1b5281206c2a23c1cb1d72008c0be5445885218f2a21d4430326063c75054439e5e063475452478916491c8604d8d830e06346c6487f815621fc1e04da58a1614146d247efa1821fbc8474feb886e10d47f554418b2616646f6543f808a50f68df8462a87737042cc8db6a8733a948608f4c898710dc2198f54828b15f42c184fa80eb01d40e684c301d6053c0a254178e6a505c9a954378b2616647b954359eca063c756543387de3d4289fc1df227d4b8e9718de8a86318e42148552a85f10f49204aa388ae0a2c30d8aa2a85b10d4a15c50f10652c761618b1d0412051c1178088a2bb141430c915ca853093415f54278a86151c20883bd08c1509609e813924e1508e1f78462a8430fbc93b541f890a496aa0ec5b108d9506e076819900b60b0c09554198a4e436aa0bc4290aad5056214863ea82721d4988487d902e21f2a08d2450149503e25e869ca81b007c0198206a817115c06142bf857e0822a04c0ed02f9501e36282cca80b1a4434b85eaa807050c171435986a605ac1ac54018e5642221c6c2fb0719367e2208d9ea7ff1af42f549c5878627149dd53fd8dfa19028d8c443236141ae024906aa25f09ec897491b8312246a94ec3f5253948d60399234a21f143c887528d83024a32908c2eb242123fe03588fea2f7113c8bd42538cea094a926c43f24994e661769398a643142c99053838efa4e0a20ac01308294b262d292c8a43b0bec90e50d187564342780c0491e0117e610c85f8a7030bb49c0531d80a24c729bbc36126ed494e21f9252a6cf0d9c9b3530f8d4e4c3a973c44925cd4a3e228928ea4430d9c91051278a3e449a594cb2907854fee22b81cf06fe030a9bfc34b26fd4fe602c840ea5170bfc94552138d82484a9fbc6b712a5))))) (q (q (q (ReplayFast.packedGroup 6 0x155a25fc4bf0905441e02292c91ce24ee488380d7288153b60c48008a88351047ad8045014e1f2443a888d1eca4eeca618f50a8833d6c93c8485009e10e444689c10b2250c4397872902a63d4403984030136254c28053b9808a441c73892c91b76291c3e39029277150fe223943e9bcf11242d094f29bc751046f185971bcd059e0b3800f04cd539e32087310955227e0228193113e53823f6c7ed029153863838a90a9934d7428041c7838e0b8a9a2c4290ab13a2621b8e88911b011405387cb10b20f0c3e488750f8e21848149279268a22349545427a05221844464a3f8c3228fa9fec26920d14d8e0bf9362a7bb16ac70792f095eb168457a53b9a09642d47bb538f9ece062477651f7a3ca47da446c2ef11194b262868f74a49f4ff4a1352238b2211821d0c3a11b6d4836134822f0565400633b93048a1b01c406b807101961432635c24f100f01cc9ee450d9eb601c403f804507560a6ca6481eb00a2093c05387b324f2535c73887c70fa2173c2e58f770c2653c421c94e1205221847bc8871138209a413a850308e21644296888d1eca3d4422890011eda14344598403246a201c478823f0d9a31aa800c4510ea2161433584c7085a5432596c5f12419223692992ab23323b6410c9001111a4e3a18ac3750cd50a161428314963b035c7ad4aa9833231ca51fc04529cd0c5614482e280e301c46dd42ef9db2192c9294071a446033c02280a700e2488c17787cb10b20c5477c8341888e0ffc97842ef808a029c03882ef062b0a6c0228e71165a3d42177d4c92446011405387cb0f8649e424287b30b922c7402d80f90f9a415c42c87cf1092172c2e7807108b60a6c7998e7129da018c51f924f056a0bbc77580ed27722aa47b2817f090e1c2c18a87671522076c9648f6c85df029c3e390270f9e21243da818702c24dc418983410376085419e870505dd4ee607693b8a99301c4789543f87fe11b2911cf5b1b76540ca87950b008a029c3e587c30f8e409c3e787b5053650fca649279090a488c2e48f771ea2373c48195111d5a544c126820905f60acaa89c1b7153e455c7758aa51ed9373e03c82470bfe373aa88c1b7013e016c5298b1d1e66058477580ed1f0e2a7aa87c0a301b5543645d887eaa0750fc13495031ce20a2c7bb550ba90a488a0b0c18702c154260768a8882c30c4c921800f02c1541e1cd82b2965b53b4596550582720562a81c045087223ac05355018a5210baa1fc673287d53fe37e887ea9df1c14a7754fd8cfa46fa463c5d1118d3f5e6f983f11fad53ee38194eea9f3216c3f1810ca96b1b144e5526380e60fa2823c6990e6d236e82390c08f7b1664a5a43158c26287434388db0f7a498c18a886aa9ef1834338862c892312447684e8f9d1e3e8aa7acfab031a3b728ecc06323b12cb60228b2ca9e7145c97954f18cfa4d12a77c671293d2cb621f8b2ca9db239c52351078b92441a9a2c4392879239e22280630f8e1f2c81487c3016602d447380848db311443d587a70db21d4c89583e5268a0f9aa75c60d0ce618c2a74c60d0ce618baa73c44529cb09ec474c8e9014d538ea0c817ca9c310e4862c0a70f9e1f1c3da9029218a463291fd23f08c5537e54e88f50f4d4c360c9930ca9bb0a243a9866691cf04c41b4827d11cd532602294c8a6e30c4c0c393712175265e2508996a9b716bc934487f808a154c2ab848502fe21faa6cc51d0342155a938c2c324e128962d58a24a29b16848a650f5803643d2a6bc673086e50f2096c00b0259525ea4b82e2a9ab0c4c9b854478a46511aa69c1871e6914462858510a9a30fc410840fd81fa0212544c05b151150ae21d942a8117022c7ad54cf953e240aa66c8d528ad532e1dc81e50069473e2d391cea983143441954b7899a13daa32c51d02f9022e792808b28a71a047ba54338d7a17b2943c749250e166a045d4c10116514aa16c437296d055e1f783f51bb1022e0458f7502ae011405387cf1e265214a324157a9820fb4a19845300da0f9c2f8808b008a3dd405387c910ea1f3c46a87c701460eac8c48f6d086a11940ab8f770c1a499c2b0865282af46247b68157285a3baaa19d433298150fe21b943ea99310cc59654c786620a9aa60c08b2982028c07154c585f60b8aa60cf252982022c0228f750d02029c3e4887508c610d4a61d1891ed93fee21a8ffaa9833c9404580451eea1a0405387c910ea49dc7a854bf83023aba8dfd1bf24ed41ae285906aa97b1bf484254bb8626489aa5cc4a9059204a2924d4b12492423aa5bc60d0ca928865108634a96b430444d94b0a96712cc0db93e6a85b184ca1654b18a16122c0c28540a95f0b0409354ad8e1618d2a55c26f0c32077c7e544678b32119a30bc3131749185630a8616a937465443a5495883e4e349098552a9274e3416786c10ab55136285841a8117022c7ad48c78786231c31954398c1a4e6a99fc3851ec129e681e8a7929354ab6306843d10651d8e1ba8762a49f02140438147045e4ab290ac4992955022ea28944d0116524a436c59308be495c43a45158a2a21b2045c08b1e494836134866691771c64392933e8d93493c42d45318dee0c9a0e7c55309a61e8a0aac5ff07d5022e0458f75241a3c4a045cf751b76022c29892b31eee1b243408463086a119c03c859108a63d947b68599039e13047bc83eb251e) (ReplayFast.packedGroup 6 0x94e2228252ab531764ad45573819255ca8bcc0ed22f155b6359956ca89b1494a264eb5808a3ad29c1c2f72705364621f8d90a5eb173c97a514f8142453a989c441262546a602d91a8a2fb10a48be55b98de210baadbc40515c156d63e3923aab6716c493453598f9247fa244c489200549b6073818524d9407e11a803923fe407c3e5800b26b156c629181cb14e1475621c806323aa4ad286fc06b0ea21154335866504d217c486f542d8ce650b29f4c60d08824fa2956c3ad25594b961ff92e4911b0fbc44655af808a0fbc8df55ad807a08d404355ab8786226c2a155a983ca559e2fd9566ab4f1fec0e15275846a49d2ad2c46323a24472ad1c96d05215686332896d1519567e205941ca4c3183493050c984e64322acec3f121e544de02e9136ab370fb48685191888a46429d0c4052741566620292f0a0b7063c82d8f84ab2f1af44ee85ecab2b564483e8d77ab2235daac9d59520fa5644ac955958ee21de43b58d3a9aef1e146bb55918f161dd4ac855938ee21da469b55918f0235d265dc7710ef232ea84fc045213e0f1a89bc405226d563e1da809d033e14742d5944d085e48e48be85c107cd56360de908f204a466218fc527063d562e0cf93d895db1ca457640fd807603f2ac4c0531d7e103c36185bd0bcd561e2dd90a0a18b09b4862558588aa19a2ac1d44915794f0e29180a1076a4f0a8aac0a122a9560602283ab0a165602a3bc5a128ed4a0e3ea886310ea4a0aac0c8330f8e4da2abfc01700fa41941e648e78f8e40a47e488e6a5070bbc941557d8c1a19d453e41cf8b46145c8498751097622ec0e7557b8396162aabcc51f0a4210a422a8751240e18ec3328723234555de3959206aaeb16a493446618afe1982ab9c0c7011555c633d843708c955be0ce9116a81701b4a0545c3844a170c3024f4b81521f3c3e689f320ae3d2c319556d85d6040c15e51e98b6e47a2ab4d3f50cd535aeab4956d1a5e1de46b5556d8eee1e3c69e556b99761e3c67555698f161e243b88d32aacf18742e3525589d24952a41d4830fa9559633e8faaaac750d4711457b8af615dc217539f8e52481a9b4c189014929c622a8a70827f11fc09f80f6902f16b49b447f780c64e7a0b3c7f7102e059a8fed1fd27a155861ba836f0df5462e3e48439014e02a4003817f2315057e3e480a7000e057aaafc07908a60f9a0b1c73f02c555762f89456a27f408c89f555ba56619ec43a943d10225566002903c920b10e4482555781962c72aaac61b2409554e065808aaaa3164c9e6554f88b6037aaa6c0af01bd1d963b287a294c7298c75c554b88b6038a533c26d14cd552620c8544aa8f129c9fc554587de2c720fbc1df008e07daaa1c2b71935550602c916caa7f0fd458e553d8516116430d8668935301044d4553b824a0bfc0955535a3fe53a681094e8aa670034933552b87ea1432123c07908a6091c126952aa8f7172424283ce863f03b418f947aaa57455ca9953df88a60fec03c805d076a027c9ef54938b82180aa26c4bd292501c60638070931b26347b25083832e2636799944d1dd501c606580711b751f9e898801c8c8b1784858407180e203e47ad86451c45192e3258bb28c8b00e41f98065087a0eb44c680a7287a1f1c3e587c910c21f0c43a93d1285e0214230864502660bd4419814908e6157c3f39083096d426684c924084bf097c99585e90415545e07681b0a9af107c2ac47b183be1ec2038c0c700e1524e07a9516a5370bfca49407180e23d6a8f6c4210b3e12ec8f6407180e2388a8e0c52303964702038d4d72a560fbc065807107de10f47ba8ead2536434495a90011eca1644a818f78a53721d443b87c910ae1f0c57c92fb02024a6aa6bd4d71c45151e37e8546a9af032c6dd83f3007254d4a6b8f74aa6b54d47a191c980be4722a9cc729286154de2d68729286212bc31c55359e2654ac7ad8e2307e600f421e80a7287a1f3c3e387b510c24f44325913ea7a7127c2d68729239a50c428c93d2aa670ab4061553191e648baa8fc31103962af23d8c0e706261ec4409951eaa5f12cc8fb552d81da51eaa95c0cb1b7553de38194f6aa530bdc11e4f059e0a0c4c7d4552781da462a865c8c329d1252e28790cb129554960c39523808602aa454c7f711514cc630c9331227d54864ef81ef13f1547e0ef93f283ef0adc0fb4e019d6a38040238e2c9d6b010c0208eb4a03b063415b901d0155547646294e8aa370ee4213863d27fe18ea407c04b101e44faa8cc5931c413a5621b84351ca1260e34a8982938f271c0c381931d29505e02288572a15069e0d39416a9b3128c8e64ef98f96216477c54d38bd61b14361801ca6931cd4a6c47218e424d22a20c1ef1315368692280a69b2751046c74d8d9b1a36840c08d92a5ab10641334eeda9a63bb28dad1b502f5379e96a8eae91a7379c2d087c710aa234aa8bc4950905476622291d8aa2b145c4cd5513849a091c1714f359e6a064c7b351078a3a24d62518934963b2c7488392c8a7730d140be52c99d5a43447b24b1da7722c749648e712772011421c80a724f2270444687cb090a164442c83c30b9250c43948f511ef24624a88c5971ed9543622d80daa78f01cc20093c6aa170f0c2e48640aa071ca49b154f3988207bc64d522588664892a78c223044e0b8aa20c18d1b5d4d8e320944526c6)) (q (ReplayFast.packedGroup 6 0x3b8e0c38ee2a28b13c494d41e383c6082a776ceed1c4933169c682cd0856028404e84f102fe155456242cd859a02740508b91059a4d544ab4ac1842a54a417b86a5158131ce0388db2980b111430694e483af075c325cec11c6e063c7d242cd82de4e3416686c10d8a192c165811b02320f3c6398ee923ba2e4460248298ada20a2639c2cd0d8a4e3432582cb02360f3c08c81110d8205bc3208f13180a2f049cb817b258a0dcc8da842520e257fc06380cf02e6557c0ab8cc518e63cd466595930e165742639ce2f1c75301632089c797522ec45dc8bab176a18ac95c464b859a1b14164864a8e83063c762464b8c9605bc17f899902b2438c9bc80d1138e558c0ba8ab88c9705bc17f899902b2438c9bc80d1138e1d045c88ab8872b3ea4ab28fa2859b4e344e8839505fe30149ee82cf141a05bc77482cd03d60a6c63984f309b616b495d837506e20ac48ee8b9101b6192c95e815698e74e344e8839505fe30149ee82cf141a05bc088811b059a383c8f08c7302ae3e1ca3283b5055e477433580db266601e410f4c739dd247745c88ba8980b0bfc0a982ce8bd3498c1f284510bd12e467118eeb030e3cca1cac39517212fd65c48ba1176e2fbe10a8c7297c32ff4600877118092f76600878917e92e4617f89d1059a445c5c84bc19e663bac0c58f6497230bfc95d816f059e27449629397228a2ae677586171e65192e5ee8b9117822f7c5f082150ee22ae21cac2ff059a0e54a8982ff059e044408d89d1059a41c40f18f872c02192c0658077043e033c1d9815712d5192e17f82cf02a605bc17f82cf022227448da96010c9641c255ccbdf17221b4c55c95288c972744157864b0f421e5c27085890e2b2e047b6464b85fe0b34167876713a20a6c5f785b1176e2ed45d48baf12b22e245d0871502e6192a0abc1571e85580617f82cd20e2078c1ca82cf0222046c4e8816f2c02082caff91172c0557fe06580d12bfd580e06d8ac500ee05ec2129338ac03035406791452bff211c56251f18c7a51148f851b586e646d2afdc4830df61a72a32c37529894de6962907103c64de211dc2f7290208eaa04c371045253128dac84703a145161b99397158931d608c8158970f279c0ac4b83823206d24e3c1b528ca06aa0ebc9c703ae37ec0c58e0283af060c0eb49c7831a271a491c76918e9211e8da817482e708940b9416f85fe0dbc0b7884705990de629e853b157505ce115821e82df0dbc49182ff25762e1c5c18173153a23d4171816f004e01bc03b914506f131cea9486a118e545162d387a309c216142248befa22e036a0b7cbef12460bfc1b7832305c60e7c5c38b83064205bc34882cf02363e1ca8986f70d2e23d48a2821f045a1074335860098e72ae43664bf78b4e1e8a5f7c2ff06de0c8c1718691059e0e7ca8986f70d2e2a748a28923044e366c10f8bed876618f42f24b87908e27425c1d5fb06de2e0c63983209707107c212940897032e045c18bed0ada2fda5c1c5670aca2fba5c0cb831702158c5c355fd80ee087aafdc2ff06de0b3c423c69106450cf619e8847015157e6385819109162fa2afbcbaf177214dc5d553bd89be0f9c266537985fe0b3c0ac86c526f10de61b7914503b20de41cf8077019600d402d8158a673452ca03421f82364ef210dc21f04350c261848999012a4ce2afac6e7121e09bc1b550af8f961f0c3e39029215d57ce28285932bb5432ea4590caabe3188c21755ef8e062a42af6c3e307ca16ec115869d20ca149c3118e6aabd70fcc4d4525fa05220cc059850324bd57a625984292125234e28b88d2abcf2c7471b5105807e441452355e5887246dc93255e380264632af0c43910aa2164814886110ee4664955856508c1086e10d80348d6316fc01a4333866603fc35855df8de21d72991c61326454ff69fe866aabbb145c39492df0aae12140bf8a14abb7122c92e55d98b2a4972aebc3ef0a19414604f845920a15756394855a94db01ec53641f993d60e040e981d9151a04f40bd4083807a020a0f9c1f9000a07caae9cf131f2208d46f255d18ba23edaae7c5bf03d1573634d86970a5154061898ee2986f52147ba48c78096231a614cc351852193461b4ee1806607a434d86970b8a540209cc1390afa075248acee11cc91a1e32687470d0e237646e8914a84f07bc7894ddb87aa376a9cec1a327395026190832301da149c8a7513b8766468489d4b25942a446c59287c9284e21d491248fd8a46502455488fcab97186c22a90e8a1f319ac33282290c09409687c9025254d57260c789a89153423c45493e6aa3b547498355c7885243caae2c44908d9564622692f08c5314142218628a84f509c3e3527d894245926b6c28f1d7133969b4818925b51c5622e86d324fa1a1a388c7110d121c5266ec2fd05c5308e1b981d8909b1e44497438b85ce21341c54c178ef235b24fdc44d08d9108620f84210df527665e4829f17fd250e353894324fd26c64fd89b1053e276260acc1519ba305c2b68cee982b339460a8563184533962b2856719c941f6a8d907d2b2234e2ae1c3b30bae43baae0c67b264d40fe01e8235207d56fe02983fd00e6026aadecdcd2b7708d47895593a90a3e7aa8dc7432b2552e61d9951aa8570eb4a15548f8d02523aa37c05b297151b6340946c9bc31a04a37415782ae37828d3c3ad234d) (q (ReplayFast.packedGroup 6 0x1a7c03f829b07225314037824b04260f94068929b1e864b5c2e88c4715b233c2047c09106960d243a584e7115a4d141a182ff12ee023c4e8c15305a11a6e1dc94c500de079c01a408f8d2e0ee434d80512602023c2158558915b1d2c17f815923ba16ac45680e292ef26e4afd48ad81220d2c1a4874b09ce535c17f815906863ba48ee85ab0b3e33141c880db055e030c03b94c48e9702441a4834b05fe156c08e815901220d241a5855b2516014408e84950e9610ac212851d0a3603dc04793008e9702441a4834b0aad023e028808f22151d2602680ac8d130dcca624687a5121d222f4c0df011a030a1eec3dd1dd5166e0de924887bb0f747b243f7827e03dc23d84f687bb0624711435b86b606240c28e0886b739340c08ed4867b063c7c2911102190b36048834b0c81024617f82cd01220b741cf43378dbe159c1b6928682bb0d940ae421f866e4e4a0b7c97713ee00d2048c5e901224dec5e0914506e60d6c7c19465059a05bc9c682ff043e4df40f583f70e960f74344833d0b361d9c4568b7b13a22e146018bf90ace080434349d1a71a22b43448b7b067a1a945bf8beb17ca4d8410089131726237647986d2915b2f8c3528bf28e971e741d243dd859a087c1fb8ab10bd202449bd8bc1228a0dcc1ad8f8328ca05bc1ee859b0ece1d2c5c0815301c6036426f89fa8e970bfc9be81eb02a61b34477890f04ba27645de8bd517a219343a548678c9a0daa2cdc2cd07490fde3cf83a487bb2f042f4809126f62eda19ec6a30d5e2f9a10fc5e901224dec5e08f8328ca0b3419e8ba1043e0e943b38bb917762ed432689d50c562374342421f867a2f042f4809126f60b34a328f8317422ee45dd821f176e1da45da89d52a62244a10fd35d05fe1aec167895712b22e841ee8b8903f6087c047825c867b17a4048937b17823e0ca3282cd02de0cf47c4859b26ba2ec410083f71741166e7c4938d05fe2ec4a03820117722eac5dd8ba517422edc5c486ab0ed257d44779388867b17a4048937b17822ec417f940704022f042f4809126f645141b99465059a0e0c15a83a50b361e8427085891702393c78183130679166e16683a503d62f042f4809126f63e0c5d08bb90ece2fd41fbcb8907bb0a7c5da42cb8d4a1aac6004241921e4d9a048d14506e60d6c7c19465059a4e345c1852b171a484c4e8811918ea0e9434a869f0d761b14165807f0ece07ac2d6916513325254048809709ee13349de83d30be20f745e38241188e323c6338cf0848309041fb88ad0b350fde4338cd717923322120c6cd11de23dc487880b10ce2f4c1fb83bd179e310c17b821504812f3e5e793751a192f4e36688f71016310417b8241042a32221eecbc718221b3447b886707ba2f4c2b38cf49823307c2b38d0297a70f4c1ee856719b62f2466643dd87a630441ee83f6979f342c6878bc9877a0fda5e3cc8d188a33ac673821505ee51fc9c5409180e60244a5b4b8d9706477476f481d85ee4a92343cb8518062f1c5fd8b9b26c2193410a829f12261a1c40e880908b602bc11f807f01c1276636688ef11ee243c405936717922e7c4ec82152a512dee5bd8bd517a6159c3a4891311e648bc3698bcf04022e325c1ceef0bd2046c5c180aca3c3022c0704eef8bd22e0c76fd1170595319e10a86cd05ee51fa5c1c119035d17a68a2837302de17a4214817902fa274408c86c50596266487145e9a28a0dcc7c182cd02de4e3476f921313a2046463a86c5059617a47778b8313323bbc06280d321c618fc0be852318cd33562c98f1e87bb304c60c83bd07b9319e7928c671ce23d947ba870b04da3252633cfa3258a3cba2f4c2cd1f063b7c63a811905962744362938d13ce0e9490984db09e216b42d88639170633544cc8f431e6601441058ad10bd23d948f089db25ae319a8f0c70b189933560628f431e4a478414f8cd504da39742458e84a3c3323c64483bd19153bbe28e85529ddb0ef47a14edf9f0605bc8a2837302f2107c0ba82ff272e0b3c36286bb271a03d429382cb193214742818ab1157a2f04a3282cd0cd618e41d287a30b623d0c7b28f331eea0eacafc8ecd1db64bfc76b4bc1a28a0dcc7c182cd02de0bfc0bf8edf074a1e7c5e0939702ea05e455e82cf0046107c214851d0d8a16c406186391e664ae47b24bc1859a3b7c1d285ad17813b7e0bf914506e63e0ca3282cd02de4e341d29355272e4de4562855b23c2383c394866b1dda5394ab28eef27ba3b7aab2c1871c2a4f7471354e59f123cdc9eec67504de32429bcd35523ba05bc8a2837302fe4d549cb8bc0a6ab0b341d2946515620bfc16786bb0f454b169628e64a573064474f8e5b1d5e3a9c95c8eaaa58b3e247d38fa92573164caf2514585fe0b341cf4f83859a0bfc1b8839e998b0dcc0ea422786e2089ca62415580fa11440aa4bff97c21df43b48bfe97fb1dfc5fe4bdd8efa2f7255cc3b507661032166ccc5059a05bc7c18ab8859b0b3404b8c7585fe31d27c1c0a1059a05bc9c682ff228a044408c8f82a537388caab8f42a28b0bfc166809702b13316166817f257233148a29562998b4a6c662817f059a05bc9c682ff02223e0e9cb817b236a107c21280cb153e137c0b98077019e4ce41f58f8308194ae694d817f059a05bc17f8097018e056408891b5272d4a6e16682ff1722025c5e091dd02b1) (ReplayFast.packedGroup 6 0x1b4c4948227138e095429e86cd09ce023c36282ff02b2136c08d8111058613b411181730cce310c6458cdb053e19347cc46d381220e6c047820104b21a1e047815326c90956048839309ce023c1a58255159a2b3c3438c6d26ca046c088821b29891a1e048832b0696139c3b389c704aa0d0c69187991abe1a1c47781e30da6357212ac09106860d2c658879904aa02441a58d0484ab1b344e3879901220e4c1cd876706560d9c37388af11de09543a38911107a48840ae815b01220d2c2d38cc5184109560f18091069619343248255103a346ca048d6e84ab023c048834b05fe280468b8c770402087404a8254940350248098c52915f1edc48788ae8d9b271c11387990ece139c0f1809106860d2c1958a010d9a23bc3db890f16fe14f46ba88af1a492dfe6ad8d210dce48849b3815d02b615746628c2c940335c429e8d568d9b0244273834b14021d9c3664a018d4a1a846ac49c781220d245da809106960d0c1a481e30ece1e645d28bb717722eec35086e306ce271c477890f0e8e27543248ba128122eca4e3c6cd176d24265db9383177122be048834b06560d9c373815d24424d9c3a3815b0aba33146148c352812192461946878dce1edc487815d24424d9c3438c2e8e8348849b3868782b61574662422781221d9c27381e3011e0d241a1834b0656089c9b285ad0d0e558c344470f8d56271a344cbb717562ee45d28b890d4a2d749c4468785fe089c3878090844f02449ce822689c3103c2f5422781220e6c0a985b101c5078e048808f03c6047408882c309c2046c27a834b0d8a47c420783a884470dc4113822289db0ecc1dc91f10bd9078e047809106920bfc8518205015a0bfc048808f214613d427684f309c2242438a83490696156c1a1832b0d12076c3b381e317562ebc5dc8bad174a2eec36f901b0ac61a1a0f1c1e306791c561ba8797074d1a26047936505fe428c10281590d121d0404884f509da13cc066890906920d2c0a382b524d21c523a0c44724691c562ad85c90e2a28045bf8b811c661d044574b8180923c0424594f896ff156c4bb8e029403156cab148af9c8237e44768e4a8e8317243ea88571e02392238ac5c92ac648ec3e387cb2052216438a8f011d3e396c75288ed1d611c567368f211ed223b47a646898122023c17f90a326ca13d427684f309c20564046890906920d2c2ad834301be2e1495e85d927ea51140ed83930f2e53142c28689017e05e405d87148d134204300861b2ad10cf63a08e1883c7081420740bb915e280470f40938de64132047c0bb023a4a2c04782ff133213540ac84e70126078c19e9465298a0dcc2c48b7e867b2e1c04880bb023a266494582ff02b2024c0f190e309ce1354242808f028e1a24a32834906860ad40ba858917260cf44578b811d552e4ea328589069228045c08e20970f024405d811d05fe1c3e0ac809317790b367ba8f130ba23d0a05dcbc1178e1c3c5c3811b079e024405d834906960b3471d8b9319a614f45d842cd970e046c04882c30e1e0f3c05d82cd179238b49498e3c97930b3405d8091170e0b0c7174bc78176023c70f8bc181222e1c08d8bbd869202b25c9cccb19b20ef46794a01940237f25c3c09105fe05640498b870176023c1a480ad1c92381c71d956309162eaa5c6c0d31c452d769b693928d0f0d9c34349c7843e487c36f8cb28d371aac29e86e305ee1da49b740bb8e1e023c048834905fe02ec5c380a32ac61a6a3a0c7411e7d1a6e5d48bb11dda2eaa05dc2cd01763dd2168c0950562096205dc70f02360f3c04882c302220b44051808f059a0d241a1834b0d360e6c1c880bb07ba271a05dc0a1272e54b442380c1084a148c29280bb019e00d42d99169277a13da34dc70f02360f3c04882c3011e0b341a4834b16ba2e3404882c70586044408d80a306920d0c17f81471e263e441ee95d1203e02849cb89871bca0dcc34d4b8d9e86011405387cb10b23c4c61b919d0a7a33ca5c2c0e32aa6037a19ec04106792e0e371815d24f6087a168c09112120b4438784f3014603644fd80e296ff30547b149098736076a168c6bb011e02441a4834306960bfc27984e102a60b44028809521c6078ca3294c506e60e4c0ba8589115e2e044bb8baf17722eec3b68fec8e1f13d40488909073613c404782cd05fe025c0ac82c316fe3c4c195834b068613c426f80f90e1e3fbc7f983ed2ba237941fd92cf080a00f47e68e4929fa3f7a5bfc09116f70d2c1a48976921302441a4834b121213c44bb490981220bfc04b8159058603e426f84f1011e0b341a1834b06561c3c12c95d3189231343158fee910b113c206470f99e6334c6558cf119ce337c37186a5091e1dfc387888512112766649940919ed26c621c95a492ef57dc4d8897719d926c629e853b19a1261ea96831f21b525de29c8cd8925324a44c389b0915b10b499b474b8856109401a408f812222b43a5834906860bfc047801b005e04442d6859f12ee27440bc80f70d2a0b444cc820a93a30dcc61180cb074d25de28e851901ed023e3a584db0e96023c1ba88ad05fe1e641d389770496519404981e313a1023e04888ad0e96139c1a5834929ae0bfc04785ad0b5625dc1d3837306e227624fbc04d194927660498ca50bd125de04882c505fe0b343a5834b0692139ca6b88ad13ce1aec27885ab1e26)))) (q (q (ReplayFast.packedGroup 6 0x12417f815905860474037815d03c6023c2e48349069604bc0b8823f12ee084e15a83a100724c6c787411b812201241a5834902ba0bfc0ac811d12ee046a0b8d4c500920bfc0ac8111011e1b140488349068654b44c38847084a16fcafe413ba7ea11b426f91f082370244037804905fe056408d8349027505362bf8a8c827702b470f408da78a1b42037c04902ba02441a4834b05fe156c08e8158809305740f1808f01220d241a1834b009201bc11682c3011a05c409d842b102e05344ab417184020b0c3b386c5065600c4212881705ee05ec05d82d112de26044c2896312aa0b2c40e853716b904ee116808f03fe08140468035012e0244024839305fe0d2c1a18349011e078c0ae839b00de08b416181ff04021b141fb80f502761a5c12a8171017e456455e876482e3037cad9829482770fdc07a839307361a7429381790276037c97381d882771a74293817901821e8c3788aac82133c8c66a8f2080df02441a487488093023c0488349045a0814056806f012208b404b82130586023c102815d06920d2c02484850ab6103c19e8dfd0916387a024c06f0426024411682c3011e05741a480491c4a435cab1404980de04ec06b80cb01220e441a1822d012e084c161808f0d0e05740f185c906920d2c0a382b51c3a184c6fe8e290cfa04240248e1915c2387c2cc87031ac904266fb843902e2042487a80e7108e382a0b8c67d0fca1f8c4f9885b10f218b41e384650a761dfc70c8e1f093e355a037c13b019602441c88343045a0bfc0fc82130586023c0ff868702ba0d241a5817100de16ec10a855b093e435c83c4281808a24cc1e3421583fe01bc05d884701ea0d8c12a81d90eae462499541718276035c065809107220d0c11682ff03f2023404b82130586023c10281ff0d0e05743628349069608540e891b503b205c407a918904aa0a0437d84d5268a4404207833d12ee3d9c7ac95d71e99085610a8363017603dc24a855a86c7516cab142558d8a468c037413b811a0bfc0fc8213012208b4161815d011e1b141a4834306960e9c1b98375042a04ec23d825501ed085610281ff02ea1d2c2ab80ba84270bfc048822d0586084c26a808f040a07fc343815d0d8a0d241a5808d042a1d2c17b895722950bde1db83b30aae12c2168c97512e6452a10ac34303f208140ff82c30d8a0d241a5847b01ee09541d380cb042a05e40ec918900de16ec34e82810eae097a11fc23f17e62f745f8423f847e30043c18bfa850310842c2421588f6147410a425586e6516c0bc82158962149c79c4213812208b40478205069202b417f8091045a0b0c0f5868702ba078c04786c506920d0c1a581f9012e023427b821306e60dd41c88957047604fc23f8abd02f2149c10a92d923464ef211dc20503fe1b1411d413b82ba078c048809709ee0234047820503fe1b141a1834b134e0854ae2813b0477452c456874b044d04ee27b847f287e04ea10ac08d01be17a4481940b083a133423f914a842707e403f8349074e531414d8213042a2fcc5f18b9515822f0a10ac349176e0d241a58215047e08ec5c4423f8f122ff2116c08f05fe054c851406fa98a01bc11642278df62a520aec08f02ba08041684223876618f42f6421fa68a4d4a10ac2cb0d422fa20b9c76b1805057611381e301220d241a1834b05fe05745db8bb9174a2e2417b81f917422ed4484817311dd07e61b882af074d05ce48789d506c608545dd892709b609545d6813516f10576048834b02e633f40b981e319f605cc0488343195a07e40b98c490dc61aac048832b043e057441f88f305ee1b4210fc0910656087c34d8cfe843f089c04882ff04aa30720fcc22709ce078c048834306560bfc6218cd7194e0bdc371821f19b61da40fc822302ba4884609815b03120dcc0e88e29018e0e9a111c8dd107d087e27380910686329c113832b05fe519426d82550426333c609836502ba04d4a3041f989ce02441a18ca703c6335c350821f11ba241a0b9c22709ce078c048834906860cac17f817303f2088c6218cd7194e4e0c350877d26da087a111c2ff01220cac1a1834903c6139c113817303f2023c355822306ea519426d83a704260a6c12a823f0efa124c9c182f711ee23c44058281114e08f410f81eb1952428c07c848e892730f45c18c06847f088ca3282130d56078c047809106860cac17f8c4b195e3384371846f183e057441f88431012212c435890b0b6a1c4c3138493214605640f5807f047d124e36280f90586124c1dd85ec84ab0dd42be89d10ec2331418f815884471aac0f1809106860cac1118caf1a061dac1b3921b0c9a19244ec42238efa1c3c483890111e61edc4879383189e30f436f874102ba301a0b9c4e703c602441a1834b189a340466c8cb105ee1a940b98d050ee222bc957417381220d2c2738cd903c6340435282f7140e281411382ff06ea519426d83a70426338c14d8ad90da201fc477815909e22b5408d811102e6332c1118cf90bf232520fcc52b0a7a310c66b8ca727061df437188ef0f6e243c0ae8c1306e60e9c3a08cdb0afa16cc06781f8844f1b4c11389c704aa14f4366879901220e4c3b384e703c60d0c19594c5042613b403f8c4319b6335c653938305ee1b7c350836711de23dc478890f1016229c3a382430cea1c32276c091072653141a587990736) (ReplayFast.packedGroup 6 0x1ba402d8057003624bc8fc837b0e561ca43ca94e303662e8c7cf87491c6d1d560498765110a10ba3a4c7290e561ba402d8057003647e41bd94e303ae446a32fc6e9040a016c02b801b0bb2178435e85c90e921d5439587290f2a197c8fc837b29c606cc5d1884c8cbf1d543c992690e921ba41028051040617642f086370d7a4c5c32f8bab02ad1d563a486e9040a014410185d90bc218dc35e8761262e2e4c32f47498dd2176431b86bd0eaa1d6c3a887488eab18dc00f80190dd201441018057002e1d546e1837506fe4fec98b82b30eca03723aac7550f2a1ca43958637003e00642bd805b00ae17842e4884d29be081402d8057036a2e8a426cf9f1f4a38dc8898ec08cbf1ba402d8057003607ac32f884d125e47e41bd87670e561ca43ca94e31769197e02d805100ae007c00c81eb17562eb45d887670e561ca43a987950f222ecc32f8a9d085e14945dac1b317692ece0f58bb31e6214940d9900f176b075c5ef8ba327322f2a5d9c2b30cd2116406e4bb18dd2005c3a4907507020dfc6b682b301b92eb600f8019089611b42178793151a0b74302896c97270dfc16e801f0032005c1f68b9309da2eac0ab860520852eae00c801708a20f9423e911497270fb416e875b0eca180c0ab84c707d11d26844801f00321d7c04992028ddb1bb43a446b1920e0f32303c3b90d61170630286070b821d6c22a866a970f0b743a986029707110c2828fda94434fe475b84850b9228842a2415d8cea0574139800120c12e062db886a8e731ba435a87910e711a26374834d0d112dfe751818d1c31192ea21864b1bfa064470f432f865e0ce468e4b7b9eb63dd44578e70848b52041224b7985f20c5c6c14b5d8a46115cabd42ab86e20aaa580c79d0c990aae15583a68487085c12148418a2e155a3fcd2910151065618c81950ff2210256cd12b07d52b5635c864c959b44f40614ac1820a04044924a9b9d46060470c4a7d92fe5152114c665045219aa53cc5e10c75290e30987cf0f8e1ed4af188328b87170c30283b90069261e34087030b32261a0cdc19b220d28467e48273088a45ba502c38514f1125639495370c7a51142ef9101092a4732500c26d218a184c002800104c6408c98c49d984da49b2455c04b2389090612088aa93ab014c2074825a6d64c42030c5930a0a10d41458459104a15cc0db80c300c20f648e193ba904b229441249d1952a26e482849c784de367a4dfc4391b41261e521893892ef358c6b287811a59255620185fb2659250e92291fe9273029c4d29264801b40a43068833001a41220c0c1811dd524ce8a9944f092a1c82494c0af1639245ea0b887492230b6c16b81d89217067c06481d28577041415d49098c6e10ba10fc735043d241e8d095ca8347068c88b490185f60c0c10648f3884e232c31e48eb85da250a46ec4f30135233638b87231529232e38f87311529231e2828703223122be3408439236e118a456c3f5007e46b244cc055032e02b2425c19d27b1210e31e863b0dfa1724ad546598e8a367c32c84190be215bc2599262907f122c1d58541112a226441988590c1642ac780483d8a4605da414c5930a0a4b0a412c8792775207613d91708fa7115442a95c70fa5046e306843904f623a400280010236463240bd0371186233481487d120920004053481381da462a407c2350e1920261f990d28fcb09ec89f9296864b018c21c803f07ea0c923f1c1bd254e143c9f847e1a4d64a9a0b1d2a7037a143c07381630fa91f4e1f7885510b24bcc43b859124491d96224851f085d1d2623e93168e83101487045f38b4657722e9c03f1d1649ca2b0c07d0bfe0f9a28ac52f24c1117e1f784370cf6012c1d5826f2696186499894ab101e204c3da88110be6174c42c887b11a20f0422f865708e214b42b086e50a291c4e03192730fa64122387c50520de1c0c2ca91d711911c3633a9340825f09cc34088c3119a27cc0978893104a21ec12982a70ef64c1a369c61314f91b4630d93528d9b556405346ab8e3e1a7219bc5370eda0cda34dc79121111a263cf854d212d1a1e352882912721b3a326c3070db518b61ba8a8c8bf355b454d920e8bd30d3c4cf438d86920e32184c3090b6b07ac9cc453d8ada0db44149375111e245a29dc6bb26bd052e099814a897304cc2378103097228440a544edabbe24bc31e449b886e19dc9ed4493a22e178437a849b0aa218fa247c12502520b0c0d8447f87e22c7223dc3f125dd108630c843d10e10f1e0678b1c8727183422288708723077c2e8861320a6231c827885d066a4c8a1b2c27b06c7010c474433d8e063d2a17bc44911950b463a887e0859717248654255aa36565469f422d9f8e408c85a421591d6291a109c52f2559078e1ff955e827700e409d80a682e3291c810903682bb09cc222934282772c04a68412f886e230c44988cd104a40a41398253209202dc153934f06c254cc2b580690dca4c0a08ed035137e4c6208dd023252d04461b48131124d02460318439014e42bc86e408f8bba44ea037c5991e79012617f80910696023c362815d0092056408e8111058601bc9ce80e3226e0ea409d80e280df04bc08d82b101220e4402482ff02b20b0c08e806f03c6023c2e4834906860d2c19582150d12084c0508170842b024402482ff02b204740ae8b7a825f046c15880910722)) (q (ReplayFast.packedGroup 6 0x2cec3bd8b0297eb1e1c3b78b0697d7109c31e4be98702370a5f3cf2b070a3c6a50fd3f7143d2c2616c906c93930ee41da8b09070e27225f2c6e915292f8e29b897497bf0ecc1da80990819287e1dc83b30066007c91886b70bd5286e9fb8206942f285c50d877d143d2f761d98f4297932f245978b270eea2a2a5eac03907e6291c3e48d9080df01bc79f4bd3884e1094183956107452f0e5e18b2b164e1e045454bd197a22bfc581877d15f52f465e88b2b0f122cca5e8c7830efe2c9a5e7c59113592f2e50589ff0ee2280a5e4cbc90ef21e2c59b4bc9952e1dc45474bc7810225225e1cbc315261df45474bc38f161e145994bc18f162bfa5dec04504da440a5dac43f14010aae18182aa97671d5c336496b92ea11ac4b54bb18cf650f2177d02910c20bba5d6c6c104192eae513833514a12e4e8ad8a7696bf279419689de96a3278419a8a06964b0a5450b49d98cf6508a402c111100a08f24adc3ef087e2c9491d48e789164a02442c6bd0bc9213622b809f0a4257c218bc13305f20c5c367475b85b6256a3aac67d0cee3e723a4c49f256d1bb6050851d22291b2630d844b0cd5197e01f83f51389124647691d3256510c60398203880644b20d9c7592365055e16c82cf263900de01b872b0cbe055c02d85e10b9206cc1018ed11f4a06343a44203836600dc395865f02ae016c2f085c904063b1424892ca840706cc32f85e12b363d0a0d9c0370e2e1cac0ab805b00ae007c00c85e10c6e1bf42e48e491c0e38ec71b93170916064431685051c9e1d9421840378cbe0fb40ab805b00ae00dc2f086fd036639247038e3b1cb2122c3768e4f0d9210c20d9c15700b6015cab1865f07da178402d81570eaa014400f80190c6e1bf42e4911b1f6e3b147e18f8503661f341019057085e1bac54893170a3e3eea3aac65f07da055c02d8051003e00dc00c85e10c6e1bf42e48de51bae36746f983c3031e122c42d86ed20ae37a487e8449086106ce2f0865f07da00dc0f586fd1d0202943e688e720ae3f0454881b31f751d261f6911b1f6d1bb6282859525d91b2600f80190c6e1d52218c5e100a2197c2068017089e130421883ea8cdb08a457486648cbf19b432f815700b6015c00f80370032178431b86fd0b921bb43a486c91c8a1d563b284490dd64c5a364c5910eaa3b347d9818f09161b2478047558b22112421795630a0642723a4c6ed0cbe055c2d28fde8ddb197c0ab805b00ae00dc2f086fd0b923d942c886ed0e923eec7628505031e42723a4c59122263b5c282956321391bb67248e071c76393c282848b25d63c0232fc15700b6014402b85e10dfa172433687490cbe1bb47248e071c76393c24585052ac618b2376c6ed08da111c3aa8fb71f9a0fc488247559e86444c4ec91048e93571472286ed9fbe3b348898fb28cdb055c02d805100ae17842e48e230cbe3d0c1fa95632235197e6f28d7f1bae444c6ce41b3836618dc21884550cc918b69258f0089ef005c00d84bd0906107c1f24431803e00642ec86370cda10bc37583e98a3e4c5a1f0c521262d055e38e801b0bb2055c98b837b932e449a0abc1570eaa1bb438e85d90c6e1af41f4837b08620f8427b4431803e00643a4437b87d2055c3aa837b0dda1c7439487350366016c0288057006e17642f086370b921814316932b045210c4225875b110a21321f4c1570eaa1bb438e87290e6a06cc00f80190bb2178431b85c90cbe0fa45a8842f0a324c5a5a8cf4300b6014402b8037109a446c10294f4909b35fc721884d096613de4cb84f6910b2c7406e475b9c763eec7d98f9f1bae3f0c762875b1f5d0fa6376871d002e0fa232fc6ed0e3a005c31683e987d212f498b462d8bc23d0c02881570eaa1ca40d98fd7040b18b432f8cef0ee233aa0abc75506f61bb438e87290366081402d805100ae007c01b8019003617642f081eb0c6e1af42e490ad0c9a0c3486b89b9262e265c27c817f085e449c25e84311e8622140ab844b1ea20fc46bf8df31b1237a46f8909f00d61d148928b5f194606fc2fc49d99b3a0fc4764488596a232d464d8cc71982330c081878f1db9213621890988eab16ac1bd805100ae036a1bdc01f003218dc1bd842f0bb21af44dc437b8e3a17644cb84530dda564422b871d0e521cd42f0805102ae107c218805b00ae00dc00d85c9262e120c259884d0eaa3eac7e1837b1db921367218d7f213238ea3aac15708621d547dd8faf1f663e7c6eb8ec50eb7165c0c695ea8eab0f0c42c88770862446c0bf8e8f2446383a376c051003e00642ec85e10c6e1af437682030e9326e421746ed8d7a18dc00c801f00ae01442ec89b9085e11a406d465f8eee1e24681462d99f633fc3b98ce886f7063488d4203889a114c20641b38cbe0fb4374820500b6014402b801f006e006400b85d90bc218dc35e85c9262e1d541bd8749083e140c376852508f206cc546862d137227ac1c0837f1ada1cec1a8805b02fe080c15983ed00a217843ad884d110a361c6ca8dd51b46371c4ec8dd2910b3a047dd8ec5204a3bea426c0570bc238ea3adc05b00a2015c00f8037003218dc2e4911b0eb60f0c42a885b2052415c87e848b1af237d470292a71bf51d6e02b8e4883671cac39487950366403c5d18fa71e56075c88d8e351c1a37fc421906b091615946674749885e39ac225840c86f7) (q (ReplayFast.packedGroup 6 0xb9e5f6822305722f0c198832b273207ac21383b30c7a0ea209cc223057227944ff8bed05ce088c15c833102720cac5e18309140649fc47d87bb071d0c265f6822305720cc45e1829b05460c245014095812a4cf2184c32b11d603e408189b30612248209cc32b17862cac5998a9311d603e4081894902720a6c151830913a504e61768a9306560ad41c4835f13560d6409c433193d22fb411182b916760cc454986ad065a23d4535433185722cec15a83310d5b0ed435685b11f451ab61f78f2c858b081c1d442b98f321a42111ca0713ea27fc5018bed0d5a2f444f4927f11e22a64176845d183e0cac15c8f790f561074236822314de0b12111c1eb084e0ee46498222983f10742368bed183e3e8a649c6c30a012fb64ef8aff8d8a297e21383b917d914de29b848b15fe23ac51a4a5794ae0ef452f4c3597ca1afc35e8a0e978302b45c24a6f8562109c04a8a6e961f1e6c8564aab8d7a2f92537c0e10c7a022a507cacb15560ef4587498f8d821a72433c6e706ce0ee41da88670e8e324c50746878dd21ad485b435d86c20d7453742f39406282c4f6898f13e20bcc34345518242154253fcbc114fe2a3c3c48a8a96432c8461a8a7e9927190c3249007150d323e1dc83b7146e1a74646c42500621bbc38c817b1589308e61187770ee22bfa611cc2315f5322e35f8be48aa30ecc1db8551096132263b88789160d18061dc83b50b86180263bcc771f1e523c7f24c77a8da30a66f08f9695bf15742b18c2915bd314e29788328d4f1a9c62942c5884e18f416245c3884e007c0168027083a00c41da82290b8619925d5c9df2732280a542ca41164e2b1c1769381150a4a920b7c033003e009c018816f0c5625f2198c8f506622eaa18bcb2715c625045208317158d31b616d92dc862f040c18b4c5385da4ac493f4c29876e0ed40a184cc98271094018945502f9301e17c86ce8ca30be41788a8e86d719441b54b3b954e0ba454946b985d21ae459d4a23940e304c4ff433b8aca2bba198c33b0662288a5face1f0e16385a34cc5190d31011e023901c97a710a48f749db86ea276a590c59118a51ee601f92cc8eab1a0c3aa42bb8d660aea3b2c3b70ec90bae17587b888430eb4210433385d60cca46ec38311b92c5e3bc8d769603145ca3b4adb808a0f0a4aac45112a92b5617c8d828e2b0c1c38a4abf8b3e5452557c05528b9275635a8b00880f101c4ea456188a21582174c6fd05d129ce20890388fff0ffcac740fb8ffe03ea50dc43f21bd272630692f48d331a648f648f38812455246ed51b2b2916fe2df94d28d230ba4503438787720ed41c344b982f602ea174cf79180e27242728a73060e1ae45ee82e917a60e8c1ba8a950d6e13bc55942e9939213bc17443d5aa4226ca174c9c909ca29cc35c8bdd076a1a4425c8ccd15662b4c52693f7125a136427989d716462bbc4a682e907a91a464e484e514e62f741ba88f30d22304490e8a1b0bda27e2348ca731392237432686910b4a41da46eca7313920c1c38a82b111ba29cc18389c909ca2f74013841d076a07e406d80c325424ea449689f993da2fd44fc48dd803e009c46e4aa198da2aea4e4c9c91ef129ce5538f7914e629fc3c18a8a94e72c5c55384e514ee29cc5ee4a83837a3baa4e4c9f50f0627fa35ccf790e861ae44e48c28943f0bec1b783430745276e213842506de089a4e4c7710ed62cca49bcbdd076a136427784f315d62abc4a483bd05d62c4c9fb892d13a60f5459044b989ca32221eac08107aa12e235cc9370d7213d427784e91292137458181db159e2bac52485630266040c175901911231fb444846b9943e24dc35c8aae926f287c54187431ef21db449b8af309ca32242798a1f147213bc272801f006204a42728abf1276040c55083b509b22b6c4ed89c907aa3b224edc01f004e08bc04d90b2926f3de43b68a1f084e10941d9801f00622b5427a84ef09d224dc0ed8abb0aa628d409481031da21c0c31f89da95ab3de43b68a8318ee322c56a8aba991713944f64c89884e109400f803109e61aec54a86fb06de0d0c90e81250a7531de5ee8bf5877a27a2541c743154e2f747bc8bf509ca29dc539ca1f09de2a0c1de8a7298832b3c1de8b12962f2f0c7bc4aa798ee287c5538bdd1ef22c4c62084ef155e0ef42728ace8d73076c5898bdd0066007c1de8acf0d72254c1068c00954f3de46208c7709ca287c7bc878517ba319c5534ab395662c5c1de8ad2954f13bc5534c779ef20e0c5e14139870204e263ac381274d31b61de8af298cf2c341de8ac695832b0451680ff12612fd65fa8a9715261db453f4c53986a2a5c3bb8a8a98971ad45f24c4198822cac3c78b0298831e143c38afa9807300c258488b8c26222a61ec3b907664f82619c3b9076630ca61acc350f1e1de45834a1b8066007c50d820e978330f45e08afa987b1e3c3c68b26986b2cbc3bd8afa8bdb0ee41d985ec98671adc2f245ed8d6e17b2617c3b907661792616c6b50dd21cda614cb27165e1da45954c238ee62c9a5d6c033003e1af45d64c2193ea1e245014c1f91ea2d4218ac3710629304e31589f89823007c0564c07940e280c3be89fe9807007c018812309ce04aa600c9d31626509c52442c587720ecc019801f07521794162820697fb0dc414982d9074d2fe635f84b0978f2f1c5574bf597ea) (ReplayFast.packedGroup 6 0x1a24122834505ce0ae455c8099044607bc1f686a326ba0f540bf879305790b9e3778818857b0ed47c08fa91f46554c73c895b115e38ac0688f88848b09140f7834d0572026415891e1119a0e92122c1ef069a091414d83a5119a0ee41d982bd110a00cc00f820b1e2509160f7834d02961a24019801f048a0e943ce88cd05ce0af41cf82fb040e3c4a122c2b907660ed44b18244857b07ac351937f07a909161da82b907661eec15c83ed07664a6c06d41ef82961a242128031048a0af41a281ef18220e6c8908959191a2b143928a9483df07bc00f8bc085cf0d1421283b7083a0ed416f83730b16133419d8f92857b091435a801f015a323c4ac424582961a2415c8425003e00c47bc83590d6a2a5427484f5015a15540928567131225d43bb897c83df052c34481ef119a090e7bc89d5164107be0a5868906b223347bc414b857213bc0a541d787da0ecc1da929b0819052e15c8689029607bc01884f1003e138c0928ab1015a10945e48f7904860b9c377871902f6075c4ac4243829600c40f782b909e2007c271812515621a245e482231ef107be0a586c1057213c4344855103de1d9c3cf879b04862a5c53b8a8f12562a2c9c388ef121e219c52886ef05cd090e0a5834f0d8207bc3cd88cd0ece154415c83b3076a135c2d3840d00661b0434482b907720ecc00f80992aa61794105937d12220bca0f7c14b0a9e0ae43448425083a3de42d984ef09ae163c1c68bc882970ae41d983b5081a0ae404c807f05d6153c2788689003e00c427784e309ae04a40a5879f069a0e9406881b48297052c5138a4d145a29144db892516ce1dd43528c0711ee0c5c300880b0546090c51e414b861e00c400f8129057a23bc47888f9153242540a5832d0d66040c4a68945125624743ba82ed1ef223ac4a0893b054607bc122432d95a624c453b89c3156e0d843288133124e085c3008ac28297052c4a68945125624743ba930f03de3de4475893a829719440a589f0857b0ee41d9838b0d660cb43288103065e1fa454c82bd03d64ffc1ea432d929a2514196892a87172b2c480927e865f0cbc547892b14f60bb40a5432f96ce0cbc0a5894d065a2512197caef15ce0cb63ba927e85d70ae427886890f4a23ec19786ef09c625bc4af896712321acc19682eb153223c427789810a9a49fa197c8fb104a0ae41d9801f00620ed409184e315820cbc1c58f790e361c640eb892112c7034420649219d223e240c58eba87170ae43d2868912410cbe15c8031003e048c2718ac11d4e0ae4018801f0246138c56088fb0dde20943d28689065e1a0c3408f790e361c5c38c8e991f52062c769432f95822cbc5208a8b065e2b1c359838b124313bc5e4490195a62b2c3ba8a7691f70ae41d983b5152a1af420682b9013220ea475c6bd07720ecc019801f0bca17ac39590f69077007c019820d841a0d7a412c42500620ee41db8825146e4482412c7a50d123de4212803102f61bbc5e488198d6a2a523d2c7a511961e7c1d282b1281a52e23d2c2b907da0ecc00f83b5015a2e14158940d0d460f543d287bb819610323d2cb85163a384a3c9cb5f13c11ab661089fe8d470ee41d99432865b0ce41968962865f0cbc54546898dd20b9c15c8bdf152a2eb4555835e8adb27a45c98c670ef22aca2b3c427083a02ec556864a8a7b067405643838546279209cc6a30ada159c3b383830272109c1dc83b30066007c1db83b50d5a1e943d1863d15fe17941d49079040e1a24181839f05be0dcc1b785a716a213345268a31145a264c29e8a488d5b159c1c183b907661af446685e48d47159c21386a3119a18f2351c1390706159c35182c5987a0b12351c3b907660ac444287a4858b0ecc019801f058915b62b383830ada0cac21383b30c7a297c1d486898d8a07ac3b38baa8adb159c1c183b907661af439585e48acf04e45e58f788a9b26244c0877512cd12c6139804522050e0e15c89f9027210741c1846d0a9a16bc35c438f87e236ea1c1c2b913f204e420e846d07060e2620e941d05710e0e1d9801f076e00c47bc86b917921afc15a84b109ce0d3441d435f87aa3c4a1accc23166e3224597434594fe1ea47bc433b868a2c1c19d89ae868b0d144d0856313390d162b3856d15ad0cc6139882486130d1405642b9876a27a47a883ef1eb5088e1dc83b7146d04e64f4813904460cc415c8c4105d21e645c983b5084e18e41848aa686630cc415cc223083a11b409c84270c7227a41da82b88663088c09c83311ef20ba459d8b3316260dd43518359074e07e414d82b1142e274c2738bc710310d6659d82e90066007c18182fb12023002198c9e90272088c2138639076a0c262d882b994464b5a111c139084e1ba415c8793044618ec951422385721e4c7bc8223027227a4633878b141d0ae61118383027227a41dc83b7083a11b453f8f790572322c51b8c67154211747d1832d11ea295a15cc6e905ce04e44f48a39077a322c51642238dd20b9c09c89e9186a088c51c8a27077a28b4184879505723de2184c6bf0dd20b9c1d983b70a9a1a2460142e787720edc4c742b994821e2451a42238dd204e44f48c8b18ce2e4c1ba87951ef21e24550922b04450ad6213863b0e79088e15a84fd257640ec19582b107aa262a09ccaab07720edc5f682b504460ae4198813905ce2b2c361909106a5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x175492087b9116e04cc17a87ec862f10cc1f9942127de48fc8fe887310ee1abc2db821710c21f0c2ea9003285e1ee44588133139d0c268e893ba8603064c33741318cfa119a00ac063087200f499489b108c64824118823710ea21cc4dd8811205202cc09883690f5e077c30992430c6218bc37186a90b9a22cc1d7801508ea465217dc1b70396423c77542f38a02091427f427580c610e4439887720521f0c05a80b324e6447413c8275026222e2178c50b1dd50bb600f91170dea1784249809d00be186cae5884d0c7255e485085e903ca083a175c45b00e23d42174c0cb18e636fa173c01f01da017401a42c5a0663afa15ec1bd0886062489242b98572302c612829f18550ae615c8c090542303215cc29d0546309a14cc0a10a4e2b92122c6c3183508ae9e3932f27aa101c80284d52b7d043630686751421041e0868003020d089600f8225045600d2120c01f151a56e43b0422787e640fa111c51524cd087624283c8841b1014ad941ef87fa4af20ebc581151905be22383f907ca55fc1f1414b87fe4af209cc8112695012609584eb024500ce306812f0c5d00c61a981ae803f007c5ee4027886648948e183d8803f109c00f80270c7200c200fc0490066009c00f8b3b0f5616c45ef84270c7a0b12024c027003e2cec36a8a5e8067009c00f83891675007e00f802707720ecc0198beb20f100ce01384270c723dd40138a22803f052c013801f05620b14018ca231ee900b61ba83070f2e0e8a00fc01f029600b41ba839f05f60c0c1d9940d07520d7a00fc14b005a0dd40138425065600c40f7830504460ba43b387970f320e6c09c8553012e053c0248227003e0964ae989b2803f109c019801f083a07ac1038a8505c60e1c10e820c806300b41ba8027084a007c018816f0f320ba456781d71492287c90e817b0ab202b405d898483af1e641748027126e009c1d983b502722ccc26b846b09e22bac2068949026601fc0818b7882df0cac0a5802d004e075c3b3879702de0d241138241140d087610e866884830d243cb8a030ece0cac4ef83b324fe23c454c88a727021c440f583a91445089e111853713d9088e0138a0682df009c0b78223159e261429c8b0282df00b40a581d70f2e1d9c01384250aa60ecc0b78acf130a2ccc1138c3d075229240f581050d4d089e01389851626558c7f79117290905be016814b03ae1e5c3b38027084a154c1138981048205bc7f7424186560ecc61e83a90b6a257a113c027084a154c00f80ad2ac5088e1bc8be312dd08367c88ff10cea3fba0ebc0270d21052e0138bea805b009c21386b9005a1e8409c81d70c7a052a0ebc3b3076a11ac20680d103ad052e01680270d721e8409c846b07660ed420695530c02170c278876718ee2c9c5958b25165e2b1c4a08b1b0dbe0dac4869386805b1074016846d057100b61d983b5005a052c04b840c8297009c016814b0f461ae20a5c0270d721b541f68027157202640a5820d060e109c21289db073e2fac5c28227003e0c22106c027084e00cc00f80d1019618f4619820f14460f5458e8e308297109c21286bb152a1bec1a1814b0a7500b601384250d72109c3d1802d08161b545f58c2f041a0d0c113420d804e1ae41cd8033003e0a6441d41ef803e00c451d402d804e1ae43d184f5004e10942a983ed0d721e8c183802d029606d40d780d518260dbc1cf414b860e00cc00f803102521aec5f5935d185e276c1cf82b11b3500b601386b90f460c1c2138033003e00c4092853b005a0dcc1cf82b101aa18f4619820f07aa0f1c5118e30805b00c400f8125029600b44b7414b860e10942a986b90c9603541cf86d513b500b64a8896b13120cdc4c240278066007c0a5802d004e04e423581ef041a1b045f2834526fe082c106814b004e04e423586c117ca0d14111840b04890836013814b0272088c01681ef081600cc00f8241041a09161dc83b705620c0c4b08a37073d09060a58027027211ac1a28be5048200b40a5822303de009c09c840b0066007c39382450533083c12c42458296009c09c846b068a0fb406a80cf2bce23d43c94241805a07bc41d42238296009c09c846b0d5a3de20f7c3b907662212013c9d518960b9c016814b084e007c013841d076a07bc7bc8b2108d613cc27284d913d215b449693f70bda199404d81eb0482088c4de892b151629ec54380810c92376a111c77906ba25045718b1b04462732120ca9715de25344eb8b2306ba088e04082f10266085c440923283df088c17386b5005a052c22d841d0e7209143b3879b08da30bc27484dd09ea282c2e18601053207bc52e8abb15e62b5c57b83670dce11bc35786491702244c3a341ef884a10742c28241067607bc15ac6491eed09067fb864914c209042ce429995f629945868ac712822b8c58d86e70d5e16dc099856311110916016873d1ef21ce40a585ab1641090e06a8e2283df2b7c57b402d8296109c20e83b5005a11ac09c86b50f360b9c7bc84e517ca232c12182d905ae0c04183830b0ada24b433281ef0f263e2415980cf0531090e0a5802d08d62c3c09c41ef93fe0e0c4eb8779137900b646681ef084e0ee4016841d155612b446582b483df23347bc824306b1052e344814b048a07bc5908f7883df23340a58689048a0d1415c8ab90d6a07bc6178099003e00cc10541ef8296) (ReplayFast.packedGroup 6 0x47247ba414987e60bb4711403b804e3c4c02f81e105363d4403283ad013a031c056839f02920ecc33e8e711ef2184c01d8f65246e3bac8d8832e807710cc1f983ad076e3ab401d827508c24eec2c88f6d08aa286c3a884290c42188c2c290a1097632621dbc17f0346420a0a4c1e11e26009c02f80ad018e0a6c7a883b302fe10cc1d68149034a068c0cb898c8767009c789839f223e3dd21cfc39f1eea0ecc1dac6731eed0ece7a881e11e26009c02f80c7015a0e7c7ba829b11c621cc1d68f77029206940cb8f6529163baa1cfcf132392009a0a4c8e310e640a47388ead1db205248cc438d86ea0e2e3ca90888713164cae441498076052217ac0652052218494b8b2d27a105268fe821907e64c9c4d882f51009009e7a1814903c2009c1b0ce232a563dd2013c14903c23d441f9845b1e26009c038835d963a388a013c34500fe116c0138f772096481c2ef85d90e3a274406d423d8b22540a013c3f31eee388c01385f12a7a2c72013c06507e64f4401388630f92215c57c893d0781089e8ab8acc829307847a8822702923d0c04e823d1e26015c88b91dd246e031c0bf8eeb1eea19cc33e8ead1ce23ddc7bc80e70fc20cbe0e78f6c847b00fc14d843307e64fbc61b8057246e3bac01f805708660fcc1d688e327de48fc1ae832f10ea173c2e580e70a2246520a4cf431ea207841138149047a3ddc3398f74847b00fc14d843307e60eb47ba867d1eca3de40638e7104ea4ad49dd8591047a3db44318a1b2bd249021afc42914e108f642b91e723290526789829b1e8600fca5483f30866238c4398861248221dc3e191fd00ae01941d6803f27de48fc3dc93270b920bd40998217041608f40ee880d212a03f40a4422783c23d44113836106be3c4c0638f4307e639c41c48f770cee12547bc436183c23d44063829b07e63d947a18e71007e0e247bb803f08660fcc1b091848713412c2e483c307071f4caf08f6c86c309d43ea83612569089e0f0862705363d44113835f1e860cbe21983f327de48fca1091fd264e16dc3578877042e1f0c45082f50f71089e3138f511eca0cbc7a141e19e4a089ca2981e086b3145c8ef41e19ea24ed47a8835903c2388a1acc3f305db00e48df41e185da3d4411381e106b2238c43a89bb1eea4ebc83d435985da3c4c9a68f5107e610cc471887310c2490443a8811137647f411383ad1eea3ccc3099085206a465435487010b6e51d20f0c1e11e86116c045942110e640a44768e7083c310cc1f983ad06b23d1490591fd10ea21cc4dd881110c2184c8429035232a078492086e10d5216dca53435987e6116c0458b7a844f089c7924317870a317a113c2271ea20c5c11a803d05da4c9c34193d31ef1089e18b8f5105da089c3e188770f82215c11a803d08660fcc99384610d060e0c1ac8387a73e3d221c1c59107860f042e484852a723de218bc3171e490d76032843307e60eb4471932727de21d411785c921fd0c5e7a882ed062e0d746e28f1286bb0fcc1a2835d1c463d0c30d91bf220a1a0c1bcc5c9218e3de21b5c6830cf60d0c7138f7f179e540a18bcf5105da0c5c2498f12862f0d7c18b867b0d063de49cf8f7686bf00fc01d91dd1d450c5e1f9843311c621cc430924123fa189c993823306be3c4c02b91dd246e3bac7a18ead062e4fbc91f848d096a1854a15435f8c4e3d0c9f79491247d0bb6176807f2a950cb60458f4485db0bb47a8832d06be3c921b3c1df0c26206ca39435f807a08d4a299326865b3c947a882ed08660eb4196800500763dd4340920b23fa21d44dd881106be0d9c3699195210a40d48c692430a12141c28587090b6e09ac8a4436790223aa40d191951e5e490c281831106264544775435f9ea2482c43a843307e60eb47878e9d13761a0445786130da64654730886d1e12142c1af8f10865b514c1b3864308660eb499388e323fa21d47b28f75232a141c4dd9195210a40d4284832c86cf0eb4a3688e310ea21cc4dd881120523d947ba8f7711da522ca508eeb06ce55bc79943679cc23c240ce915d244e547c788435f94963baa196c70923d10bb67a882ed065a3c944048e22865b3c947a882ed065a3d941af8367007200ec70986451bf90d9e30d8f5108660fcc7898e230bc21bd4870943d135a291c85884850d0616442c987cd2ac6134431c8f791eda415c87d909286bf0d7401c8e2286bb10cc1f98f771762388a1a2c039007e38621a1cf4717623862176cf510686186c1a2832d06860d747a883f300fe116c78991170dea03840bf848505da20a47b6435d8c3629e4787432d8686186c7a8832d068b3d94792807f007a0fcc22d8227046a1efc3e1932710c221dc34180e127a24eec7bc84590be2464c7b6432d868a3d94792801f0c36189c03f845b1e860cb434180e10c763de482885c92af2197c7b643439ea20d0c01e8f2506764eca1a1c34306ba00ec78986451d590d767a88f771e4a3c4c33d85e10dea125c993822f04121b1c25543439ea20d0c1ae835906760d7a1acc03d1e8e0d6478d436190ae479c8d3435f807a5084993887510e621dc11a885710c21f0c7948a73234d0d7601e8f691e420d6611a95c08687189c7a88f6506860d1601f8f4286873d0c196833b9eee0cde33d8f24865f00fc196c43307e6508499393ef247e47f443988770d5e122c2db88610f86)) (q (ReplayFast.packedGroup 6 0xd9e1e3846284c3130c7348e751cce396c33d83ef11cd04be7928261076e04bc1b394531eca0f8c7ba88af07da3adc9fc85c90d863ccc385863513e621ec9888497003e44cc7b6436787060d9c7a8945307aa0ed21b4cf2b06d23ea21b3c0851cd239947338e7308660fbc340846310ea26ec369412fa8da10741f183671eaa3cb40978f4c86cf0f8ca3683b907da3adc7bb83671ee91076a36808505ea10742138f551e5a04be0978f52884f021420e84c305de109c1f783b8884f51b47a3812f1e891076a3684c31cd2399473a8e671ce6276446294a0876f0984042845b01c20edc7a8801f083a448c0428e71084e0fb48708eb727f23d947998f6d1e26172424284a70a0a164c7568191056e150444e889520ae2004814887903e63b6414f9310884f007c04291231ce2109c7b2441d803e448c20e84671ea111ce245854088cf0f547b2801f2246109e1758425a19a21ca210d1d3277510760428e691cda399c73783ef277621d442b90c11cb6065c88b8e6100960f0420ac485081b054c55743b7876e3d441f1806b07720fb48708f7707f31f9478943e3810a39c21dbc261076e0f8c7a843f390ea21cc4089029207a002c82443e387720f561f78f42878f21d44398857205223b47a390c11d610ee62488f7685eb130c17a8f4c876f130c0ad80851cd239b473a8e6707de276443a88572182396c0cb911708be3982130c2611e490ed621983b3a52a42e21cfc61b14350e0e0428f4d1e7e39b47b3836987de22ba130c0851ea23bac7b28e7104da42e43ea873f10223ccc1898260825f04bca5043678b9200ca197cf650a163ddc8d387d5217239c2130d321001f003c130432789223c5a177ce651e6e0bbc79542f59e7e39b47b482ef91da474c4ec42ed8b323de216ac6f9064d078628285930a85073e20a947082cf3c847878f3f269621f44ec4149802a36ea042c015018a36ea038c481262d00ee40181f6804f1864285831302ce108200acf5100ca10cc1f981e1004e00f401d80711eee005471191ff287a43744d687cf0f8e1f2c33e8231046e1ed481488610f863de492080850266052473882f523321d4416a4149853602bc1b340159ea2009c01d80711eee189c032843307e60eb41768e71002a19f47bc82ef1e86073c0a48f6d0b5a127c8f18eeb0c2646c20e7cf7703d610cc1f98f65039e0cbc21486210c4611849dd85911eda42843a89093259e4fe42f384dd0d7a1e8a177c38327810bb606381e085d74eec7b640719ea2009c0f0845b00e22074738427f8b92518a0a4c0650a2e214c2d19093036e12cc059882f248100ee7ba803b004e00f47a8843307e609fc71181490c3639c452389ad0f8e40a443090f32332490422a82d58aca3db213fc03b03c23d441758e231eee54f42f893d110c61f2452341cf8c8610cc1f98f65065e11849dd85991eda286c7bc41499ce208b47bb40fdaa32387a01dc03b01fa3dd483d8059013a0784ac580ad018e4774775817f1ce2052475680e70fc209f20a4cf51004e016465291dd2b163bac01e8065075a3ddc79987b11d5903f601d8f75003e0274013803d03c23d4407e8149240e412c30d9555273e1c742e481cf1e85052601e843307e605247bb846320020bbc7a18f7910aa1ca4a8540fd83c2477422d807f081a009c0f58f5107e603f4903904b0e6a1cbc2f582d30b7654f472d95431cc903f60f0839f1ce1021e01e887510e621dc42b87c307860f0404381ed01f908660c18162839f0fcc1e185d310aa08bc17a90f30cc641d41594149807a019421983f3075a21d4439887710ae40a443087c31db246649e89241010e08641b48135046e0b543f8888f11820524327883308e615a425b41499e8e28241e1403b804e07847a881cf1eea027401e83f3018e00ec903904b0c363d947388149277609f64838f6c8077031c02c80ad007a01941f983ad1eca39c47bb803b277640047b68f7904fa177413f90a72202449c0ef918501ca4f8a13fc5d70c7a4d6c38b82ec84fb471c967403b807a10cc1f983ad10ea21cc814886105de3b648cc93d124824c9c13e864f04fe04d411b8837273600ea176d1752142449c90a80f5035d073e7ba809d004e00f40f581e105363d4421983f30766190c903904b0c361af42e485eb0b7654f47b28e710292118c23093bb0b32073c17643b388b601fc2068027007a07ac7a8806508660fcc7b283b31ce23ddc7a183b52842118480082ef0b223de43df8855010e02141e183c1045e051c2e4848529e64b84a6443b588660eb443a887310ee215c81488610f863b649e88a730c9e20ca1d9c1e1073f0bac7bb432f807a019421983f3075a21d44398877205221843e18ed923324f44920808704320da409a82370fbe1fc43fd88c10bea16e441b92570a16070a176cf4114363d220a4c01f00ca0fcc439887721e60bd43e1841f08aa3cc43748087045e05220e7c03d00ca10cc1f983c3253a215442f885910c21f1443b93d124821a34043414985661e5483a403b8fbe142cad3402783c23d4401d802705da0a6c21983f3075a388c0a48039014e184ca1e89ad17aa1f1c419867d1ce221847bc809f2482073c2af8f6c85db0a6c21983f3075a388c7b280390292029c309943d17aa1f1c41993ab0cfa39c42858f6d1ef256c47754149876a0522013cf13004e) (ReplayFast.packedGroup 6 0x84c51480411e663ab40a984a724e216341658eea844710cc1d6804323fe24e43e787c713e63ddc1118f648427183434084331272029c51582130f8d06561778027002a36ec11e819484d70624775423d881243847ba419580a6027c1e5840906763c4c8ff87c910ea3dd47b29311081e3db475f849708ae023a0afd4fb118a126a013c02705de057caeb8f4282bf0054042802705de08f41748f1b07aa1a041958433075a49dca1e87f910ea00140208811137642140af9195231a490c29a826b032908f611e83d508660c9caeb80cb1e56399c1968f4705ea19f47a483670f920d0c5bf80a886cf01ac21987d510c621d48cc8ed907b20f5c230856504d217c480a8f408687057c4098eea85eb10cc1d682f4865b575c065811b1ccd0c9e21983ad05d23cac78d868105eb49dc3fc887502fe3b8ca938b7e85d3189c22d808b2b5e1a044468e62847b10cc6d883ef2bae01146d68681287901d618883131dd23baa013c01508b60bbc03a8027047a3d12013c0271e85099629193b91079018698b9414804f0bbc1f78075004e555c03041bba86e3daa030c3ef002a06ec58e83ef0c364d4c6db90d11b1e0114a9e828b08b217c4335874300c236e45518a4b28763bac91289a526d101d67ba802705de0f547a180751e4a1a0c3d98f790b924b8203ac045237d009e7a18027010a0bbc17a8074847b36f4aa9954483770fbc00a845b05d22c7203acf752a9606ec03a8f250c3601141f791bf0d060de43d9407580ea0fbc96440759e4a186c02283ef237e4a6434187b324f222343e485c9090a21d47b28e711ef20bac22c810b00ea1d440a9947d0452525a0ddc04507de10cc7bb8bb11e4901be8f29120804f021400a802700de06ec70c8db11e163d147958b7f1c023a8c06595231cce1f1c3e4902910c23b6413483d5086601ac89292831352494c9558f470aca17c430d95851e8106ee193806f9e86009c219808508b60fbc7118eb500de06ec11e95531bce256c739423d847a3ad41f78433237e099430d91ff0f96216485583c284cb0dac7c48e9f1e5206344d486770b22540c7cd423da8860fbc77c923a80df3c5474e943d21a22704132823d1e1d009e0428015004e01bc1968e191b623c2c7a280cb0086399c03580a70f8e40a48cc81b714aa3bac8678f4106863d1c30d845507aa43ca1a1c0151b62032c733806b0fc90cb6013832785de0bd61f79557029101be0138085002a0bd470c8db11e163d147958f3f0196010c0c98e672a461f241ea887508b63cfc21989ad25064eec0378f471e820e7c7a442f5804e0bbc00a832705ea36f2193c3ef2aad0bd61f78433002a116c6d78db7032627044ad8593287636146dc8aa305d10bbe0428e2284cb3c1c3418f18804f3c4c013808508b6037c19683d50866099470c8f1b008650f41a18683070d09967928e232b5e0cec130c68302cf4e7c7bc4027810a06ec789804f08b6037c0368f3302ce0cb41ea801f08b6037c036804f013e3ccc01380ed006a056c130815304ca064c71142659e8645a42df845b01be388c30d8459142a121433291e50cd2049447a80bf2891098621982611e4a117c7bb42619c323c6c7a380431761009e0368eeb158a06c4189802717522e9404c899506420ddc1b78b891ada2e845d3829d1e51059e00f845b01be027c2198e1f1e423d9c79f81672b5e0fbc3d98f690d06172422c861b1ed619048f2810b153a0984076817d006a02fc8b4866884c33bac41181b10c2d06ee042954a833b415ca58403b8c2600ea0b4d24b077d04be93590ce801f09b40074085810a03440a440859e4a04bc042845b01c20134652812f010a116c07083cb033a3d42007c3130a1e06f488687d50e7e2044007816880d3186413994bb0f6a417440887db106a207c46891912092443428982a7269e195c0dd8069070a4c0a0cec12f010a116c070819d07c609941b482611e8a1a040358433217223fcaf28fdb0faa54042c885031376067ca5e855684c30214097845b01c206741f1826528a60982132cf43273e0cbc130c42528410676219808505de0674130946d04ca09b485c88ff115e1f543ed83ef137628647a394c729d50996a368f7b1e8a23b48e9942084c30674042843305de013413690b90faa1cfc40882f504c2445c8ee923702fe3baca5d83131d62099420c8ee485eb42e481488730faa215c408826d00d61f948348f470c160fbc025942107861a0c2e490c71efd098619383ef1e1506760428e750866399c4ec887510220bbc02694bb246e3baa097cf25025e021422d80e1033a0f8c7a8843900d63d9485c87d513763dd434095e51fb614bc842419d809a02149ce80ad033a3bac13082f52aee3d947a8809d1ce23ab4ac6836707da09f475b436788661094231832f8d063de217ac04d015a06747a88085065e3baa130c04d015a0674775817f273a0214130957705ea142c1c18f3b1cd23a947ab843906ce1a0c2cc932487070e0c1ea8433084a118c2308683286e3d2475987d321810e0e7338e5b1cee0fbc3de42f59e9a3cfc7368f6b08660fbc34183b284c3021417a82611ea10d9e24583ab112e215c41b85451e02182c8d54261810a4e7413084c3009a02b40ce8eeb075a0e0c1e3836725661a0c7a38eb11efe236c39591fa87070214130850b07de3d1c47691a70fa9))) (q (q (ReplayFast.packedGroup 6 0xf2c7a1456d81ee1a447a1861b013a39ac026864f0ada0ff4358456d8c360274735804d08a201cc1fe891f0ac2551c262856c8c9f45dc9eb40f79ce21a448c48e230d2203dc3768f131eda1b447758f331722193a352c5ad0db1193e96d952481ef03dc73845b9809e16e222ec04f08b903de34891891eca03dc789445da2d216e207bc0f708ba1a4207bc0f70c9e3d0a07bcf130d2203dc7b2845d887211440398403265a247c8b484b31c4647fc3e3886f1eda164c28293e72bb63ab402785b9150503de34884510c3603dc56286a31e7e3cac0c98e1881ef1a442288403265a45a47a180730806247c25e84c508a2014c9d2916b11e6133c07b803507fa114430d86a3036225ec4b4845d12e51a8e2d393d68d23151c346c0151f891a262e4924e8c9f2b2432782ed22e914f6026853c8cdf17240fb45cd8b9a14a423e81548cc73c0444d84728c5b122c316465f83124b6c91e46518b2614145859310820f1214083464f80a61024288418b84da0c4c0c5433f8b2a1414923418b83160cfca6a88448c93186c22a957904251916010836a8c2f19048f291ca8c0f0c4c96a928c8c0314741c145f5845e22aa1e2c4850b920f122f6c12f0012000c85d45e98f122f6a2eac09d01b9020e01e80828ba7064c19f4083846a4c6481680830fad05f61df817c898711640db80bf098615ca07dd3691dd5020e07d80828ac731b44b085628b9f50142e545cd8a523b8424080348b97573429486950bd5170e09b92068b7f03bc07685288b7302840768034844b568c334414f829e0e7c11282e28b6b358c2358d488b4f02848bb82128b3b56f47c4458b9f464cfc78f43e380b604a4a8b83e28af71afc196873a8adb3b8401a848101ed089611286688ad30e0c00f83e88acf485498b4565807e46941e1456399ba083a2afc0c91c45154616e8ae912d9153630d9117240e1c5cabb863b262e14940d7454787de3d6a2a2cffd0cee3ffa24ec0a101da017c161849d2996176c91445398d0637ca29bcf910d063fca29ac4bb163114be3e488110d9914563828d988a271f1c81491848a23125c207449d863e1274a0d437b86f61a72283c61b0cc90f5630f83d489ff18743a744f18c32271a277c36b026e4592275c5ad2ba9138e1c08d6c89af0f2c9e98d8a899b166433e89be820f0adc0c6810689871d0c8d944b7a4ae504a24dd057093512ae9a48f888937151c31c44938e16552451444918a32154a246c68327b511d63098c532109119e33e8597137d118e0c994e088bf14142c98b05262110ce40081f2885f18844cb44278c4224ca168c3bf05a1109674280cb1bc904be035812e884701fc8f0441d90aa43021f7c3d300290f8ea5791ae877f11541df43d58a42084a1e3c38123650efe290862304250ee630d90c6876f0a6c8f043b58c3a0d9a1afc51708ae084a1a1c4af0aa50c4646b8d9e85ff1cbc93e42fb8512458217ac0ed22f20bd214bc455065a05f213ec29f190d05f622a904d042505265578b3905fe4df2042c4a702a6007200ac0151ea1009e0db88531ef100560428027002a05240be8267081243841e58e23049e10cc7ba8f6504fa184c17d87d510ea3b648cc8269036e0a5c1888f6d0b264eac28288950602541c799431186be237a14bcf790cfa0a5a17dc7c906863e14756427d804e05240be840921c23dd4042801504ce388c08d8f7684cf032c738417d802a05240658085004e388c1338e71079610cc7898f651eea010c8ff87c70fa201ac1d681df0c261eb40be887084cf052401384090796014c89c840f1d7e12143618497004e175c04280150292099c30d8e231eca3ab434e955104fa3db42118bb285df060c77542ed8e3e481a133ce2301963c4c02182671ce10a5e21982ed08c9099e05387cf0f6a3c4c7e38f7682fb140c07283ad20524174419919904ce142c0db831102fa3baa00ac01508b6021406f4195865a14a200acf25076a065417780270866021400a845b0d0236ec1e58297076e3d94756804123764c544c387c70b263de48138f6d05f6298c53882690a06290a1dbc40900da1a040a984a7211a279c10085c9024e05fc05487cf13e640d214bc027002a0bbc0ca83b51b7610241e5806d00a6189c04f84331eca0a5c789804323fe24e44c387c70b22164c8138f6d1ef23ab417d87512b62162409f8ebf0c0e0b1214bc2ef004e0f2c7b284090c4e562434081950866129c84689e7045e0a5c789804320c624e413485932b0a3db21dac195013e0bbc0138015076a36b4793805307961024358840f22723c8479184852aa23a7a1dac0151b763dd401384090796014c0ca8459013e0bbc30d90e1081e3afc24b83b50d0619b47bc874d22e90ed678991ff0f9221d47b2931104f906561778195076a0edc731811b1e510ede1da82ef032a2ed473843b59e4a0bbc0ca8027002a3ddc6dd84091ce23dd447690e10faa4d64789401f803e21321d9c01f1211050600f8140873f007ca78421b803e086a1c3c01f26710e0e00f905086f3007c8914377803e15ea1b5c01f2aa90da600f914a86cf007c877433b803e3cc2196c01f0dd50c9e00f920485eb007c8a742e9803e46a2165c01f226508f600f90448447007c8054213803e10ba01ac01f0069065679281950d020bbc00a80271b760eb41e5840904463c4c7bb860d1eca) (ReplayFast.packedGroup 6 0x3a6010809d08a2186c3a885070bf605f439186390d6e2fda043c0870167044407b80e0810f186c04380b30d7a18f2059c02100f203dc088809d222a114430d808704b2148ca0c85bb26124a3c4b686690cca134426f84c504821374557915905a60c3c3ca863c810f008408880b3010e186c04e91150a4618e408581e728321c8c35f814901d23e7c7db81911d8903a601e83f502d208d4074853726523a12074c3f501d2064486083251cf903a672e80e91dad042e30d80210c7205fc04e91150a46044407b810b0e461afc36081490b6609641d28169046a07c47f98537062e3e920f8d4371e66315c19c8c5c82d33e447c481911d79021e228861b0042027488a85270a46056c08880f70c7651142e486bd0dfa2c5412c94190b7625b433486650d0e1e540f8808702d107c603c9309051a4a3c26884df098a052417182d3061d021e45695bb2ba639ec0438f9283cf11442fd85c703ce0892085c4510a4e1ceca0c810b0bf6171c54e8669005e02fc0ba41c1ab763c92088c02101ee04440f8809d08a2186c88a9445065a18ec35e873b0c92031c11885cb013a4454228861b288a0cb431d86bd0e7619242948479038108c60bf863b0a06169c0cb8db11b1210e46f294a5107e3672088c02103e205fc08841f1813a114430d9115288a0cb431d86bd0e76192406380ad27b2284c00b85cb0d7a1144a0c85bb251e25b454e8847028605d2088c021013a4454228861b288a0cb431d86bd0e76192406386fd022205a429484790b9e07061fd93f882d3186c2d394190b7619a41348e810872018c05a87d5112e3eec0f08fb682230274228861b222a5114196863b0d7a1cec32483bb0b96186c31d85c9007a0fd41e18855205202742289115288a0cb435e873b0c92031c28194190b7619a41348111120a3a12088c03d07ea0f0c42d90570dfa05a40f084850916052476b410788a20a2c0b6890323660e0484440dda8324452059c3fb08a2186c05085a721d218e41e683c9002e1afc1f380918bf65062010cf5b1e2603dc2a380211bb203dc0108d7f0382024402181f10dda008407b86d1056e02cc07b83ed1bd21914971409181ee044404880dc8167029c08387c68123044402181f1004203dc3688b1d012237a421a86d10dda029c4d687c70b2e02cc11884d7001245ac6c64231a7a636a2083cd891b4e4b446e640b39b0e368c9688dca8123186c376836b0a2e0244059802904d24d5c08385dd0bae0dec38e949c820f041c6d1411183e2008407b809f07060adc1b5851b0a3237a408884350086375c6e49175077214e4a1e41118f66011e2e4904a8043388c00a81f103820adc01086ed2a7e1b4402383ed148e1f3c3e388010f6a40a408892a71df63bd450687490cde3a5a088ce811cbe39f450681df0c0e3972023d53f0c8610d414d803d0c4e291ca1e89ad0f8e1f2c2cb90290f861a1446c8047120a49cc88e87f7046e08c408840479d024f4c7464021856e011ca9f802081670dac01484510c3646cc33487570bf60bfc1bd409186d600ac014861b0c721cbc38e956706f5008652387c72052008421c8063016606dc55f4047aa7e1b447d38091008e3eea048c6ed23fe1f3c3da803d1d0e3c0c0ef860701210ade228861b013e54f42fd84ad0c79095e228828b120646cc0db874304ad07c60f88f1282db11440b64257886a4f9423041f184ae3d920b6c28b0706240c2c091b2820f4dc46e5404787da010c0ef916b02da291c76b8fa70f9e1f2c15b804710022bf40f885c90102041c1e4425784ae03dc06d40219d020084743425784ae03dc6dd4257802a388c12b81c104c314142c9843503da228c45287c910f23e1495a8ead22d63d0a12bc0151c46070412b85991eda2a8c7bc425788a20a2c8d98903013e010c30d8f6d0b02072c2c190e907ba03ec95e87cd0f920fb482b88751e861a2488d41ed8516130c48141c181ee038a0dfc4b30add008644183fb002e0084358416d85da412c8ba85d70bba125c27b84e081d30c2493a408787ea0eac01e80630b264eec8ea887510ee021c0df81c110ae1f0c97d83c324e6121c11b823103da03a207bcf5b1e2603dc06280152312098471180f7002a05b403680cb08b2027c29e91ff0f9e1f343e4880120ae21d42018955123e158425e84c51dd63db421a84731eca0d9c250832f0bea06dc0ea8aa505ae3ab412b88068beb01b40658a631ada45648b086d70a010cbe2c885ad065e1192239c50f0312164c9dd847324b63ab41de85f5100d15b61f693ba8a7b03dc22ec0cb1e49098600a918904c23d0c20ac3cb1ec90986711801502da14ac7758f431eda0f7428593a50b26507a0b6c0f70c02116430d80150d46462400a806d08b23d0c7118f651eda14142c995db08063ab422e932c82cf07a42dc40f79eb639c4348816d01ee02741b58f6d04c2165c0b342618dda0344792809d06d63db4541841510e610e41308464882b40a41369284848b100c48f416d8ada0eec348861b01ee0274735845100e63d948c4840312aa3db4996891f0ac211f40b685cf0a520cb431c416d8b2603447928503009a14f4799816d262221d444b824503221174756424588e610542a0416d88fa149c34e8f13013a1a0c7bc87230c72091436295cf167200d4756816d056e122c0c88bcc882b1054756456d8ada)) (q (ReplayFast.packedGroup 6 0x447c14081c5010e03bc01080f101d603d4a89842b099201ea140c2610042412c016823185da4c5c4ae9115090203d2112c231044903d601080f101ea03aa130d04b005a55dc9fb80ea84af37446ef8ddd067e365a118c23117f61e345ec42318f1e17a2112cbf317e21e2c5eb41ff83b6254c10441c5838a3fa2089c35b1c22060474d410b9ace35943b78d2c812f44ac8cb82e280f71264241402d805a008403d9117013a445430d80970a9a06bc293810a812f008404e904b240e11440399115065a01c498b81ff022611f404b891e82833b2c7ee862d1f6101ee010904b0bbe00b488b95a900f6038404c81af004215a403c809d222a015c228861b0c7a08dc19685bf044a3e1c3a583690fcd01ee010904b0bbe00b488b809d2b521144903832d01321a7458a81af01de01ec1608369028244aa03dc021013a015c2ef8451240e0cb4ad4869d01de3e1c88a8479025201ec111813d226101ee2288057004a01ec1039513055a1d4c8d941e788060f92038c07300a200d4038911482270144118408783ce021a06ec11301b9080e010805b08a2186c2ef95a907660a5c19685bf044a04a206ec01b28d102ce3b48d668133028406e402d813202cc01680970c36158406f823722c10266101802d0166037c0398099123e1144996802104a2186c11b925884ab11f423c84fa849b04fc01a42478f121e3c69d4203804202cc0288073040508de228811928cd08a61148bd917320a745e2422984520a8414f8b8e84532e2c1518bbe8407100c04d41fb92ee07ec6b4878b1a6107ee3c287830efa34ba0e4c78f0eee34fa0e3c76b0f0634ca0e2cfc307ea37ca0ddca75124631c20bdc3810481055e2548126829307246b6412383763fa2090c229052219aa08cc38106fa19aa07bc6bf214902ce01680e2810f391c7f08ecf22263ed2016c0212b5203c401681b1036a0284076805b1f0e021c090811905920b04a0c912b070e190430b81c72806439434e871703b616cc27d4087804200b40d880a1036a03b407880b301ea201c01681b5036202cc043817f01b60284010805b01da03c407a8f87223e0a2c48182b3153e0c141f184851e7a172484f8e228167008401681b1014206d402d80ed1f0e03c452982090c2e093c54f80da805b03c4059802c81e3114414481fb078e240a059c0b3004203c403980cb0406412a078c02101e219042ef8201156a03aa078c9e315620934075c2b30516036a016c0b3010e3e8c01080eb0bbe00b40ab91610042032c218402d8166192c0438fa3004211440f580db051600b448191b311ea2e8c0788149074503c616d839d03aa2a34078817a81d700842288641038a08242f782b1174502ce22880b305ba0b5c14481fb12062a7c07b40b38042021c7d195a901d6412c09180b3058220e4895895706d1048e010805b01d6048c0248561226108c607784990251089624c931683e335ac83f8d630eea34b20a0c28923661d4c4a34087804207c42ef814108a2021c0fd80db02ae45842184203a96a080a0f8c141010e008432081f115a2082436089cb0406036a075c05b004600bc0759513040e0b0417182851d2507ee010813d03e3093c06d41ed8982163a0e2c06f038a03c20e3c0ed14a6071c30b41e783ce446c7de8fb91d8e10d41c441e79ca638fc7268d81007e27120d9d51b04aa41f458b877d1a7903d6126912b044503c600d802f01e203d4103820f262e0934a89828503650716320806f13c60934871406f80de19020a0c02118d6050209ec2890279050604380da827b46cc1ba82b28223164c79740b381da028416482c1283245e4890912b06d21902043c0b3158a06c407b8111005b0084228828b2366240c1c0829b03d6091c3ab8aa30afa0acc95d802d028a425c0438140822302cc01081b101ee2b14228828b236623d4481838100f2027c0f581d505b604f408881c51746052496041c586d2278c32041498ece0a6c5d182b10f2a00b40a0cbb717722e245f78ba082230a2c481845123660e040ea8143257a0fb47d38f2f0b26141412b40f78516240c22891b3070200846e7809f01ee1d5c113856714a503de02d838103aa0504a1281ff03f619041c582b281670084228828b2366240c1c08dcf019602bc88f81cb153e071412682b3073a4aec01694650b66422410485c901ee016c076812307c602cc0bf84851bc6044421a84250a0a07b48bf8540822335f41408dd481ef192c0da808703762eba059c0211b9e11441458903153e0934159839d23660e0495d81c528ca072c88f805b01da048c1f1817f090a02cc7b282611c4502ce059885f25f63eea059c7d115f23882043c64b036a08fa010cf5b002a0084043809d222a11441b5861b240e4e7c25685fb2b4102b6398863e811f1be419140879e26005405980870042186c04e84550426147c047904a810f3d9401080b3010e186c04e84550426147c28183bf2aee4e7482592070b921cc434e85fb0cca15fc9478017015a05fc074cf791e863ab42cc8662816700540108087013a445422895770c360bb482592072b421cc42fd85eb28321a7402c847902220f7c9fc4087802a03dc6dd80b3004203a40438149035e4f620b4c3fb257905268b580e8822311442e640e98042027488a80870c3603a404e91150b9e4792074c01f01d2042e31d8b152889) (q (ReplayFast.packedGroup 6 0xb9c15f946c85cf4e9424293d902fe19447b342ad806608dc1fd93f91d6e1b0c04e80e1055a3df211bc237079600cc72a8033046e37bc01c80a70f9e20048b6874900be172417391c51e250be61a68174846f00cc72a80331fde3d6c07180331eda514c06f8593086a250c78a8237262a3aba173d5bb1bdd07be2c98fee80671a440f7805922da0b9c0f78f5b1eda10d401993d70b924bf2019d3d70b92031434085931cda0afc0198f6885cf3d6c1738014800f001c25b425384a615ac8c842e781c207bc16980e103de55047ad81ef061a3db421a926510e60c34229809d0d0210d418083fb0b663adc9fc955f257a176c26990a10be212cc1598d630dba0cb417c8d650d421b3c477890f1ed621bc28293e705ce15bc1b68746861b0c0404341ef9eb60c340f7830f87de390a0f7c0e300a645b40f7830d1c9107be06f8f6d1eb6164c07183fd0d0210d4988887b10e62864437830903de09a4152822f2b7e136c674430d9eb60054071805322da3db47ad8f650d0210d42c98505262224e443a800723290c2695e94b312050c0604f83fb00be0f3420785e3055908de1fe955f00e6423411b84a7200a279a179c19320b20c02176cc91053a32e2081c7cf020610ca156c45300f24af4aaf9255099e13542dd82ad05e50afe9d2849707fa551c9eb8059013a255415f82c485cf110443788930ae23e849f4412d828e04b2171c44314010b4e1fd82c19d6e4fe4aaf85bb205d0afe79c80730d86247c14c82b780e6135409f82232b7d0ace26784d516dd0ac63a490672abd08de0398409123e131425e93a5094a135456e95bf046e51f2156c32d099e1e8c37880990425057633a860d04e6111440b815d2092094c4769191269e195410b930b00ce0db441842978fba0e4a148ccfd0ed233ea0b6c16d182e34c2142c03f07ea4fba140c73526a651141a1425184a23db20b5ccbf177648742a7816b1946341419a8cb284a309447ad4265abbe1d743798212824721ec43988d510de048a10fd353035212bc10f41bf88a601e43a284350b2e21cc0df931310de09a42f889030aea0faa128c26504c21d143b3801904a1099633b826180323dda12bc52f11a106fe22980790cee165c220874510f621cc98988d510de17c46cf83eb083206fa12ac619096d09462768cfe848f1864123934a8493186413d83111f8d091e46b865681d71c1c075423b888a077c30c827b1f95080e5b6808118c9079e0f382031f1d08c667d8775197107c66b581f104621e343bd8d72846307c46b58d390ee634d2101c6791fcd080635a81fe83fb35246a687691a95079e34186771f3105e6a0c8178811f023c19081c98142084a0e3c41f2b4107163c181c882db1e140e3415581420b9a0a0c5b1287d04f62ec84fe826b0284af6412388821962090c05b091d044e22387fe82230b742e041078cf2281207ac6cb17fd03c67d381111f4503ae0c9909c8167126487240198a8e00647a840998de61a7423e847909f901c66a38d450ed2350a016ce43163a3eba010c4030d49006600c8021209500a618a8120804300842ef95a908a2186c903871d095a26e498b89970052439a00cc451005a01c400c807303ce0084ad484bd01e101c60108019005a55dc228861b00e202641278251062a0e9a04cc61b08a201c418a809881372a0c733409980420064028809780e6100c2b093c880e3008401680190132093c10081fd012e026c845807081371c7c18e8352812f0084124825108a2025a04cc021005a56a400c85df01320084028845100e6100c4038561123e026c25e813f22c24c5c09e871f0eb20c74845823b06a5025e2018096806f072c132402b9ac602cc6b24019805a006401580eb0c36008431f871f0e6256a434e851f006d03c632087310d5503ae0158019004215a407040e98a3e0f8206dc303057d02b63c1824680570064010802b013a44541df83e9209500ae00c816d01b5006600c8021005a00ac88b834d240d021e09195111eb501ee53a876d0efe3202015c0e3003200b4abb84510c360bb483a82af0cd5006601695770b6600b4abb802b00323de201bc61b1cd60e0c2ea402b804200b4ad4861b01424454292852728324c5c056401980f6008401695770c3600dc31f87310e3e07fc00c91150a5211f40aa825520e608241a7911701c5006600c802b0fd6082c4b09088806f01ec010802d08a2186c2e485e1240e1bf438f80370b864c5c88a848108fa11e42818f8701c201e411b92bd06d25004194866b06a2021c8988202810f05fc0f580bf01d607c427a80e91e4a1a0c60a814080f700b4abb85b30042481c37e802d2aee041c88f807b013a445c88a817f0a06021c0e281231ec23dac2a1905710f24aa473b40878042186c825802d05da4c5c03d809d222a11e423e8503240e445c0bf939d2b52177c04c86fd0b9255dc083911f010e03ac22881f121120b7c09e899904a9021e37e85c9215a4fdc186839709f209a41f6808701d754440a085951eb1021e043825702823d64075803f108503ae7618ef724da39fa074cd611aaa347c6188b6f026a17e2043c0e91ec901ee01095a908a2186c82585df0132481c01682ed2aee098403d817f010e19ac144832901d60d44161811281d70084118904a810f42244f58609027901ee010904b0b9200b417693172aee) (ReplayFast.packedGroup 6 0x1dac3b88d0080bb116c00c83fb2612158403c81490516533c02e8459013e3d9424f874915c214742e4915f21d2450c2ac93cf0c1605fc57c87cf13e62004317867d072a07dc76e405d80ba129c89880ed05ce0f3c09486c50bcd0cd61fd92bd098a12cc1458903036e116403c83e7275a116c00c81d505ae0cd47b3849f0e9238e457081591dfa14042c88f6f1dd63abc21a894a866b0a2c48183fb257a13149d681d505ae06dc22c807907ce116c00c8f65093e1d2471c8ae102b23bf428085910b5a3bac19a8411086a23947554335948e1f2443a84650cfa3de2173c4a72a110b06229809f0a2e0f54109861d0b3e13044cb92df17a50ac61588f428567167c96942b1802a543404f803b08a63d9415993ad05ce0b0401c83351c7245b41fd8749093e0ac402f955f257a3bf42dd890320ca13148af82d905ba54140ea8501279e16442d68de70a8a504219ac4371ff50b9e229809f1caa0b068b683fb0e92127c27b85dd2b850ace7b28e231eee1d242e482b285630fec15842b3a9d2291a14cc2771eed07de0fb8f128447175c2ee849f240245d2038ca830fed00ee01d8dc900760b9c038803b1f1501c601d852b08b60cd404f807908a60acc00c83fb275a4af498484c5097a0df4084954b1d6e4fe41608f390bc6495426784d5065a0a6457283f70132088c180837b00e202040dd437d87f6116caa380e286f72dbc1918f968567116c159845300f2027c1fd80e300b2551c08e42b3a75a14ac22d81092a960dec61483010ece16cc1fd955f257a3adc9fc8d41200a0acc0408c6e86f7552c02c845307f606440c28eb686cb1a4c4ee435188424a9a19ac03b14b10c8e22d867d06010c6622d8755060109fe384831882bf3e146ce403b807636ea078cf390bc60a62003d31110ea1f24003407d8c320d92037d02904f64d448ae403b9e8600ec03e80c71e8600ec03e801500de03c41fd92bd0966557c9d683d306fa06dc0af95191c424c1c0aac82b04fd03c6078852b0c8605547ba42838dee0cd20aac3fb257a1314aaf93ad08a6027c1bd83fb2abe240c141835081e3114c1fd92bd097a3dd40c294e680df10dc295845b00de183433983fb275a557c1be81550c960c8c983951901e200e4986432390ea21cc3e4832282ab0fec95e84c52abe4eb4321805d094e0f3c0aa81d505ba41920aac3fb08a601e4321933302a90df62f88673120609a4a1688d510f60d9e9888f6c864706dc2958af91dce2fd4775845f28f101be321852b064606d41b38f7507f64af4262955f275a114c04f852b00de0dee0ea82dd0c06524cae690e880df0fec22992bd097a06141e6801b00dd06162ee818486cf0fecaaf890305063dd41a8d065292618ea191c3fb257a1314aaf93ad0c86017425383cf0b760c8c9ef81d505ba180a191c3fb2abe190c02e84a7079e16ec9168902811f0c8c37b808e80fb39c400a950d06a219cc32193d902fe0fec75b93f9090a19447b683fb00fa220a1adc0e70fc23db21a8cf7507f6438413bc06307f1098e85084f703230fec288415f8ce6183421b8039014e28ac0af87cf0f8e1f2438486ff13e623543da887508ca4c4423a801307620ebc13193f310d621a413b8913117e4d9c2fb8652830b44042d3403b9eee3d0c01d8191002a06140638e22830b4eb401c828b030a03ec1a18f6c830b4eb47b6803905160d0c8ff8f85030a3c4a0c8c19108b600649634191851606445238343275a116c00c8ff48687164c21a87c70f9221bc43a856d061106461f7819084ff10d42c993e68323116c1a8403b9e8600eca86418587f63ab424e84a70c26029c799858d0f9e1c2c13f403b807639c40c281910029061600a818501ce1f841a18f7107f6220c75b807da01201f4832434381ce06143f080151eda0fec9fc8eb7013a40241df9586807700ec1a1435180323f4a1a1cf7703c3116c09ac0191ee900ee7758343026a005401d8191a2d63ab201dc015032200ec385861303c100ee38583fb1d6e4fe42e484a5092e00ec1658f16826b445c0bf8613002a1c2c09a81e187f63adc2e486331192415c0f08f6c8687212c799413587f6113c2608eb727f2178c24b81348023142c21b8619067e1f5439f883700224c8219fc06304f64a5a19cc0191f7d0c6637f831907620ebc34742538292094a19ac6f904250cbe2919582864b466c85d41258a5216fc23c81248643064c05487cf0f9a27cc82b8193295a51ec249431f836e473a188c4350621018628c8060858f165c163415d814e1f3c0ae87c6863b417c8ff431784da104420c88e8824709cc09142c782461192126c73d063e1cda08ec3e526660932025c04b0239055e1638156862310e474442ad84e6111430c852f11d21f54156430d87de01648b68f8c848b01cc122430180663c92003c613000e029a173c3ef1f190a5e282859305e500ce01982971e85057650c88d52052057215fd47d012d0a5e7ba91e1052e022c73842979eda0a5c0458f5b170a1a04026923703a62a0c60e411d8ba252348ce400b823a230c0059488852f0a5c7ba42ad8002412214bc033052e3edc7ad8f6d086a1a0498888750a0a27f48ca42979eca3d6c7b68505075610d4340949b2621094e8989270846f0eac14b8fc8801b094c0064033846e00cc7ad83ef1fa508de0198f6d1eb608dc156805922da))))) (q (q (q (ReplayFast.packedGroup 6 0x3c4a07ec0871ee9031e00880d11c45021e06380990622021c313845b01fa0c8c084846510ea225c4dd80df1e42116c313830100220ff49fc8485025a231c7ca412d8c4e00441fe845b1d6e1724a7b830081fb3d9407e8f76823b47fc3e787b513e61f1c30981df06c6490c8cd863304f209fa07ec0c70132047407e8593023639ba08ec0110132031c06883112a324c1c4398e2100de37da07ec01107fa54742e48ebe818f021c31380110196026418c80c71e520044065845b021211943138301037e3c8a043c0870536116c06f8099010e0c4414d862700220ff422d8eb70b920c04a8892fc810f004406280990d02021c21b8e9501fa3faa043c01107fa026406280870056026400883fd018a021c7b48681005603f60038f70810f557c2f88681010e392c07e81cf260d021eaaf85f10d025464932887b11aa515c932887310de21d440886811ca2184c25b8087061102668c48010810f09a4af1400da0520032005c26d001640d201dc6132019004600880148063148c109402b84ae021a008c1ed04a604b402c916d04a604b402c828700f2114c04f801100760a6c22d8277032e0a4408e83fb01e2551c0c88eb7257a4fe498485e31e72131409f925509aa133c572832d06d2026437c93d9035e00c46628eb928ce0e7c1cc802b0065047602c807908a6027c14d845b00661d9c13283fb2a8e064475b955f27f2047479c906524aa55bc1968b0903650a46143825305a604b2145c66106750a1e129845b003204b402c828587f64af425e916b00f2114c04f830d079909de9d6825283db00440f6803a84a700447a14087886e19ec129955a8057021c01541978536116c3418032802336ec0cb845b076e004213ac26f2956091c2b5912e84a70fb4aae955e839f533443d4197839e36ea096ca4f032d022611a95ad025a02220f6c29b14b1073e0e7845b04c1073e008803f07ea189c1d584370cf64acc142923f10ea21ec46a881126961abc30c81cf08e220da0e7c26f0c2a20dc32b86550dca16dc45a41318b460d6442987510996131c0e888bb0261065e0088dba82ef061c6d3416b963a35fa098c3730f4d00460088f24818f10dc21a8f94802304c4063801082cb0bfc88040118262004401d816508b600647bb816b1c4605dc01f83f5086e3de433b943c82ef116c00c8177086e10d47b841778e520fd4a818591122e4ad20b5c45b0032027c1fa851708ae084c0b585f305fe1a64880416b861e116c00c82c082cb0d8401d41319ce204c41ae8011007605948ee816b00ae445c91b817f1dd60d6c775845b0032018c1d58eab1d6218648d8416b88b6006414c416580220d7409891dd1d5a059402b9117246e05fc1ad8eea82cb00ec008835d02ca3dd40d483f520aa3c4a0b2c01106ba4774098803b032e05ac775816501ce3dbc78287e282d714740cf9237003605dc89081b70aae16448ea4165887200fc1fa8eeb02ca4afc52d87d510ae0f04829810102d5065e1fa8eaf1d420e4474e4165950624547b783911e2104c6008835d013a04c41bd80150b3e145c4cd917b14da0aca098c2b1002901764319240802301740638e7108b6004400c8f75007600fc7b28439002201741fa83ab032e05940f580151d5a04c4860861304ea215441993bb2552140c7b6859124a104c67bc82750261065e01f83f5075605940f581cf032e445a0e7c4391dd6184c13a81cf237a04c47998f7907360b9a0b2c439007e0fd4a4283c3138a4fbc42a867d002a3db48148f7909820c7c52d40119ce23d9402e803b07ea018c00881651ee20d449dd8eeb10ea21dc42b87c3218207b4758416580760fd4175816510e507b602a93b680233ddc01d805d1eca09dc00883f51d5a430442a8165a0520cfa008c03f07ea0eac0b283c1078612142e4949911323bac0088f3282cb018c21c885510b240a443b8a5b252e4c140db864723b60bc4419405d8076017471181ed02ca0fd422d8019163a54ac00a807921a20a2c01f83bb1d5e3dbc4e28343059a48ec07d8dcf04a63cd20b2c45b00ba00ec00c8e2307de54ac7e9845b0076017471181ed07ea006458e8459051654ac01f83bb1206528c0db81cb0bfe4e3c07d915722361f1c81385c91dd60b340b294291e0907b6a95829080bb0d7402e803b1c463d947ba8f7707ea00fc21b81ed070e0bac43a83ab10ae0f0429990ea83db005422994a306fa0e240e5852312061904197828725c2370c0f64389886e3bac30c9580870f0fd421b83ab247628543e387c910ea4ad429690ec86fb0fd42e490672236240c0e583dc865f072c197890321aa19021aec03b07ea0d72173c0630f821f54939920d252d017601d952b1c4500ee01d805d1f1500ee173805d00750c360c2811c85cf0174aa5403b861a00ec02e8f9085630b9c158405d80ba36ea1bdc09d064e0efc2cf8621132e478a19ad48301690a4622d80191fdd03c602c83fb032203c475b405d802a017401d82911e850b9e0cf944d089e13042cf93c3247246048be42b1813a113c2608517157e0acc109897f07022b640e882e129250a4602c916d1ec905ae74e81631e2101767a182b12a1a388c01d80150516116404f845b003201e41fd890307ce4c2419a814900ba3fbc24f874915c214748af8efd21d2221c8a18559279e196c0bf8f7d1f5223740b581f78522) (ReplayFast.packedGroup 6 0x35c6dd42c78d2e1ba487c42c58032112c30d82c18cda154412042bf8032112c30d866512da5002007cda9001e37b215bc53105aa084a159c70b062632c2158c09d064d0abe33f8300854b10fc1d688330c1643ca14cc695208d0a5e381909c8523184c51541838626143c22180e7030625c420d87f500264c8a144c2e31bd1077e0ef91c5277e463a143d00d1ef10a162f68eea84ff3c845de8f4c84f33d947ba8f2504a64a64500861308021f3c22189f31eda4034aba8f7884ef028404483b284eb3a9410c8f2c84d34e8c7884267a97e3abc0b18f6e84c33d3c8878ea484af028428e821284ab0b8c7a042539eea3d445da8f2484a31af42dd85ea849b186c00c844b013a084c2a59206832b0654109424b8cda154484442498cda1d840e382dd15d102de221902910de02dc2b982690e86070a123c61b0032112c2d393d4847716a4168422d81424e440d8896482632084152412b825654ec9be404388aa0d64429814303a20464021842d026105567518e1900820552006c893001900c62248030844f121457a40059e4e0006222827b180a0014000833483df01f478940898a4a149c98b91e4807b00f4044400d888a003203ec44500f907b61578bfc83c3157412841c78852071a0e7c52525d1070e3648018837f49a400c41af88ae089a0cbc32d0e6d0646497875d0de6154a0aec2ad1e3905567a2815d1e3505461168f12827f2a0c037412d845a36ea091cd0918a20a8c683411b927e09945ba41118b422102084cdb11e8a203c78540fd9e9219e41398db11e923f245f391b8802b00542c34007800e162a078c0072895031e0038fa2818b001c7af409b800e3d7204cc0071e79025e0038ea6810f001c7ac406f800e3f8a034c0071eb5019e0038fe880a7001c6da4051800e3c32026c0071c8900ae0038e82804336bc9a68daa802b2fa42c240119e3e001e22d802100323ddc003804d002200ac00a401180221174003404d80225144003ce710042116c1308011009a02bc00a807308b6001c0518403225a054c8c4805300a23db475695f31ec9014600a804d0022100c8c48439004212547b68f7904f6021a003c0070756014429580af018e116c06f833700ce2264775806f066201a2037c01129860052033c45b0022031c19b800700a2013405780df222e05fc00a91891d5a3db42458650800f01440638011002a462421c800700ce01ba028c0af018e116c00880df002a4624028939d23ba22647978f21010a3d8a028c0af018e116c00880df009a00548c480511e4a3ab47b68f6504e627dc91b8f3324de3baa033c45b004200640038f470cf63c6a026cf13009a10e4010845b003201f47bb404d809a004471180d1066e025a026c0f1018e388c026809900ce025c1d582551ec901a612a8f2080cf013404c83ab0872116c01080191e463d8c7888f7104e6091ca55912f0fca0fcc285850906da019c24687fd0385013604d804d075610e4789809704ea3c92026c09b07560084008804d194a10e422d80191e463c447b88fa703be01a411d81071dd6140c0628f7281370084057845b0032001c7a38f0b1e8244bc124809b1e921474062c19f15d9026622d8439004200640038f471e7e01be7a0931100de21ca04bc45b04c20082043c0110cee0b1a010cf750022014c22d95531ce2021c21c8a01010e02bc051845b01be021c00a802100a6011428683ed002201cc05180af08b644b41278051231205447b6811b1eee114448f8561012e25541f3923509b6119c7bc9071170e1ea2010cf25002a021c029850d07da0114a428f1323fe1f1ca9a801108723ddc1228561231213147b684671ef241c40108f65052e1414a76811c8043091425e895526760082019c51d0065021e07880531c46004422d9553010e39c47928f6d2bca165c1804085801e3baa029c0071e85010e144811129b900ce0cf8556800f00cc22d80191eea116c008804300660064029801507fa01cc48f84b3013203f40788323000e03141908085021206dc2629467057d021604f807307fa247c0298fa7098a0afc6b68149036e3bac285891b11ca0394755803505860212003c45b0066006402180f1064603f4062800723fe1f2443a8366800f001c788410982aa4c4207ec01128a20262078c01123120052065ca011e4102660088043002a026403983fd0066247caa7809d01e23adc9fc9547056d0266019801108a228cc2fd83fd08b6006402982c4808700cc0f0804304ce0042021c0cb018e004422d803300320314021824f002a0ff40398561123e56fc9eb85c90bc6026426d852b01463de490b85991e9633b4ab1824d07b9026600882fb2a0d010e06280c70022116c0198019002a3c4c02191ff099a1f3c3da86131ef20ff4039891f08a2014c04c80fc8197031c00a80c501963cca07ed58927fa3c4a065c011052e530a062c415002102663a984c50496025a019c011079600cc00a408781a20042019cf6501960044029845b0066028c043828501bd021e01980cb0132021c7b78f271ef607bc07e40338022014c01982851eee032c19b80cb08b6037c062817f27b1031600893a5013212143288f6c8067032c04c808700220ff422d8f6f1c4a3c9c7bd81ef018a19ecab88033024639ca07ed5710a5e21d2065cf77018e00440658099062203f48618e7100fa)) (q (ReplayFast.packedGroup 6 0x18c79295bb008e1592068c01908aa1694236840b1b7502ce98b863a805b00a400c804b0b4a115423683ed0602010c90a80d5016603443a8875701c2396407280b9007e006406a861b015e539c90385c9026e0f0c10988550a060a9401640e5894613ba070c0190b4a1154236840b07da02bc0b540b38c36481c16380e08053012c02a8e2300ea00a47928f752b7600fca4281df1e2500a604e80b3015e010c44c88e108aa068c15b802901ca3ea47938fef1dd6062c7be40e58e7a3d9477582b31e6500a622a8751005208ea059c42300e900a653e8a71085200a203ac2e300d1015671180d500d1012e021804b007e02cc00c844b1c4609d402a939d113203bc25181a50b564bc488b855b02560fb4072807504d23c8a03aceeb00fe110c54187e3253e01d42ce40ef8c360064225809d04264e7402a95cd022218ec903819501de12644c1847d151216c40a090f90aa21a6c0a784fa8223186c00c844b013a084c2e7904a81c34c5c82540d18032112c30d86652096094490340b38096388c02191dd00d203547b68f7505e23d92042c3ab1f59013e0cc8429155245e40ec93ed0286055c0598adc8097010c0258019009e03549ce80d3113236e46d680851b5d013e025804f1afd02de2d58280809f0064225861b008602bcacf830d01ae38547108e29009e0e9470b8385045a084c04181d3158a06c45418b7c8107149c05c404f9c420064225830d1c3e141420581bf0b22014454180b7112a013c0bf85430dfa481a027c0190896567c714830d02a6013c30d8083240d02e68258b15240d020e09b871f024a084a028c153009e0064225959f0c3602840768199042644240e394190b76412a025c2d301a202bc026808301c2026c025813f075600440378eeb0886143c309826d1fb23f2c3ea80b88097026c021840d090a054c1d5801100de021c15784430a0a012c063870b1115012e938804b00a1034602191dd015e01a422580d1061a0362068c30900d1020e068805280873d0c0c181c90106010c00c85a5287e3b2400c803f05ee0fb413c8855008e0f0a021c183010607240218379030248ec30d801908961f1cace85a505ee50fc1f690d1044e3d32021c1830106072400c85a5287e01fc225861b015e010c06c89a70562084c2818f510032112c1758f64808700642d2943f06f2112c06a80431c3e3bac70d850b05d5010e00c80d506f2186c057832726a6010c0d58111026e38a2044c3ed163a0362041cead0392020c0c18089014601fc05780d90032087ca1f8591049a0604775923b204a1f340ce8f62849b186c00c844b0142084c281827f1ec9087e10f8f4f05f63d3210fc0af08fd022600c844b0c36095c1a0830f1f9e409477f40838106087c0e4818300323bac126808907da0ffc7a782711e9902260df85911eca166c7b640838392060c71182750c36006422580a104260eac79280891e263db40318443010509d606a8018849b186c00c844b07e243cc42a90c11ec9087e0e4803f0306186c00c844b04ae0d047758311043e093413a8f4e849b093400c844b25e20fb41a0861b21e6215416a43119c4208649a98e1683930724756430d88164bc217dc50504ff122c868827f24b90b9e2c881be84ff16441f681be844f028c9e583ed26a628540d582268393060c00c81c90b4a0bdca1f840b1b66006417b840b07da09e442a90c11b6e006430d82b111a635ea0e4c1830032112c30d82e703920bec18681bf0b220c447b241c985ce060c187801903920fb420590d11b6d072618780190896186c0df85910392035c13f83118916444c7c2818f0b92126c3e6427f87a609fa0e4cdb72bb6140c0e48da4861f0064225861b25e2095c1f6818121e656d2186c40b07fe36ca184c0d71af50bee1a092f1081636ca125c0190896186c903824b20950b9e0c182d300310b8e0698dba85ab0b5427583c507710b5630d801908960274160904a84f3115417382f708520b520c1cf4303063dd20d4c3f11fa5060e75682fb04f206a40c1830905c64342184c0a300fe02bc06c80af04863d9217dc2790352028c05789a28353060c03485a504f206a417d83018b4a50fa17dc45505f63d420d4c3010b4a11547a88f651c460ac404e80d503520efc3108f25132e23fc540946a86030d047b242fb87e2430442a8861249a12cc21f80630756184c92f41839d5a3db40c182fb0c523d9217dc069030609e47118f6501aa0bc60318b831e490bae1f882a5083909c60de87ee830709e40c1806900fe028c05780d90487112c58e83ed25e1060e03482790306090c7b684430896018c2d582eb1dd6143c7ed4243853601fc05780d883530bac775419f87e210fc01f806323c600cc24286fd0782217442a89f32052218405a847b249a09c425a8631139218d20c1c18300d23c9406a83411c35060e0c182431e49060e04b8279009a01bc1f882f10352067c06381831dd50bc688b80510722415406342eb84ae478c311842e84f309e46dd42e78b4a112c97982e387da0bda16ac3ed21e509e603482d504f2035c12942d5971a01a2168c2570342109a144c59f0a2e11542c3853514d109e616882d505c609e46f783ff05ee0a246e4427985aa0b4413c8fbf1e36462412a427985c60b54168834104f10b8e16a82d10146553216ac06905a72e346dd42d180d2) (q (ReplayFast.packedGroup 6 0x10600284171f09001600280031b7e01040008dbc808300146d98069008203e40538db70b560a046c9902b000646146df40a7800636fc2898f84800b01a400293d500523ddc034800527aa02cc052cf251ea212c47a1404b80023dd2002c091000602cc05280a70b92000c05280b900d2001405584b11e4216ac0258513247502ae034804101f2028c79f8f1b0b5623b43ea87c901562a6c0c693491e5502e68898f851e8e432478d4005814a03e405180b902aa12c400240b98006029e7948bbd1e8d02961e580031eca063c7c287c72052461485f8f288123000c7aa806901ae0572041c60f0c2247d2039c6711b3d01c61d5839280ab000c7e04051800637c2025c181031a12aa024c675054e4ddc64240438cea2872009c0390882141487880a7002640c2001c029000601a4004c40505ed000e0148069226e010c001840508964bc4a1a40038086028c0148069041a44dc20280af0092012c0018eab1e463dcc7b18041014a1f3c4f980ef27aa101c00485c9090a41bc03882e71edd00267b993d5048e17248378f6e8007010c0148069226e0024039805100e600a4034913700863bac004805500060982039c043015e028c02480d9001200a403480430092083489b93d5080e091c2e484850a0a01cc7be95d91d5d01ce0398eb30e1e3a7a039c505088649742ca8a011f35002622180af005201a402180a30092012c89b8ea9008202ac3e380091dd603640248043015e00a4051804b048e032c7b340718082497428583171de101562038245009f133ca1f4049808600a4034820d226e101422580d708da164402780491dd6142c0288eab1ee636e4020909d0dfa1c0c903826680a33bac2218a830012421c3e3815e80933db4021804f00d200a4202844b08da164406b820d226e14140288055007202943e690570a8212141e480491ee901562258d8f0106087492e40518a0a110c0ad8029089611b42c880d705e6014401c80a5213a1f3438190570a82121420783c900be172408e8f1880a3363c6e08041052d013e0348029080a112c9788f64808700a4027817f27b20154027802900d208340578e2100860142027c05500e23db40148069226e01cc0698eeb041a013c6e081631d65013e0148069226e01cc77584052742034c0488a83017222549fc8497090a112c46380d1009e058c75740d1809e36f205cd029204e423c9538d8e81233d8c75481631b6d01ce0148069080a4fe425284971d6e4e8404e820d08963d940398f231ee62b740c282131ede140c381867f144101ce0348029080a08349d093f9092e3d9475b844b01a601cc6e08f9b00c606145c18f7c80e700a40348073080a4fe424b8eb7089606147ba4083809236f2039c029080a4e847b28eb70b9257bc44e89f320de3c92038c02900d2083489b80af1c4237f4714844300e2074c7758a8301ce25c43f990270fb222549538d7b27aa101c1e584851c3e06b446385951152253c71284b3048a0b12038c02900d2083402a8e21015e010e02180d91c3e38a470a93d5080e091c2e484850e1e3892028d137009602ea027c09d0c360492025c3cb01b1012630d85a68087112cacc40299e8600a40258073060201141a0804300923d9407d87c7205201c47b64049809601cc18080511b7200a4028804b00e60d040218db70cbe3baa021c043009601cc180834101060ffc7ba81410142445429380af017203b4050856108a20664027804922620904109815701221992041c051015e00a405180d900e600a40228051015e090c0418eeb01a2018c7b282bd1ed9034602283ab1b6e0e846dc8da508860c92041c0af005201cc121804b08a201141d580431eca3db4221850501063ccc0c9832481073db4282844302b60cac0169485023a3c4a039c029015e543c028c04b008646240a98403048a12f4028811900e60ce41a0812b1e8901ce08c80510096010c201856112aa01cc05091290b7202640688f450282020c88a4119809600a402891890132035c12a8f1a81a3054c93881e880a3012c8c48029008a034402881191eca03ec09787c6825706fc267812b163e481a095c61b08a204960ca920682330d0409a40518096010c01480d1026a462408c92990f9a415c7ba814100a23db479984631ef104668948f6481a3012c021802901a20464092812b25321f1c8c48f65025f3baca768f6c82574a643e787b500e616e40ee918e824b03447924119815e028c1a080de81a3189c02584030ac225540398043100e462412783a9290a059c06b80af03a604fc60c4003831201ac15e8003025d0226381829080973d0c02580d1003200a405180af0232169404495c4823300a402580a3015e036406880290032112c125941d07da24a2088d23b02ee36ba025c0d10052010c0888f3b0032102c17b844b061a010cacf861b00523d0402580a100a2020c109404b80960a12088c01908160bdc225830d2b3e04447a692990f8e3d5c7a7889f29da3cb40288eea8223006406b8bbd1e4903be05780a301b1034601480d104a503965418f6c81c302bca8740d1805202cc7a180af163a0e3c7a840b381ae01a2025c26b1e7d012618d811902e900a60148f42808f128c580402d81da016c0cc82c324e2506c02484e708d900a6021804b08aa4854014861b0032169423683ed005a269c1ea80b301a2) (ReplayFast.packedGroup 6 0xa42010c2e105be0b6c8c181ae801f079c00c809b0cfe0042000c0010055002e0e588fc800b2dcc3b48b70800739c4000c00b1eca0004001806927423d0a001c0ab009609cc00786750c1a111401085170b3e000c034844900ea3f2408680050e1a01ac3ea87db0fae1d0c4dd8a1911aa21942c28631096601249268913117a4c2a010c0031ed9003602c82128007000400191dd0195000e055804b00d2032c00185af00020084007867500661bf40064021800201a40698eeb014e00846d684431d5a000403480cb0a1e00840de93a1001e189c028860d1b6202841d5934d00c236ba028c05100433ab428781bd000201a406593a1014e003c31387f704321f7402580211e363cac9a68108804301c4007400380d2000406a8f25001e000c3068055019601a4000867504e6015c3a28d9f000a23444dd916729de034c0104057801e000c30680550756032c03480011d5a110c02b8fab00c62a0c03040638006003c33a8069019616ac02a800101a6044c6e0819f1ead015e007934d01a6025a001c05700aa003c0018f291efe3c5c33f8a6680af032c000800300ae3ca403192371505018e00780031efe032c000934d1e6e0e1433f80b080ab029c02a80cb00d200049d080631e164d340394055819601a400093a1014e01540f580690002003c31380d30212000403480cb27423c6a039c0d300f9018e065806900024e8402a40619dd60bbc854400d801e527c00688c2801f012c13d800f00d21114039800100c2021403180b50faa20447e3408581aa36b2030c04b0152003a014c1a91f7d003e0348f130002035402b8f7501a600a406585ab01ba0364042806101aa034c6d6809d0052032c06a849501ba1cbc34e80d101a64d342d5805700c237341d29237015e035c00740d18d321d92057d1170a964d3406a83a5015e00a402b8295246e034c04e83b30892242c276800f03e2076c4bc82070572077454181071bd502164cb8491132e4c5ca1840618196037406a805701a600a406585ab01b2265c04280610aa5021606a80cb00ae034c01485ab269a477491b80af092a0e9406c8997013a034414a872f0d3a021429d89cb059e13ec16b82fd12fe12ec3af82b903e22a0c7fc408581aa032c02b80d3005216ac88b91dd092a03644cb854b0e5e1a74070809d01be0b5c04290ad02b20ecc234850081c303cc25f40df81aa032c24a80290ebe027402b80d3269a477491b80d1074a02bc14a81d1268e037c4bc80e50571037e065934d0b56035424a83a503e23de2068c495074a3e2406c80d101bb187c38e863c81b304f40f285d904be17f42b1820a81a312547cd85ab132e0344a1880d7932e12542d5872f04021a7431d81f10d320642068c5ab0bbe26e42a983b308923af477982191f25032e0058f648053447c01440c7932e154a042c961041101665e98585009f148437882128017000c03480010196002c0428059081e013c0b740858016032c0538085009601cc6dd8f251e86043411b85f10a0a40247b6400b80e6031c0058dbb1ea20fc47a1400b8002016406583cd0b92029c042804b088a002a063c0cb014e0214025844500e600040638059079a1724005c00b1e49032e0538085009601cc03483ed080a031e7a18001018e36ec79282371f92142c3ea8eeb137655bcabe8f32818f3c945948f12810b0214055cf25014f01a406a8000810b029c055804b00d200047e487d50fae1f7442b87c310ca3dd488b87411e8600fc0428f6d01720fb41ff8713078643041e0911d1ea208bc2e48ead090a051c92680dd28de54ba042c4450c32021205cc2f700d102ae789804b0153029c7e481390fa9029e0398dba81431114084919f046e36aa04bcf9b1e32203c6e0407d81fa3c6a039c00101a601a2005c675001501ae8b98fc880a719e4a2f40018002388a018c60d00e500b61f883c2800b018c1399334800300c40538097015644dc0008005005a1124029851729b2289403581371f8501ae28b921502ca084a029c097014e014c0554031800a00b4055921500d600e404b85a5000211240258445006201ac01c807d009500c60508523006223f417b9101036e0fb484391d902fe051c0ab82f4812f00140704091926a28940bf86fd010f02a4810926080d700146dd400180023dd2002c003019603140f7806b0172093c0658005100e025a035c09100d6021c06b84450196001404b8eeb02a609ec93880c701e242f405a40878172093c06580d1100e021c285868d234e47ca043c0cb010e035e06583cb147e0262068c0cb000a025a065c0d70173032c51f80b8819702e41dd80291eed02e605180af01be001405980ab226e0ab402a40b39d3e44dc78d40ab800a3ab2053ca3f009501f620b80fa805b00b4025844504f60852029d1371f6d00b60298db9016636cc1a08db7028237042ca8505088e02ac0538045009633940758eeb1b5e00b403e8daa8003000402540b3809600046de80b30096029c3ea87c90156032c05c8db88197066c2d581a7022102e66db8505234d029e0538dd68167461402540ab800a3672053c005226e363a025c0031eed0016001800500963dda002c069000a029c7bb8f430e8208ac0968f12814f28fc7bb40a5823601060408c7c800b000c7bb8005015e3d440208f4308fe0292020c06900823d9400295b702a1)))) (q (q (ReplayFast.packedGroup 6 0x2212035c09f02f5000e035800280c3027c03040b183c6000a054c0a9000501ce0588002806700cc001400f80e6003a057c09f015d002e0058002809f027c0274157813e065a0aac09f0581054e039899082a3027c145414f813e099201bc0370005052ea3380028293138c001400780e6001a0a1c09f02f904fe04f8240827b052c001409580e6025209ccb5d000504deac88002803f007c001413580e61d6a098c09f076504be039903a825b027c3b2412b80e61c52092c09f043504761c18002823727ec00141199ada000a089d1c100050446ad88002821b027c1bb410b813e0daa084d2bd0005022e00180730115041e54f80028207240c00140fda7f6000a07dc09f067503d604f832c81c701cc07140f39d72000a061c0c3000502f605e800280ef01dc00140f188b2000a077c073052503b6147800281d70a3400140e780e60e92064c073074d031e0398f8a802301cc00840c180e60972036c06d000502fe0398258806b027c01a40b38396000a03cc0bf000501c6060800280c71134001404980f2000a023c7cf03ea1f2a004c0030192031c6dd8e230012000c0398047080a01242e483bb089a4bc423685910b62018c02f840f090a3d9403880b3279a3c8a038cf651ef2291c3e789f320de3dd2031c003080a1134236859125e2011c89b80490b92018c0388eaf1ece3dbc78a818f1f0a141411a901f0206496a038c00300c61014226846d0b62164497891370092172452387cf13e620040388ff91ed63acc78c8505046a407c9b981f280e301242e4867f2069018e0018073080a113423685b10b224bc402380490b920eec0598f9b1e4e3c840c7833c808f01cc202807f014601243a0804701ba0bdc001809f089a1014a0e804900c60b14132932b226e4bc42368071030a169c24b81cf0c6e136462781f71ef101c60d680bb172e2e7c15a8b9880c7027c00180490bba175c2268405283a44dc0b484bd00c601c40c29101015e06b405d80a9173a1bcc5cf8b990ed63de2072c0731e49004e0098f5481bf3ddc33a8f7480eb0dc41ba80750629033e03982d9136902d634b862321f1012604f800327aa1134202913727622bc41e683c9002e129424b849f01be0834072819701ce0b2ca2c81ad0176027c03982591b7602d45c480d9019e1674945804881cf10141e4849f094a037c10680e5079a005c57893b1226e4f54001809f089a065c23684e509ce039c0a482411ef207dc7ba8cff19ea18ac68240e780e636ec0d680bb04b20362072d04b01bd0386199884f2441037e20280df238e0f2206fc003013e10141e4849f094a4f546dd844d08da0bdc27285b109ce01ac0cb80df1ef202747ba81f716ae020462740df80e6101457893d504b1037603981c081b32e245d480811679033e039835527d60d5a006c003013e11342d08517001901ce0398068819b03d45f0817317f501d63108074815b0b6c8a3409d83fa02746a987711a9d02763b5877d1aa1025e0fd80ad012e1e1c3bf8d34812f02b469b878d1ae1021e0b6810a80e7033c001405d868e0be2023c5e104b1009e04f80030a46072c22b85a1268e0c9c8e088cf06761884a23807301390086001855d0a56009c0678020804f009c021c003013e00cc30e845707aa145c04b40218006027c019860b0b42115c28b8047004203346dd803f00aa010c06c8485229a2bd437e817f03561cb400684b300ba3e6c7948e151e4e19c450e405d800603346dd92e5010e38947a9805d1ef5021e57a817f229a1bf47bb80871c45010e251804281b3388c001927907da27ea021c0030066182c8a68b0115ea1bf479b8e171f523e240bf80450085008604f80031dd6115c023832b06260adc048802101f20bbc02a81ab1749024600180cd1b750086001851700420fc406480d90602386c7aa8f1d01223a9206cc00325ca3d4a010c31301b21bf4010818701ad03662d0851710fe035e02a8e228043027c001807f0066115c1dd8ead174a32c419686250b7a17140108cab059a016c174820f041601dc4b08cdc808f000c7b28f6d004e157c04f800306d655cc026402780d2027c0518eeb06d6011c06b92990f9e1f1c3da8849204e3dd45c88f330626058428a802681af035c00140478006031c6dd804701af033c79240c7819a000a023c09f06d60eec06a80d70b92027c00184590a2e16841938621003e011c49980c7014e265c1a787330e5a08043908209051212ec4cc81450b09035e94c87cb10b22b6c1f693ca81ab01fc14d83a904b256ec1668c46813f027c00140d3883e10a412440d18366214412040cb853a31a2047c60d011d031e0e69394816b0a0c19440b1813e0b040e385fb281e052a057c32d102902ae2d795028153027c2268212812f025c39480a78b56031a050c26f0a5e04c204ecaf508ee45f204bc2ff0892145c10980d10769023ea7f8a2a80bb10f41f8852f00b9021601f83f1285e0f6c10883c10786085c244400f801e312203ec07d08d62d0a03ec07d168a1e243c78b4713aa2d0203ecb490f062d1203ac6050ccd01ce0d0808e80e316ac24f822325ed01ae226809f04c9018e1fd85d704c645d2000c45708920002030c37f048100160028b7480b331f463c876918f5015e03480558192000a028d5bb1889012e34a948680930e942bd8ca08067027c1af402b8cfe) (ReplayFast.packedGroup 6 0x24400480630ece02a407d862318ea030c07281db008100a60008033004e003403d80910012018c3b384290de647ac047846b021a31d409f8061029613cc07280450196486401483f10e063d32047c02700f632e467e878719d101d60bb8c6e808344d406a40318292075c061400d804e01ec00684f3001a11ac0488031008a1dbc6a6804116e9009e0198767004e018c03a407b81ca00cc903807a811750fc26c813c810f039403dc67f1ee9013e14f80e4809b31146248783189900ce0488767009e01342d280330ec60394add8c4f18921dac626404d809a013c03d803388d6024403187670b4a13cc0a7803280f711ac02a809100c61d9c0f6837306de030c01184f31662000407382c3069205d405d80d8809f01340318767009e07b41ba83730206030c04880e50ece19340ed86b7226a56ec02f8c7d18f61db4637405f8122039402a80090cf23c4c7e08e5720823f52027c001009a015400480630ece013c02f811b029e03f41f684e90046005c072867909ea3f047f88e5703b604a48688eda809f0004026805500c61d9c006811b029e0dfc07e84e90046005c07284f509ba076c0948113035a02ec114402b8002015404880090ece388c1a28021243200aa026c0630ece009c017804d009e017e0e28086809f1d9c0138063005e0034026c76700c600bc013809108d61694279803381ca00c401980450ede02946a6404596e6352c0408c7a80671e141518779190500c62358091006200cc101876b02f500ce694876b1a5500c65888b690102317a017c13f009e1d7a013c3070191007e03d81ba802b00240108f46802300040bf84b8801f32ec118400d801a021c3c3877b1ae900360438d390eda34da000c0e500860034026800101160044007809900be127c1e885c9013500360b5800d011e00540b5800d25321f3c46a801f09e2011200fc0111eed003600480111e8e00240008fbf02d6002400680450086291c3e788d504de00c47a04015802201140008014801b007c02b800c803f0044022800101ca005633f8122801b000400880450ece145c021801502b20034054813709a2182c8b286fd0042010c0008e3b145e3efa00dc34d01cd0056021800901c5004602180530b5600240228767015604dc1a080e5002202d4102802709d2005405b820101a6044200ac5ab008a08140b8876703b604dc2748341016a154c214801502be1a4c8c3864d06a5004605585ab01e201143b381712022004400d813f00ea4e1404b401b8066145c00f8621014d004607280ab0b56002407880f50e660044019862115ba027c4998997224e0d3c00d802f041e02da008c0ab0e6603c41a080e5001201143b3800100c201ac07980b7002205740aa40b78002035402140278b5600cc28b801f004e12ec3108721014d02ae0728001008a1d9c07385ab015632dc65c87890f061ddcab58cbd0e7232fa055c04501070e14799400f808a010cadd80bf001d0116022800900d101167a180571ef2000404580e51c4614ac02295b307da020c7ba404580023dd4000808b0086039471192990f9e23540108f6d1eee037c022844107e23d44aae80b0809b015c026402b818e3d140158f48808b0114047406f80d201b60048f428003000405b806880cf04d40f68cc50185010e0488068800f018c06881b307020dfc00187590206186c08e817323d5000600085ab00d1000600080690012015408d8f431c460fb49b140018e5e001c000811b0682024402183ed00ce3db407280091e863d4494c80ab20824414032843b13721f1c2148f130b924362033c0d700031ca4033800703c20002029c05701c5000600c872900de00cc28b800109760592003c71d0e52152408e859f0eba16ac003401180ee01b49148ad105fa01fa003c01101ce001c03780c500a6019a055d279090a02ac047855d014602a408e887f0aaa577c39a872f0236048410284dd2202042c0e781aa824302ac7bc408f81463db40108090808b4a643e385ab0089020e04880a300424a643e587c30f8e218493c87b30d5e0eac7b28f6d1ef216bc0228f7729b60ffc7a8806529a210ec1eb83d9046611bc04194c123d1011602283ab011e11048b141118012154c05486b5013e07fa013c51702c100862d28e230042048408984b301ca4a643e388610f9e27cc18081831eea3d44a1792411eee104c0138111050e3d920c1c12100c6002c02192c882430fc41808f508043046c1f680e500420ffc96481212b7604ec7a84121a20a172493c848525321f2c3e18f510f7208440a3822f21c6048203ac07506e6052a0c0c30300fd048e33c8f7a8197048c0c080cb1a4d060614f82a118b105f6110830b00fd05ee5b5808118c505de62f878718f503be5ac8b4f05462cfa060c2d905ae03ba03fc07f018102fe03f80be80db01b46dd4085a0820212039c0f100e5023e33a808e82e7107c12440d18ece0342041c60d01050556078815482e303c4168407585ba01d20b7c0f10aa1005607890f88003000400a415181e2054205ac0f10169027e31b809e82db1e44616416b80ae388a0b4c0632839059e078866882c703c43324161800216120afc0f10cd5013e000804e816702cc55e415d8b7a1792085c42921ca4402063c0c700120042021c10b0085038e03f80e2813703140b8809a82b3022c04c409f8b7a)) (q (ReplayFast.packedGroup 6 0x804008800e800b01a40488003001a1d9c0158007002608240088201000a4224007401380d20034001801700122212008c001001a005c3b380030532001c1a5806900c60044057922904120aac0614011800201a403180030696003400b87670532001c0a98303015e0822006c00300220d2c003800d01b648a40098068801b00443b380cf000e000c1a587310e3e18dc98b800d00d2018c048812d04ee019c0c08b30801b0064006811c802301a400d800700061d9c031801d003e00449fb81db215a09dc0748b31018202b406140118022003a00fd1e5003b001c00d801100c6000c3988767026207fc00740118122018c0018767125e370c008800515a203a4098401b800e000c398871f0ece006408e861b209600360748072800f001c006801b0c36058c03480030012009200dc01f00d1003603480e500061d9c00e909b005600040348007001a039400e87670006426c08e8577023603b40a683790aba03ac02a8043065602fc06e802300360d3c0d6805101f244c403e80270f1e3122013cc550d16316a011cb9517321e3c3c48b8f02562e6a00ec02700d2002400380f100061d9c014811d0062008c00e80010c36059c398811d0012147c049857f17f216ec8fb4029808601a400480d4804f039400080030ece009c14c8069002e03dc37487370d8200bc0b6800d000e010c07880290066066401a803704b60b5c0159088806f000400187670532005c07b816d00ee0b8416e80f3028a075201ac117012a043c0924033800608940939017012a01dc061402f80061d9c1a68375025e049a014c029005e0bb2013c0690012001c001861b02ce0096128904a801b01a40038767001a0094013800f0066412c30d808b125a058a019c001000e03c4001876702ad009e000802500d20154004800700061d9c3748737004e0072017c2a304f900a66248c39054230fa013c00106f20f72012c06900061cc400fc00900860354072400f801e32fc681878b19fd0036000806900aa0f743b3806900060d1c0bf8009000e02cc00e8017001a1ad40138178801b0004001800700d200243b3834702fe02cc00e80f1001a055a00ed04b04a20afa006c0010ece01a400480032b2e0d1c0bf80b3071a056c067834b06561a7c35f800d020e0b941818305003a340c67a8ca32882313a00ec01d003e2d4c65380e119a5007e15d882715321edc4789221169a2b54657401d992e327c0469220801b000c1a3817f01660e340ad834b00d2001c021832b0ece4e5c02e80e5004603cc08c8013055604bc172801d003e2d2c61d8c9d0202003200fc01f16a6310c07f800c803f0aec413882d0f6e42549108c0f24222d3200eccdb1946313c082800d846a3a72003c04300d2039406e8007001a00740198c4f003e1d147bb401f80aa388c0508f708027018c009401d80a60154010806c80271d9c00940178002000c3b383648027054c0fc80c2801b1d9c0018dc3125e03f4024805301ca001c02f95bb1891001e05f80428007000c00383030ece03240028042800f01a40048f43002e024402a8e23001a039452387cf13e6000c1178767004204ec7a7800703664fdc00991eb00763d4a003c09100aa000c01080630ece001a00bc0010122003402a8009000608bc7118f4d02763cfa006c09100c6000c3b38049001a06cc0088149027e009404b4011829e03f4017400d82fa02c2003c13f000b0b7416b807e8007010c002800d0006001c0088c7f0f1631ea008c7810f0a31e2003c00d18c2318c3be8c5e80070014006809700a61694002800d03661d9c031806108d60344020800302960394065808102920b5c16f8009000e56ec56880ef1662012c0b781b905922b72002c001001a1d9c0738005008601a402a801101ca005c014846b0272162400f84d12b760f740668349035a4c7c26f801c805302e40084017802201a417b80010ece0dd40978135019e5194072801100d2015403180050086039c006846b005e00a401a80f30046005c01b804d13de1344094804f00b101360b38ae9226a56ec0264059835a08fa01ac01100d21d9c0318375005e04bc05e865d01f615fc034846b001a13ec0008011047a0394034805500860034027823f035a045408f804d095200d4add81e50285013e00083dc805301240a88102804b11ac2bc810880230014034804f01ca1d9c3b18043001a07b4081801100be56ec02c4011800a01a40318767009e039c01481ed01860094011876300aa0034a228b31263e287c1a480110199013e9038029805201160008f64805305ac02180e51eea00e433f8088800b010c00680290082001402c8079010e070c07280338cf23dda002c02900820034002808100660272002c0410ece054c1828079000a013c5b08b630ed22d92020c0710ece15f4035403388d6014a014c00d009a00a4029876706e601c401987830eda1dfc6b981d7027e00bc08e802a806701e40198d1b009e35c2019c78919f900a603c80291a2a013c6b240298ece054c1828029010201e40198d1300a6013c2da40338efa33a2014cb5500522ddc3c48b7280531dfc5ad400d801a01a2013c30702a500363b3800d004e023c35b80630db6169416b813e804f00cc013800d00f600a408e8041008a34dc0008767242d011603a80fb008a0a7407240459a221e1c68c4041823a) (q (ReplayFast.packedGroup 4 0x409d802d1fa208cc2438f6d07e22184002804508764eac4e492ee800300047a8400380ae0032000c001000a015c0038003008a388c523806f1eda1f1c1d5943900163dda002c0571c46000400283ed01ca01bc02292990f8e1f2c43087c310b22b6c97c86af090e00240329041027602143dc82330266003c8a09019200618549d5400f800200141f6806f01ca011494c87cb10b21f0c00487b900ca1f1c4308085026604ec11c90d11121002600080091ea100360108068801756cc0344009828201a2003c30100d100160b4806880070ffc03440019ef20014000808301c900060058f6d000201a4022800d0f9a415c3e587c30f9e20040b5809100061d9c00280e500c603d484b899f0072002405186fd0a0a16542318a9120b614fc7958ea102fe001c0938f09028e08d402383bd0079002e034809102d6028c00580010012008479f400b80d203940058679000200343e788490122000c3b380050e7a0394004816b0146008400a8f2b06f254042e9400d82d6291c048400b82d601a404880e500160c74154400b9e260004002806900c605ac051800d036a06c42d2800a801b0004002806902d6028c3b3800300c603d44cf9097000e039c5ec4007800205fc562864b00b62cd2002c001001a001c0018767000a1b0439b86e90026) (ReplayFast.packedGroup 0 0x21806f000605ac01f80e5008a291c3e387cb10b2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34060 : (runProg 6 (evenMask 217) (s34060,get4 s34060 0) p34060).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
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
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 42] [4] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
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
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [4] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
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
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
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
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h38 h52 h72 h80 h85 h86 h102 h108 h116 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6333 u16 16) u52 52) u80 80) u116 116)
  have u89 := (R (R (R (R Z6334 u16 16) u52 52) u80 80) u116 116)
  have u59 := (R (R (R (R Z6335 u16 16) u52 52) u80 80) u116 116)
  have u123 := (R (R (R (R Z6336 u16 16) u52 52) u80 80) u116 116)
  have u21 := (R (R (R (R (R Z7419 u16 16) u52 52) u80 80) u85 85) u116 116)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s34060 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3495,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z924,(R (R Z4358 u22 22) u86 86),Z924,Z924⟩,⟨Z1851,Z5190,Z1851,Z1851⟩,⟨(R (R Z2641 u116 116) u123 123),Z6907,(R (R Z2641 u116 116) u123 123),(R (R Z2641 u116 116) u123 123)⟩⟩,⟨⟨Z161,Z3708,Z161,Z161⟩,⟨Z1173,Z4530,Z1173,Z1173⟩,⟨(R u121 Z2109 121),Z5416,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2875,(R (R Z7133 u52 52) u116 116),Z2875,Z2875⟩⟩,⟨⟨Z472,Z3873,Z472,Z472⟩,⟨(R u91 Z1424 91),Z4666,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u108 Z2275 108),(R (R Z5506 u22 22) u86 86),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3167,(R (R Z7384 u52 52) u116 116),Z3167,Z3167⟩⟩,⟨⟨Z676,Z4180,Z676,Z676⟩,⟨(R u91 Z1598 91),Z5065,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2424,Z6730,Z2424,Z2424⟩,⟨Z3277,Z7513,Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3546,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u91 Z971 91),Z4418,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1896 101),(R (R Z5220 u22 22) u86 86),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u101 Z2738 101),(R (R Z6941 u16 16) u80 80),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3750,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1210,Z4568,Z1210,Z1210⟩,⟨(R u108 Z2155 108),(R (R Z5441 u22 22) u86 86),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u57 Z2947 57),(R (R Z7191 u16 16) u80 80),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z504,(R (R Z4064 u22 22) u86 86),Z504,Z504⟩,⟨(R (R Z1494 u85 85) u89 89),Z4704,(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,⟨(R u101 Z2316 101),(R Z5676 u120 120),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3194,(R (R Z7428 u16 16) u80 80),Z3194,Z3194⟩⟩,⟨⟨Z707,Z4228,Z707,Z707⟩,⟨Z1654,(R (R Z5088 u22 22) u86 86),Z1654,Z1654⟩,⟨Z2463,Z6768,Z2463,Z2463⟩,⟨Z3309,Z7702,Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3595,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1013 u52 52),(R Z4456 u120 120),(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u37 Z1972 37),(R (R Z5317 u22 22) u86 86),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R (R (R Z2805 u86 86) u102 102) u120 120),Z7003,(R (R (R Z2805 u86 86) u102 102) u120 120),(R (R (R Z2805 u86 86) u102 102) u120 120)⟩⟩,⟨⟨(R u72 Z335 72),Z3792,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨Z1347,Z4602,Z1347,Z1347⟩,⟨(R u108 Z2201 108),(R (R Z5464 u22 22) u86 86),(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u121 Z2979 121),(R (R Z7244 u52 52) u116 116),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u91 Z555 91),(R Z4108 u120 120),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R Z1525 u22 22),Z4941,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R Z2351 u38 38),(R Z5770 u120 120),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3210,(R (R Z7448 u16 16) u80 80),Z3210,Z3210⟩⟩,⟨⟨Z744,Z4278,Z744,Z744⟩,⟨(R Z1734 u38 38),Z5105,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u121 Z2525 121),(R (R Z6792 u16 16) u80 80),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3352,(R (R Z7764 u52 52) u116 116),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z88,Z3642,Z88,Z88⟩,⟨(R (R u21 (R Z1063 u5 5) 21) u22 22),Z4496,(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22)⟩,⟨(R (R Z2033 u8 8) u38 38),Z5370,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨Z2850,(R (R Z7068 u16 16) u80 80),Z2850,Z2850⟩⟩,⟨⟨(R (R u72 Z404 72) u80 80),Z3833,(R (R u72 Z404 72) u80 80),(R (R u72 Z404 72) u80 80)⟩,⟨(R u91 Z1390 91),(R Z4634 u120 120),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2259 108),(R (R Z5485 u22 22) u86 86),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u57 Z3111 57),(R (R Z7296 u16 16) u80 80),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R Z639 u5 5),Z4142,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u27 Z1560 27),Z4976,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2385,(R Z5819 u120 120),Z2385,Z2385⟩,⟨(R Z3260 u123 123),(R (R Z7467 u16 16) u80 80),(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R (R Z4324 u22 22) u86 86),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1808,Z5156,Z1808,Z1808⟩,⟨Z2586,(R (R Z6859 u52 52) u116 116),Z2586,Z2586⟩,⟨Z3415,Z7807,Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3510,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z931 u86 86),(R (R Z4366 u22 22) u86 86),(R Z931 u86 86),(R Z931 u86 86)⟩,⟨(R u108 Z1859 108),Z5194,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R Z2646 u123 123),Z6916,(R Z2646 u123 123),(R Z2646 u123 123)⟩⟩,⟨⟨(R Z166 u8 8),Z3718,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1183,(R Z4538 u120 120),Z1183,Z1183⟩,⟨Z2134,(R (R Z5421 u22 22) u86 86),Z2134,Z2134⟩,⟨(R u57 Z2915 57),Z7165,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z483,Z3878,Z483,Z483⟩,⟨(R u91 Z1428 91),Z4676,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u37 Z2284 37),(R Z5547 u120 120),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z3175,(R (R Z7400 u16 16) u80 80),Z3175,Z3175⟩⟩,⟨⟨Z680,Z4188,Z680,Z680⟩,⟨Z1628,(R (R Z5073 u22 22) u86 86),Z1628,Z1628⟩,⟨Z2431,(R (R Z6744 u52 52) u116 116),Z2431,Z2431⟩,⟨Z3281,(R (R Z7639 u52 52) u116 116),Z3281,Z3281⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3564,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u91 Z980 91),Z4430,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1901 101),Z5233,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2758,(R (R Z6945 u16 16) u80 80),Z2758,Z2758⟩⟩,⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),Z3757,(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R (R Z1227 u8 8) u22 22),Z4578,(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,⟨(R u108 Z2159 108),(R (R Z5446 u22 22) u86 86),(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u57 Z2951 57),(R (R Z7196 u16 16) u80 80),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z509,Z4078,Z509,Z509⟩,⟨(R (R Z1499 u85 85) u89 89),(R Z4714 u120 120),(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,⟨Z2325,Z5715,Z2325,Z2325⟩,⟨Z3198,(R (R Z7432 u16 16) u80 80),Z3198,Z3198⟩⟩,⟨⟨Z717,Z4246,Z717,Z717⟩,⟨(R Z1658 u80 80),(R (R Z5092 u22 22) u86 86),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2469,Z6778,Z2469,Z2469⟩,⟨(R Z3315 u120 120),(R (R Z7727 u52 52) u116 116),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3603,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1018,Z4464,Z1018,Z1018⟩,⟨(R u101 Z1986 101),(R (R (R Z5323 u22 22) u86 86) u120 120),(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨Z2811,(R (R Z7023 u52 52) u116 116),Z2811,Z2811⟩⟩,⟨⟨(R u72 Z383 72),Z3814,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1353,Z4610,Z1353,Z1353⟩,⟨Z2211,(R (R Z5470 u22 22) u86 86),Z2211,Z2211⟩,⟨Z2998,(R (R Z7261 u52 52) u116 116),Z2998,Z2998⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4116,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨Z1538,Z4950,Z1538,Z1538⟩,⟨Z2358,(R Z5783 u120 120),Z2358,Z2358⟩,⟨(R Z3234 u59 59),(R (R Z7452 u16 16) u80 80),(R Z3234 u59 59),(R Z3234 u59 59)⟩⟩,⟨⟨Z764,Z4292,Z764,Z764⟩,⟨(R Z1759 u102 102),Z5114,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2541,(R (R Z6825 u52 52) u116 116),Z2541,Z2541⟩,⟨Z3373,Z7774,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3661,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1148,Z4506,Z1148,Z1148⟩,⟨(R u72 Z2044 72),(R Z5378 u120 120),(R u72 Z2044 72),(R u72 Z2044 72)⟩,⟨(R Z2855 u120 120),(R (R Z7073 u16 16) u80 80),(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R Z429 u25 25),Z3840,(R Z429 u25 25),(R Z429 u25 25)⟩,⟨(R u27 Z1396 27),Z4642,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2263 108),(R (R (R Z5490 u22 22) u86 86) u120 120),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u121 Z3132 121),(R (R Z7301 u16 16) u80 80),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R Z644 u5 5),Z4150,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R u27 Z1570 27),(R Z5008 u120 120),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2395,Z5850,Z2395,Z2395⟩,⟨Z3265,(R (R Z7477 u16 16) u80 80),Z3265,Z3265⟩⟩,⟨⟨(R (R Z878 u85 85) u89 89),(R (R Z4332 u22 22) u86 86),(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,⟨Z1815,Z5163,Z1815,Z1815⟩,⟨(R Z2590 u116 116),(R (R Z6874 u52 52) u116 116),(R Z2590 u116 116),(R Z2590 u116 116)⟩,⟨Z3433,(R (R Z7814 u52 52) u116 116),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3519,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z935 u86 86),Z4386,(R Z935 u86 86),(R Z935 u86 86)⟩,⟨(R u37 Z1879 37),(R (R Z5212 u22 22) u86 86),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u37 Z2708 37),Z6931,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z176,Z3724,Z176,Z176⟩,⟨(R Z1195 u85 85),Z4546,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R Z2141 u44 44),(R (R (R Z5427 u22 22) u86 86) u120 120),(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u121 Z2931 121),Z7176,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z488,Z3882,Z488,Z488⟩,⟨Z1447,Z4686,Z1447,Z1447⟩,⟨(R u37 Z2294 37),(R Z5568 u120 120),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨Z3182,(R (R Z7406 u16 16) u80 80),Z3182,Z3182⟩⟩,⟨⟨Z690,Z4202,Z690,Z690⟩,⟨Z1634,Z5078,Z1634,Z1634⟩,⟨Z2435,Z6750,Z2435,Z2435⟩,⟨Z3291,(R (R Z7674 u52 52) u116 116),Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3574,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z992,Z4440,Z992,Z992⟩,⟨Z1958,(R Z5294 u120 120),Z1958,Z1958⟩,⟨(R (R Z2777 u22 22) u38 38),Z6956,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3775,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R u72 Z1244 72),Z4586,(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨Z2168,(R (R Z5452 u22 22) u86 86),Z2168,Z2168⟩,⟨(R u57 Z2955 57),(R (R Z7200 u16 16) u80 80),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u27 Z518 27),Z4088,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1504,Z4722,Z1504,Z1504⟩,⟨Z2335,Z5736,Z2335,Z2335⟩,⟨Z3202,(R (R Z7439 u16 16) u80 80),Z3202,Z3202⟩⟩,⟨⟨(R Z721 u80 80),(R (R Z4254 u22 22) u86 86),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R (R Z5096 u22 22) u86 86),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u108 Z2478 108),(R (R Z6783 u16 16) u80 80),(R u108 Z2478 108),(R u108 Z2478 108)⟩,⟨Z3321,Z7743,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3619,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1029,Z4472,Z1029,Z1029⟩,⟨(R u101 Z1996 101),Z5330,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2824,Z7029,Z2824,Z2824⟩⟩,⟨⟨(R u72 Z391 72),Z3820,(R u72 Z391 72),(R u72 Z391 72)⟩,⟨(R Z1357 u89 89),Z4618,(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨(R u108 Z2251 108),(R (R Z5474 u22 22) u86 86),(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R (R (R Z3076 u44 44) u52 52) u59 59),(R (R Z7279 u52 52) u116 116),(R (R (R Z3076 u44 44) u52 52) u59 59),(R (R (R Z3076 u44 44) u52 52) u59 59)⟩⟩,⟨⟨(R u108 Z600 108),Z4124,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R Z1547 u86 86),(R (R Z4956 u22 22) u86 86),(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨Z2374,Z5787,Z2374,Z2374⟩,⟨Z3245,(R (R (R (R Z7457 u16 16) u52 52) u80 80) u116 116),Z3245,Z3245⟩⟩,⟨⟨(R Z771 u80 80),Z4306,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1763 u102 102),(R Z5134 u120 120),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2560,Z6840,Z2560,Z2560⟩,⟨Z3380,Z7788,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3670,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1154,Z4514,Z1154,Z1154⟩,⟨(R u57 Z2070 57),Z5400,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨Z2861,(R (R (R (R Z7078 u16 16) u52 52) u80 80) u116 116),Z2861,Z2861⟩⟩,⟨⟨(R u65 Z443 65),Z3859,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u27 Z1400 27),Z4650,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2267 108),(R (R Z5496 u22 22) u86 86),(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u121 Z3142 121),Z7338,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z657,Z4158,Z657,Z657⟩,⟨(R u91 Z1584 91),(R Z5051 u120 120),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2404,(R Z5869 u120 120),Z2404,Z2404⟩,⟨Z3269,(R (R Z7481 u16 16) u80 80),Z3269,Z3269⟩⟩,⟨⟨(R Z904 u22 22),(R (R Z4340 u22 22) u86 86),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1822,(R Z5174 u120 120),Z1822,Z1822⟩,⟨Z2594,(R (R Z6879 u52 52) u116 116),Z2594,Z2594⟩,⟨Z3443,(R (R Z7838 u52 52) u116 116),Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3536,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u27 Z954 27),Z4410,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 Z1885 37),(R (R Z5216 u22 22) u86 86),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u37 (R u21 Z2716 21) 37),(R (R Z6936 u16 16) u80 80),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨(R u72 Z186 72),Z3745,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R Z1200 u85 85),Z4554,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u108 Z2147 108),(R (R Z5432 u22 22) u86 86),(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u121 Z2940 121),Z7185,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z497,Z4052,Z497,Z497⟩,⟨(R Z1470 u25 25),(R Z4694 u120 120),(R Z1470 u25 25),(R Z1470 u25 25)⟩,⟨(R u101 Z2307 101),(R Z5582 u120 120),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3187,(R (R Z7410 u16 16) u80 80),Z3187,Z3187⟩⟩,⟨⟨Z703,Z4218,Z703,Z703⟩,⟨Z1645,(R Z5084 u120 120),Z1645,Z1645⟩,⟨Z2449,Z6758,Z2449,Z2449⟩,⟨Z3300,(R (R Z7683 u52 52) u116 116),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3579,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1006,Z4448,Z1006,Z1006⟩,⟨(R u37 Z1962 37),(R (R Z5313 u22 22) u86 86),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R (R Z2800 u102 102) u120 120),Z6990,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨(R Z326 u5 5),Z3784,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R Z1329 u25 25),Z4594,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R (R Z2194 u44 44) u59 59),(R (R (R Z5460 u22 22) u86 86) u120 120),(R (R Z2194 u44 44) u59 59),(R (R Z2194 u44 44) u59 59)⟩,⟨(R u121 Z2975 121),(R (R Z7211 u52 52) u116 116),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u91 Z544 91),Z4098,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1512,Z4730,Z1512,Z1512⟩,⟨Z2342,(R Z5749 u120 120),Z2342,Z2342⟩,⟨Z3206,(R (R Z7443 u16 16) u80 80),Z3206,Z3206⟩⟩,⟨⟨Z735,Z4266,Z735,Z735⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z5100 u22 22) u86 86),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u57 Z2499 57),(R (R Z6788 u16 16) u80 80),(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3337,Z7758,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3635,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1038 u116 116),Z4482,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u101 Z2000 101),Z5363,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2831,(R (R Z7033 u52 52) u116 116),Z2831,Z2831⟩⟩,⟨⟨(R (R u72 Z400 72) u80 80),Z3826,(R (R u72 Z400 72) u80 80),(R (R u72 Z400 72) u80 80)⟩,⟨(R u91 Z1380 91),Z4626,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2255 108),(R (R Z5479 u22 22) u86 86),(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u108 Z3097 108),(R (R Z7287 u52 52) u116 116),(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4132 u22 22) u86 86),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R Z1552 u86 86),(R (R (R Z4962 u22 22) u86 86) u120 120),(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨(R Z2380 u102 102),(R Z5812 u120 120),(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3252,(R (R Z7462 u16 16) u80 80),Z3252,Z3252⟩⟩,⟨⟨(R Z775 u80 80),(R (R Z4314 u22 22) u86 86),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1788,(R Z5144 u120 120),Z1788,Z1788⟩,⟨Z2574,(R (R Z6852 u52 52) u116 116),Z2574,Z2574⟩,⟨Z3386,Z7794,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3692,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u21 Z1162 21),Z4522,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u121 Z2096 121),(R Z5412 u120 120),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2868,Z7084,Z2868,Z2868⟩⟩,⟨⟨Z459,Z3863,Z459,Z459⟩,⟨(R u27 Z1404 27),(R Z4658 u120 120),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u108 Z2271 108),(R (R Z5501 u22 22) u86 86),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u121 Z3150 121),Z7357,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z668,Z4170,Z668,Z668⟩,⟨(R u91 Z1591 91),(R (R Z5058 u22 22) u86 86),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2414,Z6714,Z2414,Z2414⟩,⟨Z3273,(R (R (R (R Z7485 u16 16) u52 52) u80 80) u116 116),Z3273,Z3273⟩⟩,⟨⟨(R Z909 u22 22),(R (R Z4348 u22 22) u86 86),(R Z909 u22 22),(R Z909 u22 22)⟩,⟨Z1845,Z5180,Z1845,Z1845⟩,⟨(R (R Z2619 u52 52) u59 59),Z6895,(R (R Z2619 u52 52) u59 59),(R (R Z2619 u52 52) u59 59)⟩,⟨Z3456,(R (R Z7845 u52 52) u116 116),Z3456,Z3456⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3496,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z925,(R (R Z4360 u22 22) u86 86),Z925,Z925⟩,⟨(R u108 Z1853 108),Z5191,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R (R Z2642 u116 116) u123 123),Z6911,(R (R Z2642 u116 116) u123 123),(R (R Z2642 u116 116) u123 123)⟩⟩,⟨⟨(R Z162 u8 8),Z3710,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1180,Z4532,Z1180,Z1180⟩,⟨Z2112,Z5417,Z2112,Z2112⟩,⟨Z2879,(R (R Z7148 u52 52) u116 116),Z2879,Z2879⟩⟩,⟨⟨Z475,Z3874,Z475,Z475⟩,⟨(R u91 Z1425 91),Z4668,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2276,(R (R Z5507 u22 22) u86 86),Z2276,Z2276⟩,⟨Z3172,(R (R Z7388 u52 52) u116 116),Z3172,Z3172⟩⟩,⟨⟨Z677,Z4182,Z677,Z677⟩,⟨Z1606,Z5066,Z1606,Z1606⟩,⟨Z2427,Z6731,Z2427,Z2427⟩,⟨Z3278,Z7525,Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3550,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z973 91),Z4424,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1897 101),(R (R Z5221 u22 22) u86 86),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u101 Z2740 101),(R (R (R (R Z6942 u16 16) u52 52) u80 80) u116 116),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z247,Z3752,Z247,Z247⟩,⟨Z1219,Z4570,Z1219,Z1219⟩,⟨(R u108 Z2156 108),(R (R Z5442 u22 22) u86 86),(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R u57 Z2948 57),(R (R Z7192 u16 16) u80 80),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z506,Z4070,Z506,Z506⟩,⟨(R (R Z1495 u85 85) u89 89),Z4708,(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,⟨(R u101 Z2317 101),Z5678,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3195,(R (R Z7429 u16 16) u80 80),Z3195,Z3195⟩⟩,⟨⟨Z714,Z4234,Z714,Z714⟩,⟨(R Z1655 u80 80),(R (R Z5089 u22 22) u86 86),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2464,Z6769,Z2464,Z2464⟩,⟨(R Z3311 u120 120),(R (R Z7708 u52 52) u116 116),(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3596,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1014 u52 52),Z4458,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u37 Z1973 37),(R (R Z5318 u22 22) u86 86),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2806,(R (R Z7005 u52 52) u116 116),Z2806,Z2806⟩⟩,⟨⟨Z352,Z3810,Z352,Z352⟩,⟨Z1350,Z4604,Z1350,Z1350⟩,⟨(R u108 Z2203 108),(R (R Z5466 u22 22) u86 86),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 Z2980 121),Z7249,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u91 Z557 91),Z4110,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1527,Z4945,Z1527,Z1527⟩,⟨(R Z2353 u38 38),Z5771,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3211,(R (R (R (R Z7449 u16 16) u52 52) u80 80) u116 116),Z3211,Z3211⟩⟩,⟨⟨(R Z747 u16 16),Z4280,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1735 u38 38),Z5108,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u121 Z2529 121),Z6796,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3353,(R (R Z7765 u52 52) u116 116),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3644,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R u21 (R Z1065 u5 5) 21) u22 22),(R Z4498 u120 120),(R (R u21 (R Z1065 u5 5) 21) u22 22),(R (R u21 (R Z1065 u5 5) 21) u22 22)⟩,⟨(R (R Z2034 u8 8) u38 38),Z5371,(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,⟨Z2852,(R (R Z7070 u16 16) u80 80),Z2852,Z2852⟩⟩,⟨⟨(R (R u72 Z405 72) u80 80),Z3835,(R (R u72 Z405 72) u80 80),(R (R u72 Z405 72) u80 80)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),(R Z4636 u120 120),(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨(R u108 Z2260 108),(R (R Z5486 u22 22) u86 86),(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u57 Z3112 57),(R (R Z7297 u16 16) u80 80),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R Z640 u5 5),Z4144,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u27 Z1564 27),Z4977,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2388,(R Z5847 u120 120),Z2388,Z2388⟩,⟨(R Z3262 u123 123),(R (R Z7474 u16 16) u80 80),(R Z3262 u123 123),(R Z3262 u123 123)⟩⟩,⟨⟨(R u65 Z859 65),(R (R Z4326 u22 22) u86 86),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1812,Z5158,Z1812,Z1812⟩,⟨Z2587,Z6869,Z2587,Z2587⟩,⟨Z3417,(R (R Z7808 u52 52) u116 116),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3512,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z932 u86 86),(R (R Z4368 u22 22) u86 86),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨(R u108 Z1862 108),Z5197,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2700,(R (R Z6917 u16 16) u80 80),Z2700,Z2700⟩⟩,⟨⟨(R Z167 u8 8),Z3719,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1184,(R Z4540 u120 120),Z1184,Z1184⟩,⟨Z2135,(R (R Z5422 u22 22) u86 86),Z2135,Z2135⟩,⟨(R u57 Z2917 57),(R (R Z7168 u52 52) u116 116),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z484,Z3879,Z484,Z484⟩,⟨(R u91 Z1429 91),(R Z4678 u120 120),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u37 Z2285 37),Z5550,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3178,(R (R Z7401 u16 16) u80 80),Z3178,Z3178⟩⟩,⟨⟨Z681,Z4190,Z681,Z681⟩,⟨(R Z1629 u16 16),Z5074,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨Z2432,Z6747,Z2432,Z2432⟩,⟨Z3282,(R (R Z7648 u52 52) u116 116),Z3282,Z3282⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3566,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u91 Z982 91),Z4434,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1902 101),(R Z5264 u120 120),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2764,Z6948,Z2764,Z2764⟩⟩,⟨⟨(R (R (R Z272 u5 5) u22 22) u38 38),Z3758,(R (R (R Z272 u5 5) u22 22) u38 38),(R (R (R Z272 u5 5) u22 22) u38 38)⟩,⟨Z1232,Z4580,Z1232,Z1232⟩,⟨Z2160,(R (R Z5448 u22 22) u86 86),Z2160,Z2160⟩,⟨(R u57 Z2952 57),(R (R Z7197 u16 16) u80 80),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z510,Z4080,Z510,Z510⟩,⟨Z1500,(R Z4716 u120 120),Z1500,Z1500⟩,⟨Z2329,Z5716,Z2329,Z2329⟩,⟨Z3199,(R (R Z7434 u16 16) u80 80),Z3199,Z3199⟩⟩,⟨⟨(R Z718 u80 80),Z4248,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z5093 u22 22) u86 86),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u108 Z2472 108),(R (R Z6779 u16 16) u80 80),(R u108 Z2472 108),(R u108 Z2472 108)⟩,⟨(R Z3316 u120 120),(R (R Z7729 u52 52) u116 116),(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3613,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1021,Z4466,Z1021,Z1021⟩,⟨(R u101 Z1987 101),(R (R Z5324 u22 22) u86 86),(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨Z2813,Z7025,Z2813,Z2813⟩⟩,⟨⟨(R u72 Z385 72),Z3816,(R u72 Z385 72),(R u72 Z385 72)⟩,⟨(R Z1354 u89 89),Z4612,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨Z2214,(R (R Z5471 u22 22) u86 86),Z2214,Z2214⟩,⟨Z3052,Z7267,Z3052,Z3052⟩⟩,⟨⟨(R Z589 u44 44),Z4118,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1539,(R (R Z4953 u22 22) u86 86),Z1539,Z1539⟩,⟨Z2365,(R Z5784 u120 120),Z2365,Z2365⟩,⟨(R Z3236 u59 59),(R (R Z7453 u16 16) u80 80),(R Z3236 u59 59),(R Z3236 u59 59)⟩⟩,⟨⟨Z765,(R Z4298 u120 120),Z765,Z765⟩,⟨(R Z1760 u102 102),Z5117,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2547,Z6829,Z2547,Z2547⟩,⟨Z3375,Z7775,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3663,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u21 Z1150 21),Z4508,(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R u72 Z2055 72),Z5379,(R u72 Z2055 72),(R u72 Z2055 72)⟩,⟨(R Z2856 u120 120),(R (R Z7074 u16 16) u80 80),(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨(R u65 Z434 65),Z3841,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u27 Z1397 27),Z4644,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2264 108),(R (R Z5491 u22 22) u86 86),(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u121 Z3136 121),(R (R (R (R Z7303 u16 16) u52 52) u80 80) u116 116),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z647,Z4152,Z647,Z647⟩,⟨(R u27 Z1571 27),Z5010,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2398,Z5851,Z2398,Z2398⟩,⟨Z3266,(R (R Z7478 u16 16) u80 80),Z3266,Z3266⟩⟩,⟨⟨Z883,(R (R Z4334 u22 22) u86 86),Z883,Z883⟩,⟨Z1817,Z5164,Z1817,Z1817⟩,⟨(R Z2591 u116 116),Z6876,(R Z2591 u116 116),(R Z2591 u116 116)⟩,⟨Z3437,Z7835,Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3521,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z936,Z4390,Z936,Z936⟩,⟨(R u37 Z1880 37),(R (R Z5213 u22 22) u86 86),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u37 (R u21 Z2710 21) 37),(R (R Z6932 u16 16) u80 80),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨(R u72 Z178 72),Z3739,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨(R Z1196 u85 85),Z4548,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2142,(R (R Z5428 u22 22) u86 86),Z2142,Z2142⟩,⟨(R u121 Z2932 121),Z7177,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z491,Z3883,Z491,Z491⟩,⟨(R u21 Z1455 21),Z4688,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u37 Z2296 37),Z5569,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨Z3183,(R (R (R (R Z7407 u16 16) u52 52) u80 80) u116 116),Z3183,Z3183⟩⟩,⟨⟨Z691,Z4204,Z691,Z691⟩,⟨Z1636,Z5079,Z1636,Z1636⟩,⟨Z2437,Z6753,Z2437,Z2437⟩,⟨Z3293,(R (R Z7678 u52 52) u116 116),Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3575,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z995,Z4442,Z995,Z995⟩,⟨(R u37 Z1959 37),Z5305,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R (R Z2778 u22 22) u38 38),Z6976,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3776,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R (R Z1249 u86 86) u120 120),Z4588,(R (R Z1249 u86 86) u120 120),(R (R Z1249 u86 86) u120 120)⟩,⟨Z2170,(R (R Z5453 u22 22) u86 86),Z2170,Z2170⟩,⟨(R u57 Z2956 57),(R (R Z7201 u16 16) u80 80),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u27 Z522 27),Z4090,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1506,Z4724,Z1506,Z1506⟩,⟨Z2336,Z5737,Z2336,Z2336⟩,⟨Z3203,(R (R (R (R Z7440 u16 16) u52 52) u80 80) u116 116),Z3203,Z3203⟩⟩,⟨⟨Z722,(R (R Z4256 u22 22) u86 86),Z722,Z722⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z5097 u22 22) u86 86),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R Z2485 u80 80),(R (R Z6784 u16 16) u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3322,(R (R Z7744 u52 52) u116 116),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3620,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1032,Z4474,Z1032,Z1032⟩,⟨(R u101 Z1997 101),Z5338,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2827,Z7030,Z2827,Z2827⟩⟩,⟨⟨(R u72 Z392 72),Z3823,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R Z1358 u89 89),Z4620,(R Z1358 u89 89),(R Z1358 u89 89)⟩,⟨(R u108 Z2252 108),(R (R Z5475 u22 22) u86 86),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R (R (R Z3077 u44 44) u52 52) u59 59),Z7280,(R (R (R Z3077 u44 44) u52 52) u59 59),(R (R (R Z3077 u44 44) u52 52) u59 59)⟩⟩,⟨⟨(R u108 Z606 108),Z4126,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R Z1548 u86 86),(R (R Z4957 u22 22) u86 86),(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨(R Z2376 u102 102),Z5788,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨Z3246,(R (R Z7458 u16 16) u80 80),Z3246,Z3246⟩⟩,⟨⟨(R Z772 u80 80),Z4308,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1765,Z5135,Z1765,Z1765⟩,⟨Z2561,Z6842,Z2561,Z2561⟩,⟨Z3382,(R (R Z7791 u52 52) u116 116),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3689,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1158,Z4516,Z1158,Z1158⟩,⟨(R u57 Z2076 57),Z5401,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨Z2862,(R (R Z7079 u16 16) u80 80),Z2862,Z2862⟩⟩,⟨⟨(R u65 Z447 65),Z3860,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u27 Z1401 27),Z4652,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2268 108),(R (R Z5497 u22 22) u86 86),(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u121 Z3143 121),(R (R Z7339 u52 52) u116 116),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z660,Z4162,Z660,Z660⟩,⟨(R u91 Z1585 91),(R Z5052 u120 120),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2406,(R Z5870 u120 120),Z2406,Z2406⟩,⟨Z3270,(R (R Z7482 u16 16) u80 80),Z3270,Z3270⟩⟩,⟨⟨(R Z905 u22 22),(R (R Z4342 u22 22) u86 86),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1825,Z5175,Z1825,Z1825⟩,⟨Z2606,(R (R Z6880 u52 52) u116 116),Z2606,Z2606⟩,⟨Z3446,(R (R Z7839 u52 52) u116 116),Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3539,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z964 91),Z4412,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R Z5217 u22 22) u86 86),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R u101 Z2729 101),(R (R Z6937 u16 16) u80 80),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z191,Z3746,Z191,Z191⟩,⟨Z1201,Z4558,Z1201,Z1201⟩,⟨Z2148,(R (R Z5433 u22 22) u86 86),Z2148,Z2148⟩,⟨(R u121 Z2942 121),Z7187,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z499,Z4058,Z499,Z499⟩,⟨Z1476,(R Z4696 u120 120),Z1476,Z1476⟩,⟨(R u101 Z2310 101),Z5584,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3188,(R (R Z7424 u16 16) u80 80),Z3188,Z3188⟩⟩,⟨⟨Z704,Z4222,Z704,Z704⟩,⟨Z1647,Z5085,Z1647,Z1647⟩,⟨(R (R Z2458 u16 16) u44 44),Z6759,(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩,⟨Z3302,(R (R Z7684 u52 52) u116 116),Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3589,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1010,Z4450,Z1010,Z1010⟩,⟨(R u37 Z1969 37),(R (R Z5314 u22 22) u86 86),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R (R (R Z2802 u86 86) u102 102) u120 120),(R (R Z6997 u52 52) u116 116),(R (R (R Z2802 u86 86) u102 102) u120 120),(R (R (R Z2802 u86 86) u102 102) u120 120)⟩⟩,⟨⟨(R u72 Z331 72),Z3786,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R Z1330 u25 25),Z4596,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨(R u108 Z2197 108),(R (R Z5461 u22 22) u86 86),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 Z2976 121),Z7232,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u91 Z548 91),Z4100,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1513,Z4732,Z1513,Z1513⟩,⟨Z2345,Z5750,Z2345,Z2345⟩,⟨Z3207,(R (R Z7444 u16 16) u80 80),Z3207,Z3207⟩⟩,⟨⟨Z738,Z4270,Z738,Z738⟩,⟨Z1712,(R (R Z5101 u22 22) u86 86),Z1712,Z1712⟩,⟨(R u121 Z2516 121),(R (R (R (R Z6789 u16 16) u52 52) u80 80) u116 116),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3339,(R (R Z7759 u52 52) u116 116),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3637,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1039 u116 116),Z4486,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨Z2011,Z5365,Z2011,Z2011⟩,⟨Z2843,(R (R Z7038 u16 16) u80 80),Z2843,Z2843⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z3828,(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨(R u91 Z1381 91),Z4628,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2256 108),(R (R Z5480 u22 22) u86 86),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R (R Z3100 u116 116) u123 123),(R (R Z7288 u52 52) u116 116),(R (R Z3100 u116 116) u123 123),(R (R Z3100 u116 116) u123 123)⟩⟩,⟨⟨Z618,Z4134,Z618,Z618⟩,⟨Z1553,(R (R Z4963 u22 22) u86 86),Z1553,Z1553⟩,⟨(R Z2381 u102 102),(R Z5813 u120 120),(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨Z3257,(R (R (R (R Z7464 u16 16) u52 52) u80 80) u116 116),Z3257,Z3257⟩⟩,⟨⟨Z776,(R (R Z4316 u22 22) u86 86),Z776,Z776⟩,⟨Z1789,Z5145,Z1789,Z1789⟩,⟨Z2577,Z6854,Z2577,Z2577⟩,⟨Z3388,Z7795,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3694,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u21 Z1164 21),Z4524,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u121 Z2100 121),(R Z5413 u120 120),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2869,(R (R Z7114 u52 52) u116 116),Z2869,Z2869⟩⟩,⟨⟨Z462,Z3864,Z462,Z462⟩,⟨(R u91 Z1421 91),(R Z4660 u120 120),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u108 Z2272 108),(R (R (R Z5503 u22 22) u86 86) u120 120),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3155,(R (R Z7358 u52 52) u116 116),Z3155,Z3155⟩⟩,⟨⟨Z669,(R Z4174 u120 120),Z669,Z669⟩,⟨(R u91 Z1592 91),Z5061,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2416,(R (R Z6716 u16 16) u80 80),Z2416,Z2416⟩,⟨Z3274,(R (R Z7486 u16 16) u80 80),Z3274,Z3274⟩⟩,⟨⟨Z911,(R (R (R Z4354 u22 22) u86 86) u120 120),Z911,Z911⟩,⟨(R u108 Z1846 108),(R Z5187 u120 120),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2632,Z6901,Z2632,Z2632⟩,⟨Z3463,Z7846,Z3463,Z3463⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3508,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z929,(R (R Z4362 u22 22) u86 86),Z929,Z929⟩,⟨(R u108 Z1855 108),Z5192,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R (R Z2644 u116 116) u123 123),Z6912,(R (R Z2644 u116 116) u123 123),(R (R Z2644 u116 116) u123 123)⟩⟩,⟨⟨(R Z163 u8 8),Z3713,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1181,Z4534,Z1181,Z1181⟩,⟨Z2117,(R (R Z5419 u22 22) u86 86),Z2117,Z2117⟩,⟨(R Z2881 u52 52),(R (R Z7159 u52 52) u116 116),(R Z2881 u52 52),(R Z2881 u52 52)⟩⟩,⟨⟨Z478,Z3875,Z478,Z478⟩,⟨(R u91 Z1426 91),Z4670,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u37 Z2278 37),(R (R Z5508 u22 22) u86 86),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3173,(R (R Z7392 u52 52) u116 116),Z3173,Z3173⟩⟩,⟨⟨Z678,Z4184,Z678,Z678⟩,⟨Z1621,Z5070,Z1621,Z1621⟩,⟨Z2429,(R (R Z6733 u16 16) u80 80),Z2429,Z2429⟩,⟨Z3279,(R (R Z7527 u52 52) u116 116),Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3551,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z977 91),Z4426,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1898 101),Z5224,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R Z2748 u85 85),(R (R Z6943 u16 16) u80 80),(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3754,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R (R Z1224 u8 8) u22 22),(R Z4574 u120 120),(R (R Z1224 u8 8) u22 22),(R (R Z1224 u8 8) u22 22)⟩,⟨(R u108 Z2157 108),(R (R Z5443 u22 22) u86 86),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u57 Z2949 57),(R (R Z7193 u16 16) u80 80),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z507,Z4072,Z507,Z507⟩,⟨(R Z1496 u89 89),(R Z4710 u120 120),(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨(R u101 Z2320 101),(R Z5703 u120 120),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3196,(R (R (R (R Z7430 u16 16) u52 52) u80 80) u116 116),Z3196,Z3196⟩⟩,⟨⟨Z715,(R Z4238 u120 120),Z715,Z715⟩,⟨(R Z1656 u80 80),(R (R Z5090 u22 22) u86 86),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u108 Z2466 108),Z6774,(R u108 Z2466 108),(R u108 Z2466 108)⟩,⟨(R Z3312 u120 120),(R (R Z7719 u52 52) u116 116),(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3598,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1015 u52 52),Z4460,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R u37 Z1974 37),(R (R Z5320 u22 22) u86 86),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2807,(R (R Z7012 u52 52) u116 116),Z2807,Z2807⟩⟩,⟨⟨(R u72 Z380 72),Z3811,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1351,(R Z4606 u120 120),Z1351,Z1351⟩,⟨(R u108 Z2205 108),(R (R Z5467 u22 22) u86 86),(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u121 Z2981 121),(R (R Z7253 u52 52) u116 116),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z560,Z4112,Z560,Z560⟩,⟨Z1529,(R Z4948 u120 120),Z1529,Z1529⟩,⟨(R Z2354 u38 38),Z5772,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3219,(R (R Z7450 u16 16) u80 80),Z3219,Z3219⟩⟩,⟨⟨Z761,Z4282,Z761,Z761⟩,⟨Z1736,(R Z5111 u120 120),Z1736,Z1736⟩,⟨(R u121 Z2532 121),(R (R Z6802 u52 52) u116 116),(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3359,(R (R Z7772 u52 52) u116 116),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3645,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R u21 (R Z1066 u5 5) 21) u22 22),(R Z4500 u120 120),(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22)⟩,⟨(R (R Z2035 u8 8) u38 38),Z5372,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨(R Z2853 u120 120),(R (R Z7071 u16 16) u80 80),(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨Z406,Z3837,Z406,Z406⟩,⟨Z1394,Z4638,Z1394,Z1394⟩,⟨(R u108 Z2261 108),(R (R Z5487 u22 22) u86 86),(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u57 Z3117 57),(R (R Z7298 u16 16) u80 80),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R Z642 u5 5),Z4146,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u27 Z1565 27),Z4978,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2389,(R Z5848 u120 120),Z2389,Z2389⟩,⟨(R Z3263 u123 123),(R (R (R (R Z7475 u16 16) u52 52) u80 80) u116 116),(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩,⟨⟨(R u65 Z866 65),(R (R Z4328 u22 22) u86 86),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1813,Z5159,Z1813,Z1813⟩,⟨(R Z2588 u116 116),(R (R Z6870 u52 52) u116 116),(R Z2588 u116 116),(R Z2588 u116 116)⟩,⟨Z3418,(R (R Z7812 u52 52) u116 116),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3514,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z933,Z4370,Z933,Z933⟩,⟨(R Z1867 u116 116),(R Z5204 u120 120),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u37 Z2703 37),Z6921,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u72 Z172 72),Z3721,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1193,Z4542,Z1193,Z1193⟩,⟨Z2137,(R (R Z5424 u22 22) u86 86),Z2137,Z2137⟩,⟨(R u57 Z2926 57),(R (R Z7169 u52 52) u116 116),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z485,Z3880,Z485,Z485⟩,⟨(R u91 Z1430 91),(R Z4680 u120 120),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u37 Z2290 37),Z5557,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z3180,(R (R Z7403 u16 16) u80 80),Z3180,Z3180⟩⟩,⟨⟨Z688,(R (R Z4194 u22 22) u86 86),Z688,Z688⟩,⟨(R Z1631 u16 16),Z5076,(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨Z2433,Z6748,Z2433,Z2433⟩,⟨Z3283,(R (R Z7656 u52 52) u116 116),Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3569,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z985,Z4436,Z985,Z985⟩,⟨(R u101 Z1903 101),(R Z5281 u120 120),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R Z2774 u38 38),Z6949,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3761,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R u72 Z1233 72),Z4582,(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨Z2161,(R (R (R Z5450 u22 22) u86 86) u120 120),Z2161,Z2161⟩,⟨(R u57 Z2953 57),(R (R (R (R Z7198 u16 16) u52 52) u80 80) u116 116),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z511,Z4082,Z511,Z511⟩,⟨Z1501,(R Z4718 u120 120),Z1501,Z1501⟩,⟨Z2330,(R Z5734 u120 120),Z2330,Z2330⟩,⟨Z3200,(R (R Z7435 u16 16) u80 80),Z3200,Z3200⟩⟩,⟨⟨(R Z719 u80 80),Z4250,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z5094 u22 22) u86 86),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u108 Z2473 108),(R (R Z6781 u16 16) u80 80),(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3317,Z7730,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3615,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1026,Z4468,Z1026,Z1026⟩,⟨(R u101 Z1988 101),(R (R Z5325 u22 22) u86 86),(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨Z2815,Z7026,Z2815,Z2815⟩⟩,⟨⟨(R u72 Z386 72),Z3817,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R Z1355 u89 89),Z4614,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R Z2222 u123 123),(R (R Z5472 u22 22) u86 86),(R Z2222 u123 123),(R Z2222 u123 123)⟩,⟨(R (R (R Z3073 u44 44) u52 52) u59 59),(R (R Z7268 u52 52) u116 116),(R (R (R Z3073 u44 44) u52 52) u59 59),(R (R (R Z3073 u44 44) u52 52) u59 59)⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4120,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨Z1542,(R (R Z4954 u22 22) u86 86),Z1542,Z1542⟩,⟨Z2367,(R Z5785 u120 120),Z2367,Z2367⟩,⟨Z3239,(R (R Z7455 u16 16) u80 80),Z3239,Z3239⟩⟩,⟨⟨Z768,(R Z4300 u120 120),Z768,Z768⟩,⟨(R Z1761 u102 102),Z5118,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2548,(R (R Z6835 u52 52) u116 116),Z2548,Z2548⟩,⟨Z3376,(R (R Z7783 u52 52) u116 116),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3666,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u21 Z1151 21),Z4510,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R (R Z2058 u102 102) u120 120),Z5388,(R (R Z2058 u102 102) u120 120),(R (R Z2058 u102 102) u120 120)⟩,⟨(R Z2857 u120 120),(R (R Z7076 u16 16) u80 80),(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R u65 Z437 65),Z3854,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u27 Z1398 27),Z4646,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2265 108),(R (R Z5492 u22 22) u86 86),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u121 Z3137 121),(R (R Z7304 u16 16) u80 80),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z651,Z4154,Z651,Z651⟩,⟨(R u27 Z1572 27),Z5011,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2401,Z5852,Z2401,Z2401⟩,⟨Z3267,(R (R (R (R Z7479 u16 16) u52 52) u80 80) u116 116),Z3267,Z3267⟩⟩,⟨⟨Z887,(R (R Z4336 u22 22) u86 86),Z887,Z887⟩,⟨Z1818,Z5165,Z1818,Z1818⟩,⟨Z2592,Z6877,Z2592,Z2592⟩,⟨Z3439,Z7836,Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3524,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u27 Z941 27),(R Z4406 u120 120),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z1882 37),(R (R Z5214 u22 22) u86 86),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u37 Z2712 37),(R (R Z6934 u16 16) u80 80),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R u72 Z184 72),Z3742,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R Z1197 u85 85),Z4550,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u108 Z2144 108),(R (R Z5429 u22 22) u86 86),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u121 Z2933 121),Z7182,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z492,Z3884,Z492,Z492⟩,⟨(R u21 Z1456 21),Z4690,(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨Z2299,Z5570,Z2299,Z2299⟩,⟨Z3184,(R (R Z7408 u16 16) u80 80),Z3184,Z3184⟩⟩,⟨⟨(R Z694 u16 16),Z4210,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1641,Z5081,Z1641,Z1641⟩,⟨Z2438,Z6754,Z2438,Z2438⟩,⟨Z3294,Z7680,Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3577,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1001,Z4444,Z1001,Z1001⟩,⟨(R u37 Z1960 37),(R Z5308 u120 120),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R (R Z2779 u22 22) u38 38),Z6986,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3780,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨Z1307,Z4590,Z1307,Z1307⟩,⟨Z2181,(R (R Z5454 u22 22) u86 86),Z2181,Z2181⟩,⟨(R u121 Z2973 121),Z7205,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u27 Z531 27),Z4094,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1507,Z4726,Z1507,Z1507⟩,⟨Z2339,(R Z5747 u120 120),Z2339,Z2339⟩,⟨Z3204,(R (R Z7441 u16 16) u80 80),Z3204,Z3204⟩⟩,⟨⟨(R Z723 u80 80),Z4262,(R Z723 u80 80),(R Z723 u80 80)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R (R Z5098 u22 22) u86 86) u120 120),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2488,(R (R Z6785 u16 16) u80 80),Z2488,Z2488⟩,⟨Z3326,Z7747,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3632,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1036,Z4478,Z1036,Z1036⟩,⟨(R u101 Z1998 101),Z5341,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2829,(R (R Z7031 u52 52) u116 116),Z2829,Z2829⟩⟩,⟨⟨(R u72 Z395 72),Z3824,(R u72 Z395 72),(R u72 Z395 72)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z4622,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨(R u108 Z2253 108),(R (R (R Z5477 u22 22) u86 86) u120 120),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u108 Z3090 108),Z7282,(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨(R u108 Z607 108),Z4128,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R Z1550 u86 86),(R (R Z4959 u22 22) u86 86),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R Z2377 u102 102),(R Z5798 u120 120),(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨Z3247,(R (R Z7459 u16 16) u80 80),Z3247,Z3247⟩⟩,⟨⟨(R Z773 u80 80),Z4310,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1773,Z5137,Z1773,Z1773⟩,⟨(R Z2563 u52 52),Z6843,(R Z2563 u52 52),(R Z2563 u52 52)⟩,⟨Z3384,(R (R Z7792 u52 52) u116 116),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3690,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u21 Z1160 21),Z4518,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u57 Z2083 57),Z5402,(R u57 Z2083 57),(R u57 Z2083 57)⟩,⟨Z2863,(R (R Z7080 u16 16) u80 80),Z2863,Z2863⟩⟩,⟨⟨(R u65 Z450 65),Z3861,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u27 Z1402 27),Z4654,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u108 Z2269 108),(R (R Z5498 u22 22) u86 86),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u121 Z3144 121),(R (R Z7349 u52 52) u116 116),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z665,Z4164,Z665,Z665⟩,⟨(R u91 Z1586 91),(R Z5053 u120 120),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2407,(R Z5871 u120 120),Z2407,Z2407⟩,⟨Z3271,(R (R (R (R Z7483 u16 16) u52 52) u80 80) u116 116),Z3271,Z3271⟩⟩,⟨⟨(R Z906 u22 22),(R (R Z4344 u22 22) u86 86),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1831,Z5176,Z1831,Z1831⟩,⟨(R (R Z2616 u52 52) u59 59),Z6884,(R (R Z2616 u52 52) u59 59),(R (R Z2616 u52 52) u59 59)⟩,⟨Z3447,(R (R Z7843 u52 52) u116 116),Z3447,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3540,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z967 91),Z4414,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1894 101),(R (R (R Z5218 u22 22) u86 86) u120 120),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u101 Z2732 101),(R (R Z6938 u16 16) u80 80),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3747,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1206,Z4562,Z1206,Z1206⟩,⟨Z2152,(R (R Z5434 u22 22) u86 86),Z2152,Z2152⟩,⟨(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R Z7188 u16 16) u80 80),(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩⟩,⟨⟨Z501,Z4060,Z501,Z501⟩,⟨Z1477,Z4698,Z1477,Z1477⟩,⟨(R u101 Z2311 101),(R Z5594 u120 120),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3192,(R (R Z7425 u16 16) u80 80),Z3192,Z3192⟩⟩,⟨⟨Z705,Z4224,Z705,Z705⟩,⟨Z1650,Z5086,Z1650,Z1650⟩,⟨(R (R Z2460 u16 16) u44 44),(R (R Z6760 u52 52) u116 116),(R (R Z2460 u16 16) u44 44),(R (R Z2460 u16 16) u44 44)⟩,⟨Z3303,Z7685,Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3591,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1011 u52 52),Z4452,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u37 Z1970 37),(R (R Z5315 u22 22) u86 86),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R (R (R Z2803 u86 86) u102 102) u120 120),Z6998,(R (R (R Z2803 u86 86) u102 102) u120 120),(R (R (R Z2803 u86 86) u102 102) u120 120)⟩⟩,⟨⟨(R u72 Z332 72),Z3787,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R Z1331 u25 25),Z4598,(R Z1331 u25 25),(R Z1331 u25 25)⟩,⟨(R u108 Z2198 108),(R (R Z5462 u22 22) u86 86),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u121 Z2977 121),(R (R Z7234 u52 52) u116 116),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u91 Z550 91),Z4102,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R Z1521 u22 22),(R (R Z4906 u22 22) u86 86),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨Z2348,Z5751,Z2348,Z2348⟩,⟨Z3208,(R (R Z7445 u16 16) u80 80),Z3208,Z3208⟩⟩,⟨⟨Z739,Z4272,Z739,Z739⟩,⟨Z1726,Z5103,Z1726,Z1726⟩,⟨(R u121 Z2519 121),(R (R Z6790 u16 16) u80 80),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3341,Z7762,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3639,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1040 u116 116),Z4488,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z2028,Z5366,Z2028,Z2028⟩,⟨Z2847,(R (R Z7049 u52 52) u116 116),Z2847,Z2847⟩⟩,⟨⟨(R u72 Z402 72),Z3829,(R u72 Z402 72),(R u72 Z402 72)⟩,⟨(R u91 Z1387 91),Z4630,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2257 108),(R (R Z5481 u22 22) u86 86),(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨Z3105,(R (R Z7289 u52 52) u116 116),Z3105,Z3105⟩⟩,⟨⟨Z621,Z4138,Z621,Z621⟩,⟨(R u27 Z1554 27),(R (R Z4964 u22 22) u86 86),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2382,Z5814,Z2382,Z2382⟩,⟨(R Z3258 u123 123),(R (R Z7465 u16 16) u80 80),(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩,⟨⟨Z830,(R (R Z4318 u22 22) u86 86),Z830,Z830⟩,⟨Z1799,(R Z5153 u120 120),Z1799,Z1799⟩,⟨Z2584,Z6857,Z2584,Z2584⟩,⟨Z3390,Z7803,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3696,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1167,Z4526,Z1167,Z1167⟩,⟨(R u121 Z2102 121),(R Z5414 u120 120),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2873,(R (R Z7124 u52 52) u116 116),Z2873,Z2873⟩⟩,⟨⟨Z463,Z3866,Z463,Z463⟩,⟨(R u91 Z1422 91),Z4662,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u108 Z2273 108),(R (R (R Z5504 u22 22) u86 86) u120 120),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3158,Z7365,Z3158,Z3158⟩⟩,⟨⟨Z670,(R Z4176 u120 120),Z670,Z670⟩,⟨(R u91 Z1596 91),Z5062,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2418,Z6726,Z2418,Z2418⟩,⟨Z3275,(R (R Z7487 u16 16) u80 80),Z3275,Z3275⟩⟩,⟨⟨Z913,(R (R (R Z4355 u22 22) u86 86) u120 120),Z913,Z913⟩,⟨Z1848,(R Z5188 u120 120),Z1848,Z1848⟩,⟨Z2636,(R (R Z6902 u16 16) u80 80),Z2636,Z2636⟩,⟨Z3465,(R (R Z7849 u52 52) u116 116),Z3465,Z3465⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3509,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z930 u86 86),(R (R Z4364 u22 22) u86 86),(R Z930 u86 86),(R Z930 u86 86)⟩,⟨Z1857,(R (R Z5193 u22 22) u86 86),Z1857,Z1857⟩,⟨(R (R Z2645 u116 116) u123 123),(R (R Z6913 u52 52) u116 116),(R (R Z2645 u116 116) u123 123),(R (R Z2645 u116 116) u123 123)⟩⟩,⟨⟨(R Z164 u8 8),Z3716,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1182,Z4536,Z1182,Z1182⟩,⟨Z2122,(R (R Z5420 u22 22) u86 86),Z2122,Z2122⟩,⟨(R Z2884 u52 52),(R (R Z7163 u52 52) u116 116),(R Z2884 u52 52),(R Z2884 u52 52)⟩⟩,⟨⟨Z482,Z3876,Z482,Z482⟩,⟨(R u91 Z1427 91),Z4672,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u37 Z2281 37),Z5532,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨Z3174,(R (R Z7399 u16 16) u80 80),Z3174,Z3174⟩⟩,⟨⟨Z679,Z4186,Z679,Z679⟩,⟨(R Z1627 u16 16),Z5072,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨Z2430,Z6738,Z2430,Z2430⟩,⟨Z3280,(R (R Z7553 u52 52) u116 116),Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3563,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u91 Z979 91),Z4428,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1899 101),(R Z5231 u120 120),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2753,(R (R Z6944 u16 16) u80 80),Z2753,Z2753⟩⟩,⟨⟨(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),Z3756,(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R (R Z1225 u8 8) u22 22),(R Z4576 u120 120),(R (R Z1225 u8 8) u22 22),(R (R Z1225 u8 8) u22 22)⟩,⟨(R u108 Z2158 108),(R (R Z5445 u22 22) u86 86),(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u57 Z2950 57),(R (R Z7194 u16 16) u80 80),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z508,Z4074,Z508,Z508⟩,⟨(R (R Z1498 u85 85) u89 89),(R Z4712 u120 120),(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,⟨(R u101 Z2322 101),(R Z5713 u120 120),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3197,(R (R Z7431 u16 16) u80 80),Z3197,Z3197⟩⟩,⟨⟨Z716,Z4242,Z716,Z716⟩,⟨(R Z1657 u80 80),(R (R Z5091 u22 22) u86 86),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u108 Z2467 108),(R (R Z6775 u52 52) u116 116),(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨(R Z3314 u120 120),(R (R Z7723 u52 52) u116 116),(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3602,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1016,Z4462,Z1016,Z1016⟩,⟨(R u101 Z1985 101),(R (R Z5321 u22 22) u86 86),(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨Z2810,Z7015,Z2810,Z2810⟩⟩,⟨⟨(R u72 Z382 72),Z3813,(R u72 Z382 72),(R u72 Z382 72)⟩,⟨Z1352,(R Z4608 u120 120),Z1352,Z1352⟩,⟨Z2207,(R (R (R Z5469 u22 22) u86 86) u120 120),Z2207,Z2207⟩,⟨(R u121 Z2982 121),Z7256,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z565,Z4114,Z565,Z565⟩,⟨Z1530,Z4949,Z1530,Z1530⟩,⟨(R Z2355 u38 38),Z5773,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R Z3233 u59 59),(R (R Z7451 u16 16) u80 80),(R Z3233 u59 59),(R Z3233 u59 59)⟩⟩,⟨⟨Z763,Z4286,Z763,Z763⟩,⟨(R Z1737 u38 38),Z5112,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2537,Z6819,Z2537,Z2537⟩,⟨Z3372,Z7773,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3656,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R u21 (R Z1067 u5 5) 21) u22 22),Z4502,(R (R u21 (R Z1067 u5 5) 21) u22 22),(R (R u21 (R Z1067 u5 5) 21) u22 22)⟩,⟨(R (R Z2037 u8 8) u38 38),Z5373,(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,⟨(R Z2854 u120 120),(R (R Z7072 u16 16) u80 80),(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨(R u1 Z411 1),Z3839,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u27 Z1395 27),Z4640,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2262 108),(R (R Z5488 u22 22) u86 86),(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u57 Z3118 57),(R (R Z7299 u16 16) u80 80),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R Z643 u5 5),Z4148,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u27 Z1566 27),Z4988,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2392,(R Z5849 u120 120),Z2392,Z2392⟩,⟨Z3264,(R (R Z7476 u16 16) u80 80),Z3264,Z3264⟩⟩,⟨⟨(R u65 Z872 65),(R (R Z4330 u22 22) u86 86),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1814,Z5162,Z1814,Z1814⟩,⟨(R Z2589 u116 116),Z6873,(R Z2589 u116 116),(R Z2589 u116 116)⟩,⟨Z3432,(R (R Z7813 u52 52) u116 116),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3517,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z934 u86 86),Z4380,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R u37 Z1878 37),(R (R Z5210 u22 22) u86 86),(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R u37 Z2706 37),Z6926,(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨Z175,Z3722,Z175,Z175⟩,⟨Z1194,Z4544,Z1194,Z1194⟩,⟨(R Z2140 u44 44),(R (R Z5425 u22 22) u86 86),(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R Z7173 u16 16) u80 80),(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩⟩,⟨⟨Z486,Z3881,Z486,Z486⟩,⟨Z1446,Z4684,Z1446,Z1446⟩,⟨(R u37 Z2291 37),Z5558,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3181,(R (R Z7405 u16 16) u80 80),Z3181,Z3181⟩⟩,⟨⟨Z689,(R (R Z4196 u22 22) u86 86),Z689,Z689⟩,⟨(R Z1632 u16 16),Z5077,(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨Z2434,(R (R Z6749 u16 16) u80 80),Z2434,Z2434⟩,⟨Z3284,(R (R Z7663 u52 52) u116 116),Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3572,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z989,Z4438,Z989,Z989⟩,⟨(R (R u101 Z1904 101) u102 102),Z5283,(R (R u101 Z1904 101) u102 102),(R (R u101 Z1904 101) u102 102)⟩,⟨(R (R Z2776 u22 22) u38 38),(R (R Z6955 u52 52) u116 116),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨Z300,Z3763,Z300,Z300⟩,⟨(R u72 Z1235 72),Z4584,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨Z2163,(R (R Z5451 u22 22) u86 86),Z2163,Z2163⟩,⟨(R u57 Z2954 57),(R (R Z7199 u16 16) u80 80),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z512,Z4086,Z512,Z512⟩,⟨Z1503,(R Z4720 u120 120),Z1503,Z1503⟩,⟨Z2332,Z5735,Z2332,Z2332⟩,⟨Z3201,(R (R Z7438 u16 16) u80 80),Z3201,Z3201⟩⟩,⟨⟨(R Z720 u80 80),Z4252,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R Z5095 u22 22) u86 86),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2475,(R (R Z6782 u16 16) u80 80),Z2475,Z2475⟩,⟨Z3319,(R (R Z7737 u52 52) u116 116),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3616,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1027,Z4470,Z1027,Z1027⟩,⟨(R u101 Z1995 101),(R (R Z5326 u22 22) u86 86),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2819,(R (R Z7027 u52 52) u116 116),Z2819,Z2819⟩⟩,⟨⟨(R u72 Z389 72),Z3818,(R u72 Z389 72),(R u72 Z389 72)⟩,⟨(R Z1356 u89 89),Z4616,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨(R u108 Z2250 108),(R (R Z5473 u22 22) u86 86),(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R (R Z3074 u52 52) u59 59),Z7271,(R (R Z3074 u52 52) u59 59),(R (R Z3074 u52 52) u59 59)⟩⟩,⟨⟨(R u108 Z595 108),Z4122,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1545,(R (R Z4955 u22 22) u86 86),Z1545,Z1545⟩,⟨Z2371,Z5786,Z2371,Z2371⟩,⟨Z3240,(R (R Z7456 u16 16) u80 80),Z3240,Z3240⟩⟩,⟨⟨Z770,Z4302,Z770,Z770⟩,⟨Z1762,Z5132,Z1762,Z1762⟩,⟨Z2558,Z6837,Z2558,Z2558⟩,⟨Z3378,(R (R Z7787 u52 52) u116 116),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3668,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u21 Z1152 21),Z4512,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u57 Z2067 57),(R Z5399 u120 120),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2858,(R (R Z7077 u16 16) u80 80),Z2858,Z2858⟩⟩,⟨⟨(R u65 Z441 65),Z3858,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u27 Z1399 27),Z4648,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2266 108),(R (R Z5493 u22 22) u86 86),(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u121 Z3138 121),(R (R Z7305 u16 16) u80 80),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z656,Z4156,Z656,Z656⟩,⟨(R u91 Z1580 91),(R Z5038 u120 120),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2403,Z5866,Z2403,Z2403⟩,⟨Z3268,(R (R Z7480 u16 16) u80 80),Z3268,Z3268⟩⟩,⟨⟨Z898,(R (R Z4338 u22 22) u86 86),Z898,Z898⟩,⟨Z1819,Z5171,Z1819,Z1819⟩,⟨(R Z2593 u116 116),(R (R Z6878 u52 52) u116 116),(R Z2593 u116 116),(R Z2593 u116 116)⟩,⟨Z3441,(R (R Z7837 u52 52) u116 116),Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3525,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u27 Z945 27),(R Z4408 u120 120),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 Z1883 37),(R (R Z5215 u22 22) u86 86),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u37 Z2714 37),(R (R Z6935 u16 16) u80 80),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R u72 Z185 72),Z3743,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R Z1198 u85 85),Z4552,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u108 Z2145 108),(R (R Z5431 u22 22) u86 86),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u121 Z2939 121),(R (R Z7184 u52 52) u116 116),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z496,Z3885,Z496,Z496⟩,⟨(R u21 Z1467 21),Z4692,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨(R u101 Z2304 101),Z5579,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3186,(R (R Z7409 u16 16) u80 80),Z3186,Z3186⟩⟩,⟨⟨Z702,Z4214,Z702,Z702⟩,⟨Z1643,Z5083,Z1643,Z1643⟩,⟨Z2443,Z6756,Z2443,Z2443⟩,⟨Z3297,(R (R Z7682 u52 52) u116 116),Z3297,Z3297⟩⟩⟩,⟨⟨⟨Z35,Z3578,Z35,Z35⟩,⟨Z1003,Z4446,Z1003,Z1003⟩,⟨(R u37 Z1961 37),Z5312,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2784,(R (R Z6988 u52 52) u116 116),Z2784,Z2784⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3783,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨Z1324,Z4592,Z1324,Z1324⟩,⟨(R (R Z2193 u44 44) u59 59),(R (R Z5457 u22 22) u86 86),(R (R Z2193 u44 44) u59 59),(R (R Z2193 u44 44) u59 59)⟩,⟨(R u121 Z2974 121),Z7209,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u91 Z541 91),Z4096,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1510,Z4728,Z1510,Z1510⟩,⟨Z2341,(R Z5748 u120 120),Z2341,Z2341⟩,⟨Z3205,(R (R Z7442 u16 16) u80 80),Z3205,Z3205⟩⟩,⟨⟨Z724,Z4264,Z724,Z724⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z5099 u22 22) u86 86),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u57 Z2490 57),(R (R Z6787 u16 16) u80 80),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3331,(R (R Z7755 u52 52) u116 116),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3633,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1037 u116 116),Z4480,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u101 Z1999 101),Z5345,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2830,(R (R Z7032 u52 52) u116 116),Z2830,Z2830⟩⟩,⟨⟨(R u72 Z398 72),Z3825,(R u72 Z398 72),(R u72 Z398 72)⟩,⟨(R u91 Z1379 91),Z4624,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2254 108),(R (R Z5478 u22 22) u86 86),(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u108 Z3094 108),(R (R Z7283 u52 52) u116 116),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨(R u108 Z611 108),(R (R Z4130 u22 22) u86 86),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R Z1551 u86 86),(R (R Z4960 u22 22) u86 86),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R Z2379 u102 102),(R Z5811 u120 120),(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨Z3251,(R (R Z7460 u16 16) u80 80),Z3251,Z3251⟩⟩,⟨⟨(R Z774 u80 80),Z4312,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1787,Z5141,Z1787,Z1787⟩,⟨Z2573,(R (R Z6844 u52 52) u116 116),Z2573,Z2573⟩,⟨Z3385,(R (R Z7793 u52 52) u116 116),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3691,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u21 Z1161 21),Z4520,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u121 Z2093 121),Z5410,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2867,(R (R Z7081 u16 16) u80 80),Z2867,Z2867⟩⟩,⟨⟨(R Z455 u89 89),Z3862,(R Z455 u89 89),(R Z455 u89 89)⟩,⟨(R u27 Z1403 27),Z4656,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u108 Z2270 108),(R (R Z5500 u22 22) u86 86),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u121 Z3149 121),Z7354,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z666,Z4168,Z666,Z666⟩,⟨(R u91 Z1590 91),Z5054,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2411,Z5872,Z2411,Z2411⟩,⟨Z3272,(R (R (R (R Z7484 u16 16) u52 52) u80 80) u116 116),Z3272,Z3272⟩⟩,⟨⟨(R Z908 u22 22),(R (R Z4346 u22 22) u86 86),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R (R Z1842 u44 44) u52 52),Z5177,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨(R (R Z2618 u52 52) u59 59),(R (R Z6886 u16 16) u80 80),(R (R Z2618 u52 52) u59 59),(R (R Z2618 u52 52) u59 59)⟩,⟨Z3449,(R (R Z7844 u52 52) u116 116),Z3449,Z3449⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3545,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u91 Z970 91),Z4416,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 Z1895 101),(R (R Z5219 u22 22) u86 86),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u101 Z2734 101),(R (R Z6940 u16 16) u80 80),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3749,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1208,Z4566,Z1208,Z1208⟩,⟨(R u108 Z2154 108),(R (R Z5440 u22 22) u86 86),(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨Z2946,(R (R Z7190 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z503,(R (R Z4062 u22 22) u86 86),Z503,Z503⟩,⟨Z1483,Z4702,Z1483,Z1483⟩,⟨(R u101 Z2313 101),(R Z5634 u120 120),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3193,(R (R Z7426 u16 16) u80 80),Z3193,Z3193⟩⟩,⟨⟨Z706,Z4226,Z706,Z706⟩,⟨(R Z1653 u80 80),Z5087,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u108 Z2462 108),(R (R Z6764 u16 16) u80 80),(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨Z3306,(R (R Z7693 u52 52) u116 116),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3593,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1012 u52 52),(R Z4454 u120 120),(R Z1012 u52 52),(R Z1012 u52 52)⟩,⟨(R u37 Z1971 37),(R (R Z5316 u22 22) u86 86),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R (R Z2804 u86 86) u102 102),Z7000,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R u72 Z334 72),Z3789,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1344,Z4600,Z1344,Z1344⟩,⟨(R u108 Z2200 108),(R (R Z5463 u22 22) u86 86),(R u108 Z2200 108),(R u108 Z2200 108)⟩,⟨(R u121 Z2978 121),Z7242,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u91 Z554 91),(R Z4106 u120 120),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R Z1524 u22 22),(R (R Z4937 u22 22) u86 86),(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨(R Z2350 u38 38),Z5752,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3209,(R (R Z7447 u16 16) u80 80),Z3209,Z3209⟩⟩,⟨⟨Z742,Z4274,Z742,Z742⟩,⟨(R Z1733 u38 38),Z5104,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u121 Z2523 121),(R (R Z6791 u16 16) u80 80),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3351,(R (R Z7763 u52 52) u116 116),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3641,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1041 u116 116),Z4492,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R Z2032 u38 38),(R Z5369 u120 120),(R Z2032 u38 38),(R Z2032 u38 38)⟩,⟨Z2849,(R (R Z7064 u52 52) u116 116),Z2849,Z2849⟩⟩,⟨⟨(R (R u72 Z403 72) u80 80),Z3830,(R (R u72 Z403 72) u80 80),(R (R u72 Z403 72) u80 80)⟩,⟨(R u91 Z1388 91),Z4632,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2258 108),(R (R Z5482 u22 22) u86 86),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u57 Z3106 57),(R (R Z7295 u16 16) u80 80),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z628,Z4140,Z628,Z628⟩,⟨(R u27 Z1559 27),(R (R Z4965 u22 22) u86 86),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2383,Z5816,Z2383,Z2383⟩,⟨(R Z3259 u123 123),(R (R Z7466 u16 16) u80 80),(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R (R Z4320 u22 22) u86 86),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1801,Z5154,Z1801,Z1801⟩,⟨Z2585,Z6858,Z2585,Z2585⟩,⟨Z3403,(R (R Z7804 u52 52) u116 116),Z3403,Z3403⟩⟩⟩,⟨⟨⟨Z141,Z3707,Z141,Z141⟩,⟨Z1168,Z4528,Z1168,Z1168⟩,⟨(R u121 Z2106 121),Z5415,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2874,Z7129,Z2874,Z2874⟩⟩,⟨⟨Z471,Z3868,Z471,Z471⟩,⟨(R u91 Z1423 91),Z4664,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u108 Z2274 108),(R (R (R Z5505 u22 22) u86 86) u120 120),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3166,(R (R Z7366 u52 52) u116 116),Z3166,Z3166⟩⟩,⟨⟨Z671,Z4178,Z671,Z671⟩,⟨(R u91 Z1597 91),Z5064,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2420,(R (R Z6727 u52 52) u116 116),Z2420,Z2420⟩,⟨Z3276,(R (R Z7488 u16 16) u80 80),Z3276,Z3276⟩⟩,⟨⟨Z918,(R (R (R Z4356 u22 22) u86 86) u120 120),Z918,Z918⟩,⟨(R u108 Z1849 108),(R Z5189 u120 120),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2639,Z6906,Z2639,Z2639⟩,⟨Z3491,(R (R Z7850 u52 52) u116 116),Z3491,Z3491⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34060 ok34060)
