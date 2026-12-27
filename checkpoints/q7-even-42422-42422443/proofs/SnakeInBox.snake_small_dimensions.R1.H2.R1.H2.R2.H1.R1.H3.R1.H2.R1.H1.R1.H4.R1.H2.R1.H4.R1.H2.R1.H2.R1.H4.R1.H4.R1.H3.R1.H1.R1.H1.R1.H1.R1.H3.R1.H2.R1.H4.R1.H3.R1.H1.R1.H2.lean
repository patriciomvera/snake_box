import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1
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
private def s29429 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342663) (lf 57349) (lf 57349)) (node (lf 125906229436549) (lf 7895981166252251250712) (lf 125906229436549) (lf 125906229436549)) (node (lf 127008023044231) (lf 1153057309863182440) (lf 127008023044231) (lf 127008023044231)) (lf 138554371817700)) (node (node (lf 13490004103) (lf 702645114081869848) (lf 13490004103) (lf 13490004103)) (node (lf 7449468971) (lf 1117002669220626460) (lf 7449468971) (lf 7449468971)) (node (lf 134705007206597) (lf 103365099356196) (lf 134705007206597) (lf 134705007206597)) (lf 16712114389)) (node (node (lf 2214797321) (lf 109962438205480) (lf 2214797321) (lf 2214797321)) (node (lf 12953526453) (lf 9297996781644673400884) (lf 12953526453) (lf 12953526453)) (node (lf 17114587355) (lf 140753461313646) (lf 17114587355) (lf 17114587355)) (lf 141304224522429)) (node (node (lf 122608365592719) (lf 1116998270033264704) (lf 122608365592719) (lf 122608365592719)) (node (lf 9298023808194401697948) (lf 13154312260) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 9003056068993060733092) (lf 8781650085962545086532) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3211535))) (node (node (node (lf 1204359) (lf 3277145) (lf 1204359) (lf 1204359)) (node (lf 15503515811) (lf 1117002668952191000) (lf 15503515811) (lf 15503515811)) (node (lf 1044949476249747652) (lf 8707502788712033533960) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 139654017630382)) (node (node (lf 9961593105864873598986) (lf 1026904287253135384) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 4362444841) (lf 6862963506918730334248) (lf 4362444841) (lf 4362444841)) (node (lf 1108003719927611542) (lf 15570108458) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 2039929)) (node (node (lf 85232590957988797898440714) (lf 109962706640940) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 105016045559963) (lf 9298276011418640646208) (lf 105016045559963) (lf 105016045559963)) (node (lf 14832771233) (lf 9445579727140221845530) (lf 14832771233) (lf 14832771233)) (lf 141304358985967)) (node (node (lf 1297071879269629976) (lf 138551888470140) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 12819325087) (lf 15839158380) (lf 12819325087) (lf 12819325087)) (node (lf 9076870068535266394278) (lf 9445777909713082318918) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3359007))) (node (node (node (lf 4630814725) (lf 3391845) (lf 4630814725) (lf 4630814725)) (node (lf 101716168319113) (lf 6641602571436743295004) (lf 101716168319113) (lf 101716168319113)) (node (lf 5436465223) (lf 108861181181966) (lf 5436465223) (lf 5436465223)) (lf 1056849)) (node (node (lf 188435) (lf 878307490923020316) (lf 188435) (lf 188435)) (node (lf 134702859460773) (lf 1135017068535447592) (lf 134702859460773) (lf 134702859460773)) (node (lf 14832853203) (lf 122058944790596) (lf 14832853203) (lf 14832853203)) (lf 8523833403)) (node (node (lf 4093911069) (lf 1116999921649516590) (lf 4093911069) (lf 4093911069)) (node (lf 33539064438813) (lf 9150621006130030886998) (lf 33539064438813) (lf 33539064438813)) (node (lf 15504007331) (lf 8191291205416773091360) (lf 15504007331) (lf 15504007331)) (lf 70927023841345)) (node (node (lf 12953329817) (lf 1117018065000661092) (lf 12953329817) (lf 12953329817)) (node (lf 141300197695649) (lf 882803944261713956) (lf 141300197695649) (lf 141300197695649)) (lf 136904835915977) (lf 3309867))) (node (node (node (lf 11208302727) (lf 3449251) (lf 11208302727) (lf 11208302727)) (node (lf 1417261) (lf 900818891990007836) (lf 1417261) (lf 1417261)) (node (lf 14698586323) (lf 129752707727386) (lf 14698586323) (lf 14698586323)) (lf 2056371)) (node (node (lf 10182981059645284696068) (lf 864777999202385950) (lf 10182981059645284696068) (lf 10182981059645284696068)) (node (lf 1564839) (lf 9150449846254446313516) (lf 1564839) (lf 1564839)) (node (lf 14832853205) (lf 130855843250256) (lf 14832853205) (lf 14832853205)) (lf 68726792364093)) (node (node (lf 52229017165851) (lf 1144021519816441908) (lf 52229017165851) (lf 52229017165851)) (node (lf 103916399665309) (lf 1071955126732570632) (lf 103916399665309) (lf 103916399665309)) (node (lf 130307497681093) (lf 8560172059089269456956) (lf 130307497681093) (lf 130307497681093)) (lf 17249050817)) (node (node (lf 88253503491431971867082756) (lf 7822122132363240767512) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1459221260487139394) (lf 1044942877702815812) (lf 1459221260487139394) (lf 1459221260487139394)) (lf 7181459499) (lf 3195197)))) (node (node (node (node (lf 155655) (lf 3260747) (lf 155655) (lf 155655)) (node (lf 8412526037914533249156) (lf 9371720692151699734552) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8486466154191170060422) (lf 90169080578056) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 138554371768492)) (node (node (lf 13490135177) (lf 878296495538143256) (lf 13490135177) (lf 13490135177)) (node (lf 131404458745999) (lf 7084306415907579953182) (lf 131404458745999) (lf 131404458745999)) (node (lf 134154714497220) (lf 120957285662756) (lf 134154714497220) (lf 134154714497220)) (lf 16980549813)) (node (node (lf 3825475609) (lf 1026913083346157608) (lf 3825475609) (lf 3825475609)) (node (lf 12953526441) (lf 1144024268595511348) (lf 12953526441) (lf 12953526441)) (node (lf 17114587295) (lf 9445579720543152078862) (lf 17114587295) (lf 17114587295)) (lf 139104127525053)) (node (node (lf 8191210140627843104910) (lf 1144021520621748288) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 4362592315) (lf 13959299123) (lf 4362592315) (lf 4362592315)) (node (lf 61029942616135) (lf 9445777908613570691140) (lf 61029942616135) (lf 61029942616135)) (lf 3178773))) (node (node (node (lf 1335435) (lf 3244381) (lf 1335435) (lf 1335435)) (node (lf 8486285992611741450374) (lf 7822131141761518780444) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1044949476249731208) (lf 8117306057544056471560) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 909421)) (node (node (lf 783713206178758790) (lf 1116999920173121560) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1369129474180087848) (lf 900818892795314216) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 8120885273) (lf 107764756545596) (lf 8120885273) (lf 8120885273)) (lf 141303956283625)) (node (node (lf 6862900449933387776138) (lf 1026915282369413164) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1126004373065261234) (lf 1144030867007455316) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 122060556337312) (lf 8560226083593100328986) (lf 122060556337312) (lf 122060556337312)) (lf 140204578824415)) (node (node (lf 10805829789) (lf 1026937276360065108) (lf 10805829789) (lf 10805829789)) (node (lf 17114325151) (lf 16577839214) (lf 17114325151) (lf 17114325151)) (node (lf 7047274597) (lf 8781650092559614853200) (lf 7047274597) (lf 7047274597)) (lf 3277089))) (node (node (node (lf 107763146489989) (lf 3408231) (lf 107763146489989) (lf 107763146489989)) (node (lf 828755251310133384) (lf 7822194192156302082076) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 6375989319) (lf 127552879132686) (lf 6375989319) (lf 6375989319)) (lf 111830139851395718072385586)) (node (node (lf 14161207443) (lf 954870333855924252) (lf 14161207443) (lf 14161207443)) (node (lf 1098979476296319140) (lf 8486529186987256873000) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 16846151899) (lf 140750642741316) (lf 16846151899) (lf 16846151899)) (lf 16980598971)) (node (node (lf 10478164998020239958042) (lf 878304193998700596) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 35738221977629) (lf 12013600776) (lf 35738221977629) (lf 35738221977629)) (node (lf 55531981545509) (lf 8117450188125295378468) (lf 55531981545509) (lf 55531981545509)) (lf 8658067577)) (node (node (lf 1335331) (lf 1144039662764933220) (lf 1335331) (lf 1335331)) (node (lf 1153027620231151776) (lf 1071955128611618852) (lf 1153027620231151776) (lf 1153027620231151776)) (lf 128108474212521) (lf 3375413))) (node (node (node (lf 13355835527) (lf 3219847) (lf 13355835527) (lf 13355835527)) (node (lf 33538124898341) (lf 7084387479601361141788) (lf 33538124898341) (lf 33538124898341)) (node (lf 14698569875) (lf 10737762336) (lf 14698569875) (lf 14698569875)) (lf 9224480056518695862450)) (node (node (lf 10268893331) (lf 954870333990141982) (lf 10268893331) (lf 10268893331)) (node (lf 2023591) (lf 1117002670294368300) (lf 2023591) (lf 2023591)) (node (lf 16980353237) (lf 129757136912476) (lf 16980353237) (lf 16980353237)) (lf 114852675792889672121417788)) (node (node (lf 86440483642843358226989070) (lf 109964250529850) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 139100906021021) (lf 9530433550) (lf 139100906021021) (lf 139100906021021)) (node (lf 130307766132933) (lf 7674737355146901635140) (lf 130307766132933) (lf 130307766132933)) (lf 3195139)) (node (node (lf 125905424130211) (lf 6346436649659320827928) (lf 125905424130211) (lf 125905424130211)) (node (lf 125908377215173) (lf 1071964475467087940) (lf 125908377215173) (lf 125908377215173)) (lf 16846266603) (lf 3522881)))) (node (node (node (node (lf 548899) (lf 3244369) (lf 548899) (lf 548899)) (node (lf 3154452519) (lf 900818891721572376) (lf 3154452519) (lf 3154452519)) (node (lf 110514274869385) (lf 108860778528776) (lf 110514274869385) (lf 110514274869385)) (lf 8523735087)) (node (node (lf 122891) (lf 878304192119652376) (lf 122891) (lf 122891)) (node (lf 130854635823246) (lf 7895981169550786134046) (lf 130854635823246) (lf 130854635823246)) (node (lf 6376054855) (lf 130852890460196) (lf 6376054855) (lf 6376054855)) (lf 991351)) (node (node (lf 87971199107208) (lf 1135014319756378152) (lf 87971199107208) (lf 87971199107208)) (node (lf 16711622825) (lf 954873085050912832) (lf 16711622825) (lf 16711622825)) (node (lf 1144036915530088606) (lf 8707800029585975410702) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 9445872513899808129212)) (node (node (lf 18144022470681) (lf 117661167542358) (lf 18144022470681) (lf 18144022470681)) (node (lf 8523341883) (lf 14765416540) (lf 8523341883) (lf 8523341883)) (node (lf 128108608643271) (lf 8707800060372300988486) (lf 128108608643271) (lf 128108608643271)) (lf 3293461))) (node (node (node (lf 1597603) (lf 3162463) (lf 1597603) (lf 1597603)) (node (lf 2751766537) (lf 6641584557038233780252) (lf 2751766537) (lf 2751766537)) (node (lf 876635) (lf 8707800026287440527368) (lf 876635) (lf 876635)) (lf 909393)) (node (node (lf 14027071625) (lf 756690508633669660) (lf 14027071625) (lf 14027071625)) (node (lf 1532083) (lf 7896071247040891846696) (lf 1532083) (lf 1532083)) (node (lf 189124053729304) (lf 122058407919676) (lf 189124053729304) (lf 189124053729304)) (lf 9445854497302812360888)) (node (node (lf 8043618172539877081226) (lf 1144021519279570988) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1548349) (lf 1035953272043389028) (lf 1548349) (lf 1548349)) (node (lf 6913040483) (lf 8781650062872800903194) (lf 6913040483) (lf 6913040483)) (lf 9445881521099734106334)) (node (node (lf 12953329823) (lf 1144030866671910996) (lf 12953329823) (lf 12953329823)) (node (lf 70922862567457) (lf 936847138313863182) (lf 70922862567457) (lf 70922862567457)) (node (lf 66527500754985) (lf 9445795929609149972560) (lf 66527500754985) (lf 66527500754985)) (lf 3227941))) (node (node (node (lf 2617319431) (lf 3482023) (lf 2617319431) (lf 2617319431)) (node (lf 1044936279962468488) (lf 9150359765465805717532) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 6375989263) (lf 87971265249306) (lf 6375989263) (lf 6375989263)) (lf 2007251)) (node (node (lf 3557007379) (lf 1026927927893983260) (lf 3557007379) (lf 3557007379)) (node (lf 1515699) (lf 6862999537914772619308) (lf 1515699) (lf 1515699)) (node (lf 9224371956933029675162) (lf 127556637229126) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 16846250171)) (node (node (lf 121508719763613) (lf 109964250480692) (lf 121508719763613) (lf 121508719763613)) (node (lf 68723839311901) (lf 806234502379896840) (lf 68723839311901) (lf 68723839311901)) (node (lf 64328208785445) (lf 990899676335603754) (lf 64328208785445) (lf 64328208785445)) (lf 141304359002361)) (node (node (lf 11208532131) (lf 1135043458626453624) (lf 11208532131) (lf 11208532131)) (node (lf 581699) (lf 114361222430762) (lf 581699) (lf 581699)) (lf 1049465172316979368) (lf 3522869))) (node (node (node (lf 1122313) (lf 3441021) (lf 1122313) (lf 1122313)) (node (lf 7315365933) (lf 7822284264148849655836) (lf 7315365933) (lf 7315365933)) (node (lf 5704933445) (lf 114359947362336) (lf 5704933445) (lf 5704933445)) (lf 8121131093)) (node (node (lf 10671546515) (lf 774711504212951080) (lf 10671546515) (lf 10671546515)) (node (lf 4362543157) (lf 9298276000423524368428) (lf 4362543157) (lf 4362543157)) (node (lf 1135028616763703452) (lf 129757271130206) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 141304224768189)) (node (node (lf 105014166282395) (lf 1144021520219095098) (lf 105014166282395) (lf 105014166282395)) (node (lf 139101174472877) (lf 12013797408) (lf 139101174472877) (lf 139101174472877)) (node (lf 128108474179749) (lf 8191291225207982391364) (lf 128108474179749) (lf 128108474179749)) (lf 3383707)) (node (node (lf 99517413531813) (lf 7822176175558769311768) (lf 99517413531813) (lf 99517413531813)) (node (lf 1026930679425286276) (lf 1044943977214443590) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 1941613) (lf 3227973)))) (node (node (node (node (lf 1204357) (lf 3162451) (lf 1204357) (lf 1204357)) (node (lf 11745435815) (lf 9150449835259330035736) (lf 11745435815) (lf 11745435815)) (node (lf 128107132035269) (lf 127552476479496) (lf 128107132035269) (lf 128107132035269)) (lf 140203773452463)) (node (node (lf 1269899) (lf 109964250251288) (lf 1269899) (lf 1269899)) (node (lf 385069) (lf 7896161313535881281566) (lf 385069) (lf 385069)) (node (lf 118211661586583) (lf 13288128554) (lf 118211661586583) (lf 118211661586583)) (lf 2040055)) (node (node (lf 101165808427144) (lf 878300894926897196) (lf 101165808427144) (lf 101165808427144)) (node (lf 33539064422427) (lf 8486466149786613104704) (lf 33539064422427) (lf 33539064422427)) (node (lf 17248805073) (lf 7674584209669826576410) (lf 17248805073) (lf 17248805073)) (lf 70927023726687)) (node (node (lf 10625612834976808796184) (lf 126457260564582) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 12953575599) (lf 15570108467) (lf 12953575599) (lf 12953575599)) (node (lf 131407143526599) (lf 8781641079862801956934) (lf 131407143526599) (lf 131407143526599)) (lf 3277083))) (node (node (node (lf 2483101701) (lf 3342687) (lf 2483101701) (lf 2483101701)) (node (lf 89464347826474012186542088) (lf 8412471988117571960860) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 1925339) (lf 90169483231246) (lf 1925339) (lf 1925339)) (lf 1056877)) (node (node (lf 13959954574) (lf 810733704162213916) (lf 13959954574) (lf 13959954574)) (node (lf 4094074917) (lf 963880282695057448) (lf 4094074917) (lf 4094074917)) (node (lf 8255152219) (lf 140750105870396) (lf 8255152219) (lf 8255152219)) (lf 2056315)) (node (node (lf 51129505521691) (lf 109964250431534) (lf 51129505521691) (lf 51129505521691)) (node (lf 68723839311931) (lf 1144040762612105318) (lf 68723839311931) (lf 68723839311931)) (node (lf 15504023779) (lf 8560136014899087638560) (lf 15504023779) (lf 15504023779)) (lf 9408965512754617893054)) (node (node (lf 10805813401) (lf 1135024766928781398) (lf 10805813401) (lf 10805813401)) (node (lf 141300197744829) (lf 882803943993278496) (lf 141300197744829) (lf 141300197744829)) (lf 8121032745) (lf 3162411))) (node (node (node (lf 4764917767) (lf 3252619) (lf 4764917767) (lf 4764917767)) (node (lf 90068884478223274941366282) (lf 9150368772665060474908) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1712329) (lf 114359544709146) (lf 1712329) (lf 1712329)) (lf 2023635)) (node (node (lf 5704687645) (lf 1135014318951071772) (lf 5704687645) (lf 5704687645)) (node (lf 2023609) (lf 900822191598682156) (lf 2023609) (lf 2023609)) (node (lf 1567303803656110108) (lf 120960238452816) (lf 1567303803656110108) (lf 1567303803656110108)) (lf 70926889492573)) (node (node (lf 120958896808090) (lf 1026927929504596020) (lf 120958896808090) (lf 120958896808090)) (node (lf 95509714830349899919622172) (lf 990890333439754248) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 107598678076773038304034852) (lf 1044949469739221034) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 141304358969537)) (node (node (lf 29140078370853) (lf 6198808653873847435288) (lf 29140078370853) (lf 29140078370853)) (node (lf 1630403) (lf 1071960077420576828) (lf 1630403) (lf 1630403)) (lf 1925227) (lf 3522871))) (node (node (node (lf 9740061028098481635332) (lf 3408255) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 15839109284) (lf 954873082634993692) (lf 15839109284) (lf 15839109284)) (node (lf 7852433477) (lf 129753110380576) (lf 7852433477) (lf 7852433477)) (lf 7852564533)) (node (node (lf 14429642887) (lf 878300894658461736) (lf 14429642887) (lf 14429642887)) (node (lf 4362543129) (lf 7822284274044454305838) (lf 4362543129) (lf 4362543129)) (node (lf 12913148743045081579550) (lf 130857453863016) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 141304224719085)) (node (node (lf 122606352326799) (lf 963877535526600768) (lf 122606352326799) (lf 122606352326799)) (node (lf 139100905971869) (lf 2023466) (lf 139100905971869) (lf 139100905971869)) (node (lf 134705543946405) (lf 8560280149878373056580) (lf 134705543946405) (lf 134705543946405)) (lf 3260681)) (node (node (lf 125905424130181) (lf 6641602569237720039448) (lf 125905424130181) (lf 125905424130181)) (node (lf 12027736550504854511682) (lf 1062963873282097232) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 139104127639781) (lf 3162439))))) (node (node (node (node (node (lf 155653) (lf 3162443) (lf 155653) (lf 155653)) (node (lf 6641602578041397330052) (lf 8412490000317058220056) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1035945575462789314) (lf 78074452492296) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 130307833233580)) (node (node (lf 11342520453) (lf 878287699444989976) (lf 11342520453) (lf 11342520453)) (node (lf 7449468943) (lf 1144024266984898588) (lf 7449468943) (lf 7449468943)) (node (lf 1098999269653364932) (lf 107763145932836) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 16712114357)) (node (node (lf 270361) (lf 109964250382376) (lf 270361) (lf 270361)) (node (lf 12416622761) (lf 7822284277342989189172) (lf 12416622761) (lf 12416622761)) (node (lf 14967070879) (lf 8707556835206096961550) (lf 14967070879) (lf 14967070879)) (lf 139104664527069)) (node (node (lf 7010483411371519295630) (lf 1116999922857476160) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 9298023808194401632412) (lf 16577495108) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 9003074083391570215076) (lf 9445732872617296904260) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3244303))) (node (node (node (lf 1335431) (lf 3342681) (lf 1335431) (lf 1335431)) (node (lf 11745419399) (lf 1135017067461705752) (lf 11745419399) (lf 11745419399)) (node (lf 936859236700815496) (lf 8707583853505326350344) (lf 936859236700815496) (lf 936859236700815496)) (lf 1144045712696983726)) (node (node (lf 10671480967) (lf 1026927927625547800) (lf 10671480967) (lf 10671480967)) (node (lf 368681) (lf 900814494748737576) (lf 368681) (lf 368681)) (node (lf 1108007568553853078) (lf 15838576682) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 8121131113)) (node (node (lf 85232590957989897410068490) (lf 109964250415148) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 138001394393243) (lf 9372062987713613070400) (lf 138001394393243) (lf 138001394393243)) (node (lf 17248788641) (lf 8707745992987516633114) (lf 17248788641) (lf 17248788641)) (lf 141304358985919)) (node (node (lf 1297071879269613592) (lf 139651399639166) (lf 1297071879269613592) (lf 1297071879269613592)) (node (lf 17114325179) (lf 16577822828) (lf 17114325179) (lf 17114325179)) (node (lf 9076843046387410583718) (lf 8781713137456840015942) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3178785))) (node (node (node (lf 11074084997) (lf 3457381) (lf 11074084997) (lf 11074084997)) (node (lf 128105521160357) (lf 6862963500321660567580) (lf 128105521160357) (lf 128105521160357)) (node (lf 6376005711) (lf 114358739402766) (lf 6376005711) (lf 6376005711)) (lf 13577380159482921549904)) (node (node (lf 221203) (lf 109961632899100) (lf 221203) (lf 221203)) (node (lf 846777897163571364) (lf 1144024267790204968) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 16846135515) (lf 127556503011396) (lf 16846135515) (lf 16846135515)) (lf 17114833147)) (node (node (lf 6241394717) (lf 1135014320159031342) (lf 6241394717) (lf 6241394717)) (node (lf 68723570860077) (lf 9150621013826612281444) (lf 68723570860077) (lf 68723570860077)) (node (lf 15772442787) (lf 8560226086891635212320) (lf 15772442787) (lf 15772442787)) (lf 8658083961)) (node (node (lf 1319065) (lf 1135032459752079460) (lf 1319065) (lf 1319065)) (node (lf 869299194305118368) (lf 1112496871106445348) (lf 869299194305118368) (lf 869299194305118368)) (lf 136904835915945) (lf 3326251))) (node (node (node (lf 13355786375) (lf 3473785) (lf 13355786375) (lf 13355786375)) (node (lf 3020251173) (lf 7822230220953321111580) (lf 3020251173) (lf 3020251173)) (node (lf 14295916691) (lf 130852219371546) (lf 14295916691) (lf 14295916691)) (lf 1859795)) (node (node (lf 10182981059645553131524) (lf 878307491057238046) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 1564823) (lf 9298023798844391161900) (lf 1564823) (lf 1564823)) (node (lf 16980353243) (lf 140751448047696) (lf 16980353243) (lf 16980353243)) (lf 114852675792889672658419804)) (node (node (lf 34636831121423) (lf 864793392365174842) (lf 34636831121423) (lf 34636831121423)) (node (lf 139100906021045) (lf 1153019920025387016) (lf 139100906021045) (lf 139100906021045)) (node (lf 130307497681061) (lf 8781532987974186729532) (lf 130307497681061) (lf 130307497681061)) (lf 17249018049)) (node (node (lf 88255274378863047984037892) (lf 7895909108658213191704) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1459212463387459588) (lf 1112516664463523908) (lf 1459212463387459588) (lf 1459212463387459588)) (lf 8255266859) (lf 3350935)))) (node (node (node (node (lf 286727) (lf 3342667) (lf 286727) (lf 286727)) (node (lf 8412526040113556504708) (lf 900815593186639896) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1035945575395639430) (lf 9127149576) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 1957999)) (node (node (lf 13490266249) (lf 878297595049787416) (lf 13490266249) (lf 13490266249)) (node (lf 104465350049934) (lf 900812295054360606) (lf 104465350049934) (lf 104465350049934)) (node (lf 1098999269653364932) (lf 122056797306916) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 16443547861)) (node (node (lf 88520954929289) (lf 1026927928699289640) (lf 88520954929289) (lf 88520954929289)) (node (lf 12953526425) (lf 7896071256936496496698) (lf 12953526425) (lf 12953526425)) (node (lf 140202699612375) (lf 8707745986390446866446) (lf 140202699612375) (lf 140202699612375)) (lf 9445872513900345131228)) (node (node (lf 8191210140627843072142) (lf 116561655455828) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 4362592287) (lf 13960110160) (lf 4362592287) (lf 4362592287)) (node (lf 57731273252903) (lf 8781713136357328388164) (lf 57731273252903) (lf 57731273252903)) (lf 3195157))) (node (node (node (lf 1597579) (lf 3277149) (lf 1597579) (lf 1597579)) (node (lf 1384489) (lf 9150296715071022415900) (lf 1384489) (lf 1384489)) (node (lf 745551) (lf 990866690986557448) (lf 745551) (lf 745551)) (lf 909417)) (node (node (lf 10805698697) (lf 1134990678310223896) (lf 10805698697) (lf 10805698697)) (node (lf 434227) (lf 900822191330246696) (lf 434227) (lf 434227)) (node (lf 8120868889) (lf 108864268189756) (lf 8120868889) (lf 8120868889)) (lf 136905641238713)) (node (node (lf 8043492070650799079562) (lf 1026927928967725100) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 9224227824150620029082) (lf 1035945575461994582) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 140752388325536) (lf 9445669799132769419290) (lf 140752388325536) (lf 140752388325536)) (lf 140204578824383)) (node (node (lf 10805829785) (lf 1035944475614822484) (lf 10805829785) (lf 10805829785)) (node (lf 1581121) (lf 17181335680) (lf 1581121) (lf 1581121)) (node (lf 57731273498665) (lf 8707908152260916215888) (lf 57731273498665) (lf 57731273498665)) (lf 3326241))) (node (node (node (lf 1105927) (lf 3424615) (lf 1105927) (lf 1105927)) (node (lf 1044936279962468516) (lf 7895981168451274506268) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 7449731143) (lf 129751902421006) (lf 7449731143) (lf 7449731143)) (lf 2023669)) (node (node (lf 14161240211) (lf 963856091493089308) (lf 14161240211) (lf 14161240211)) (node (lf 1098981675319574692) (lf 9150611973642008690728) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 14967070875) (lf 114362497499206) (lf 14967070875) (lf 14967070875)) (lf 17114816747)) (node (node (lf 103914654638235) (lf 864790093830291508) (lf 103914654638235) (lf 103914654638235)) (node (lf 68723839311925) (lf 9127780360) (lf 68723839311925) (lf 68723839311925)) (node (lf 59930430971941) (lf 8707745998485074772004) (lf 59930430971941) (lf 59930430971941)) (lf 70926889590849)) (node (node (lf 2885984291) (lf 1117019164512288870) (lf 2885984291) (lf 2885984291)) (node (lf 1153027620231119008) (lf 1153019921904435236) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 136904835670185) (lf 3391797))) (node (node (node (lf 13355901063) (lf 3375485) (lf 13355901063) (lf 13355901063)) (node (lf 59926403964965) (lf 900822190524940316) (lf 59926403964965) (lf 59926403964965)) (node (lf 8043744303020015894674) (lf 103364830920736) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 2007157)) (node (node (lf 10671562903) (lf 1026907585788018718) (lf 10671562903) (lf 10671562903)) (node (lf 2023575) (lf 7896161321232462676012) (lf 2023575) (lf 2023575)) (node (lf 14832803997) (lf 130856648556636) (lf 14832803997) (lf 14832803997)) (lf 114852675792886373586534460)) (node (node (lf 86441664369572614550765582) (lf 954870335869190202) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 106115557138605) (lf 16577052686) (lf 106115557138605) (lf 106115557138605)) (node (lf 130307766132901) (lf 8707755023276515573828) (lf 130307766132901) (lf 130307766132901)) (lf 3227907)) (node (node (lf 99517413499043) (lf 6420223625954293252120) (lf 99517413499043) (lf 99517413499043)) (node (lf 125907571875973) (lf 1112519962998456388) (lf 125907571875973) (lf 125907571875973)) (lf 16040943843) (lf 3547567)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260753) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6912548903) (lf 900825488791437336) (lf 6912548903) (lf 6912548903)) (node (lf 128107132035271) (lf 114358336749576) (lf 128107132035271) (lf 128107132035271)) (lf 69826438291503)) (node (node (lf 221195) (lf 864774700667502616) (lf 221195) (lf 221195)) (node (lf 1071961176664227982) (lf 7084333437505344225310) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 103367511432038389123694614) (lf 140748495257636) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 1040503)) (node (node (lf 101165808427158) (lf 1144021519011135528) (lf 101165808427158) (lf 101165808427158)) (node (lf 16711622809) (lf 1117002671636545600) (lf 16711622809) (lf 16711622809)) (node (lf 14967087313) (lf 8707854072781503954958) (lf 14967087313) (lf 14967087313)) (lf 9335178535360133824700)) (node (node (lf 35736342749213) (lf 125357748478052) (lf 35736342749213) (lf 35736342749213)) (node (lf 8523341871) (lf 16577691740) (lf 8523341871) (lf 8523341871)) (node (lf 131407277777095) (lf 8781587036667273412678) (lf 131407277777095) (lf 131407277777095)) (lf 3326229))) (node (node (node (lf 7158066364012550996100) (lf 3211615) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7046766629) (lf 6862945485923151052828) (lf 7046766629) (lf 7046766629)) (node (lf 12175328519692063621130) (lf 8560280116893024223240) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 8657936489)) (node (node (lf 10738581640) (lf 878294296783290396) (lf 10738581640) (lf 10738581640)) (node (lf 1466531) (lf 8412580081105698816040) (lf 1466531) (lf 1466531)) (node (lf 1794139) (lf 127555966140476) (lf 1794139) (lf 1794139)) (lf 1153058410315284664)) (node (node (lf 1286173) (lf 878300895061114926) (lf 1286173) (lf 1286173)) (node (lf 35738222026805) (lf 1117018065336205412) (lf 35738222026805) (lf 35738222026805)) (node (lf 7181475939) (lf 9445777885523826507802) (lf 7181475939) (lf 7181475939)) (lf 9445881521099734106302)) (node (node (lf 1319071) (lf 1026938375871692886) (lf 1319071) (lf 1319071)) (node (lf 8657575969) (lf 1044933529370951694) (lf 8657575969) (lf 8657575969)) (node (lf 8121032805) (lf 8781713156148537688168) (lf 8121032805) (lf 8121032805)) (lf 3260709))) (node (node (node (lf 4764803079) (lf 3391859) (lf 4764803079) (lf 4764803079)) (node (lf 1044936279962452104) (lf 9297933718055750565916) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 7449731087) (lf 103364428267546) (lf 7449731087) (lf 7449731087)) (lf 2007219)) (node (node (lf 3557007385) (lf 1116978478823964700) (lf 3557007385) (lf 3557007385)) (node (lf 1564857) (lf 7084360466799689891884) (lf 1564857) (lf 1564857)) (node (lf 1810525) (lf 129755660517446) (lf 1810525) (lf 1810525)) (lf 16846119099)) (node (node (lf 103364831715482) (lf 954870335466537012) (lf 103364831715482) (lf 103364831715482)) (node (lf 33538661785629) (lf 882803942382665736) (lf 33538661785629) (lf 33538661785629)) (node (lf 107598678076773038304280644) (lf 1044942872669356074) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 17249067261)) (node (node (lf 15235063971) (lf 1144050657881211000) (lf 15235063971) (lf 15235063971)) (node (lf 680003) (lf 130853897093162) (lf 680003) (lf 680003)) (lf 9150634525732254580904) (lf 3359031))) (node (node (node (lf 9740061028098481635332) (lf 3539325) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 130304812884133) (lf 7896071240443822080028) (lf 130304812884133) (lf 130304812884133)) (node (lf 6241820741) (lf 120957017227296) (lf 6241820741) (lf 6241820741)) (lf 8121131061)) (node (node (lf 14429642899) (lf 878296496611885096) (lf 14429642899) (lf 14429642899)) (node (lf 3825639465) (lf 9372062976718496792620) (lf 3825639465) (lf 3825639465)) (node (lf 1826911) (lf 130856782774366) (lf 1826911) (lf 1826911)) (lf 139105067180253)) (node (node (lf 122606352326811) (lf 109964048818240) (lf 122606352326811) (lf 122606352326811)) (node (lf 139101174472861) (lf 16577200160) (lf 139101174472861) (lf 139101174472861)) (node (lf 134706081079493) (lf 8560226106682844512324) (lf 134706081079493) (lf 134706081079493)) (lf 3178761)) (node (node (lf 95119098552453) (lf 7895963151853741735960) (lf 95119098552453) (lf 95119098552453)) (node (lf 8412670170696942895236) (lf 1153030368271532102) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 8389501029) (lf 3260741)))) (node (node (node (node (lf 1335429) (lf 3408215) (lf 1335429) (lf 1335429)) (node (lf 11342766215) (lf 9371810764144247308312) (lf 11342766215) (lf 11342766215)) (node (lf 114912455598217) (lf 129751499767816) (lf 114912455598217) (lf 114912455598217)) (lf 139654017663206)) (node (node (lf 1171471) (lf 954846689523949592) (lf 1171471) (lf 1171471)) (node (lf 4362461225) (lf 9150539910550412492830) (lf 4362461225) (lf 4362461225)) (node (lf 122609976533143) (lf 13959299114) (lf 122609976533143) (lf 122609976533143)) (lf 2089207)) (node (node (lf 1269787) (lf 878304193461829676) (lf 1269787) (lf 1269787)) (node (lf 34638576050203) (lf 9150548936441364922432) (lf 34638576050203) (lf 34638576050203)) (node (lf 14966988961) (lf 891797393312661530) (lf 14966988961) (lf 14966988961)) (lf 115457138711704186634747998)) (node (node (lf 1297054836638056472) (lf 136352864755832) (lf 1297054836638056472) (lf 1297054836638056472)) (node (lf 12953575583) (lf 15570722920) (lf 12953575583) (lf 12953575583)) (node (lf 131407143526567) (lf 8781650087062056714310) (lf 131407143526567) (lf 131407143526567)) (lf 3293467))) (node (node (node (lf 4630585349) (lf 3514795) (lf 4630585349) (lf 4630585349)) (node (lf 92919941079177) (lf 9150341751067296202780) (lf 92919941079177) (lf 92919941079177)) (node (lf 1794187) (lf 9529802766) (lf 1794187) (lf 1794187)) (lf 893009)) (node (node (lf 114359947870344) (lf 878300893853155356) (lf 114359947870344) (lf 114359947870344)) (node (lf 93091568025198314593337380) (lf 1026930677478359080) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6241869851) (lf 108864805060676) (lf 6241869851) (lf 6241869851)) (lf 8523849851)) (node (node (lf 4093878299) (lf 954870335063883822) (lf 4093878299) (lf 4093878299)) (node (lf 33539064504365) (lf 1135043458961997944) (lf 33539064504365) (lf 33539064504365)) (node (lf 15772459235) (lf 7674728328156437577760) (lf 15772459235) (lf 15772459235)) (lf 2105473)) (node (node (lf 12953329821) (lf 1144031966183538774) (lf 12953329821) (lf 12953329821)) (node (lf 141300197744801) (lf 936836688792412192) (lf 141300197744801) (lf 141300197744801)) (lf 136904835916005) (lf 3195179))) (node (node (node (lf 4765048839) (lf 3375481) (lf 4765048839) (lf 4765048839)) (node (lf 90068884532267570048622602) (lf 9297942725255005323292) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 5839167571) (lf 120956614574106) (lf 5839167571) (lf 5839167571)) (lf 2023603)) (node (node (lf 10182836931263069306884) (lf 1144021518205829148) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 1564851) (lf 9297996777246626889772) (lf 1564851) (lf 1564851)) (node (lf 1567320846287716380) (lf 122059750096976) (lf 1567320846287716380) (lf 1567320846287716380)) (lf 70926889492541)) (node (node (lf 120958896832669) (lf 1035935128759353396) (lf 120958896832669) (lf 120958896832669)) (node (lf 106115557187757) (lf 999897532694511624) (lf 106115557187757) (lf 106115557187757)) (node (lf 130307766132963) (lf 1153035862406725674) (lf 130307766132963) (lf 130307766132963)) (lf 17249067201)) (node (node (lf 55528357437477) (lf 6346382606463792283672) (lf 55528357437477) (lf 55528357437477)) (node (lf 1728707) (lf 1112497972765573188) (lf 1728707) (lf 1728707)) (lf 7449976939) (lf 3359035))) (node (node (node (lf 1188972293469052932) (lf 3441023) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 15839232173) (lf 963880281889751068) (lf 15839232173) (lf 15839232173)) (node (lf 696389) (lf 130852622024736) (lf 696389) (lf 696389)) (lf 7852433461)) (node (node (lf 7895918115861830975622) (lf 837761898996252712) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8120705081) (lf 954873083842953262) (lf 8120705081) (lf 8120705081)) (node (lf 12913288357382577569822) (lf 140753058660456) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 141304224719037)) (node (node (lf 105014032031887) (lf 1026926277485690944) (lf 105014032031887) (lf 105014032031887)) (node (lf 139100905906333) (lf 12617932860) (lf 139100905906333) (lf 139100905906333)) (node (lf 9003074085041039229124) (lf 8707854102468317904964) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3293449)) (node (node (lf 99517413499013) (lf 7084324427007554584600) (lf 99517413499013) (lf 99517413499013)) (node (lf 12027664488512300269574) (lf 1071977669606621276) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 130307900350637) (lf 3211591))))) (node (node (node (node (node (lf 286725) (lf 3195211) (lf 286725) (lf 286725)) (node (lf 8412526040113757855906) (lf 9150359763266782461976) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 963880284776317062) (lf 84671522357256) (lf 963880284776317062) (lf 963880284776317062)) (lf 138554371817644)) (node (node (lf 13490004101) (lf 711652313336627224) (lf 13490004101) (lf 13490004101)) (node (lf 61026049810447) (lf 9150611967044938924060) (lf 61026049810447) (lf 61026049810447)) (node (lf 120960574963908) (lf 108862657576996) (lf 120960574963908) (lf 120960574963908)) (lf 16980549861)) (node (node (lf 204809) (lf 954870334661230632) (lf 204809) (lf 204809)) (node (lf 12416622745) (lf 7896071253637961613364) (lf 12416622745) (lf 12416622745)) (node (lf 17114587351) (lf 9445426598155821203470) (lf 17114587351) (lf 17114587351)) (lf 139104664527037)) (node (node (lf 8191075032088930599054) (lf 1135012668542779456) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 9298010295745849426076) (lf 13289021510) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 9003074085041038983332) (lf 8707908145663846449220) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3260687))) (node (node (node (lf 1597575) (lf 3178845) (lf 1597575) (lf 1597575)) (node (lf 15503581351) (lf 1144024266716463128) (lf 15503581351) (lf 15503581351)) (node (lf 1044945627757707400) (lf 9445453616455050592264) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 7449976937)) (node (node (lf 11745222791) (lf 1035935126880305176) (lf 11745222791) (lf 11745222791)) (node (lf 532525) (lf 7822194198753371848744) (lf 532525) (lf 532525)) (node (lf 8120885333) (lf 15972810794) (lf 8120885333) (lf 8120885333)) (lf 8658034793)) (node (node (lf 102815008792731) (lf 954870334929666092) (lf 102815008792731) (lf 102815008792731)) (node (lf 138001528610971) (lf 9372081002112122585152) (lf 138001528610971) (lf 138001528610971)) (node (lf 17248690337) (lf 7674737332057157451802) (lf 17248690337) (lf 17248690337)) (lf 141304358887647)) (node (node (lf 10805829789) (lf 139651400097918) (lf 10805829789) (lf 10805829789)) (node (lf 12819226783) (lf 15972810803) (lf 12819226783) (lf 12819226783)) (node (lf 9076870067985174806694) (lf 8707854109065387671632) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3211553))) (node (node (node (lf 13221568645) (lf 3539301) (lf 13221568645) (lf 13221568645)) (node (lf 128104447385737) (lf 7084324429206577840156) (lf 128104447385737) (lf 128104447385737)) (node (lf 7449747535) (lf 120955809267726) (lf 7449747535) (lf 7449747535)) (lf 1007733)) (node (node (lf 1812127763) (lf 109964250284060) (lf 1812127763) (lf 1812127763)) (node (lf 9002857885867424759972) (lf 8486466136592473571368) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14832853147) (lf 129755526299716) (lf 14832853147) (lf 14832853147)) (lf 16980599019)) (node (node (lf 51131384602653) (lf 1144021519413788718) (lf 51131384602653) (lf 51131384602653)) (node (lf 68723570860061) (lf 9372081032898448162936) (lf 68723570860061) (lf 68723570860061)) (node (lf 8634112179769926238370) (lf 8707800039481580060704) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 70927023808577)) (node (node (lf 12953329817) (lf 1135032463510175844) (lf 12953329817) (lf 12953329817)) (node (lf 1153027620231151800) (lf 936847139790258212) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 136904835899593) (lf 3178801))) (node (node (node (lf 10134610055) (lf 3539321) (lf 10134610055) (lf 10134610055)) (node (lf 4094009387) (lf 9150395794262824747036) (lf 4094009387) (lf 4094009387)) (node (lf 14698602707) (lf 140747824168986) (lf 14698602707) (lf 14698602707)) (lf 1859763)) (node (node (lf 10182981059645553180676) (lf 109961767116830) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 2023615) (lf 9371810775139363586092) (lf 2023615) (lf 2023615)) (node (lf 14832853149) (lf 122060555403356) (lf 14832853149) (lf 14832853149)) (lf 114852675792889672658419772)) (node (node (lf 52229017165839) (lf 878307492936286266) (lf 52229017165839) (lf 52229017165839)) (node (lf 103916399599773) (lf 9529876494) (lf 103916399599773) (lf 103916399599773)) (node (lf 125909316706469) (lf 9445615774628938547260) (lf 125909316706469) (lf 125909316706469)) (lf 1157564759124410560)) (node (node (lf 88255274414894044026257412) (lf 8412417942723020161048) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1459221259480481796) (lf 1062957276212330564) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 16040960235) (lf 3408193)))) (node (node (node (node (lf 286739) (lf 3178833) (lf 286739) (lf 286739)) (node (lf 8412526040113757855876) (lf 7822203197156533583896) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 114912455614661) (lf 103363220307976) (lf 114912455614661) (lf 114912455614661)) (lf 8523735143)) (node (node (lf 110512261243017) (lf 878300893584719896) (lf 110512261243017) (lf 110512261243017)) (node (lf 130854635823270) (lf 6420241643651337650206) (lf 130854635823270) (lf 130854635823270)) (node (lf 134155184283844) (lf 127554355527716) (lf 134155184283844) (lf 134155184283844)) (lf 16443547829)) (node (node (lf 101715631349897) (lf 1035935127954047016) (lf 101715631349897) (lf 101715631349897)) (node (lf 16711688377) (lf 9298023806540972556346) (lf 16711688377) (lf 16711688377)) (node (lf 122610245099679) (lf 8781532962685419290638) (lf 122610245099679) (lf 122610245099679)) (lf 9445872513900345131196)) (node (node (lf 8191210140077751713934) (lf 116561655914580) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8523358271) (lf 13959618640) (lf 8523358271) (lf 8523358271)) (node (lf 108203214782563847118798886) (lf 9445795923012080205892) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3227925))) (node (node (node (lf 1335443) (lf 3293533) (lf 1335443) (lf 1335443)) (node (lf 2751782949) (lf 6346436651858344083484) (lf 2751782949) (lf 2751782949)) (node (lf 876623) (lf 8560172030501967134728) (lf 876623) (lf 876623)) (lf 8657952849)) (node (node (lf 14026924169) (lf 1135014318682636312) (lf 14026924169) (lf 14026924169)) (node (lf 483379) (lf 900825489865179176) (lf 483379) (lf 483379)) (node (lf 189124053745748) (lf 114361826410556) (lf 189124053745748) (lf 189124053745748)) (lf 141303956185273)) (node (node (lf 8043618172539944263818) (lf 1116999921515298860) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1126003273486450842) (lf 1117010368754810966) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 140752388227232) (lf 8560289133987883630618) (lf 140752388227232) (lf 140752388227232)) (lf 140204578693311)) (node (node (lf 106113677910169) (lf 1117009268907638868) (lf 106113677910169) (lf 106113677910169)) (node (lf 4362575905) (lf 17181892736) (lf 4362575905) (lf 4362575905)) (node (lf 8121032807) (lf 8781695128555888640080) (lf 8121032807) (lf 8121032807)) (lf 3178789))) (node (node (node (lf 1006706695) (lf 3285391) (lf 1006706695) (lf 1006706695)) (node (lf 1044928033423917192) (lf 8412490002516081475612) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 5302181903) (lf 130851414065166) (lf 5302181903) (lf 5302181903)) (lf 2056437)) (node (node (lf 945853788618670227) (lf 963877533110681628) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 417831) (lf 9150620980841263448104) (lf 417831) (lf 417831)) (node (lf 14698569883) (lf 120959567364166) (lf 14698569883) (lf 14698569883)) (lf 17114816731)) (node (node (lf 121506840682651) (lf 878307492533633076) (lf 121506840682651) (lf 121506840682651)) (node (lf 35738221912093) (lf 16577003528) (lf 35738221912093) (lf 35738221912093)) (node (lf 57731139018789) (lf 7674737337554715590692) (lf 57731139018789) (lf 57731139018789)) (lf 8658067521)) (node (node (lf 2886000675) (lf 1144040762276560998) (lf 2886000675) (lf 2886000675)) (node (lf 1153027620096901280) (lf 107764152565802) (lf 1153027620096901280) (lf 1153027620096901280)) (lf 1117020816129425608) (lf 3424565))) (node (node (node (lf 13356032135) (lf 3391869) (lf 13356032135) (lf 13356032135)) (node (lf 4094009381) (lf 9297996768450533867548) (lf 4094009381) (lf 4094009381)) (node (lf 1744981) (lf 107762877497376) (lf 1744981) (lf 1744981)) (lf 8389599349)) (node (node (lf 10268893319) (lf 1116979578335592478) (lf 10268893319) (lf 10268893319)) (node (lf 9076653869361316282518) (lf 9150539918246993887276) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 16980353181) (lf 140752253354076) (lf 16980353181) (lf 16980353181)) (lf 141304224768237)) (node (node (lf 88521357615255) (lf 1026922978950807610) (lf 88521357615255) (lf 88521357615255)) (node (lf 139101174472885) (lf 12013748250) (lf 139101174472885) (lf 139101174472885)) (node (lf 134705812644037) (lf 8781541999571487998020) (lf 134705812644037) (lf 134705812644037)) (lf 3318163)) (node (node (lf 125905692565667) (lf 7084306412609045069848) (lf 125905692565667) (lf 125905692565667)) (node (lf 1026937276696404162) (lf 1153029268759904324) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 16846282987) (lf 3178821)))) (node (node (node (node (lf 1106053) (lf 3293521) (lf 1106053) (lf 1106053)) (node (lf 6912598055) (lf 7822284261949826400280) (lf 6912598055) (lf 6912598055)) (node (lf 114912455614601) (lf 120955406614536) (lf 114912455614601) (lf 114912455614601)) (lf 131407411994799)) (node (node (lf 352267) (lf 878307490654584856) (lf 352267) (lf 352267)) (node (lf 3154485289) (lf 1117002669354844190) (lf 3154485289) (lf 3154485289)) (node (lf 122609976631495) (lf 12616957994) (lf 122609976631495) (lf 122609976631495)) (lf 974951)) (node (node (lf 101165338640520) (lf 783720902490964012) (lf 101165338640520) (lf 101165338640520)) (node (lf 9150449853405299277976) (lf 1144024269400817728) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 17248805085) (lf 8707863079980758712334) (lf 17248805085) (lf 17248805085)) (lf 9445872510601273245884)) (node (node (lf 35736342749209) (lf 125357748936804) (lf 35736342749209) (lf 35736342749209)) (node (lf 8523341855) (lf 14899634270) (lf 8523341855) (lf 8523341855)) (node (lf 131407277777063) (lf 9445669823322025230406) (lf 131407277777063) (lf 131407277777063)) (lf 3162395))) (node (node (node (lf 1089541) (lf 3277151) (lf 1089541) (lf 1089541)) (node (lf 57727112224777) (lf 7084306414808068325404) (lf 57727112224777) (lf 57727112224777)) (node (lf 1794243) (lf 84671925010446) (lf 1794243) (lf 1794243)) (lf 893033)) (node (node (lf 114359947870344) (lf 774704907143184412) (lf 114359947870344) (lf 114359947870344)) (node (lf 1466515) (lf 9150449844055423057960) (lf 1466515) (lf 1466515)) (node (lf 6376104027) (lf 129754989428796) (lf 6376104027) (lf 6376104027)) (lf 1121531563521933496)) (node (node (lf 2214830107) (lf 878307492130979886) (lf 2214830107) (lf 2214830107)) (node (lf 35738222026797) (lf 1144039663100477540) (lf 35738222026797) (lf 35738222026797)) (node (lf 7181492323) (lf 7674584212968361459744) (lf 7181492323) (lf 7181492323)) (lf 9445881521099733975230)) (node (node (lf 10805813401) (lf 1035945575126450262) (lf 10805813401) (lf 10805813401)) (node (lf 96718788228421268288241696) (lf 1062947927880466446) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7047258153) (lf 9445804950002544263272) (lf 7047258153) (lf 7047258153)) (lf 3309861))) (node (node (node (lf 2617368583) (lf 3424627) (lf 2617368583) (lf 2617368583)) (node (lf 32438747488291) (lf 7084333436405832597532) (lf 32438747488291) (lf 32438747488291)) (node (lf 1712209) (lf 107762474844186) (lf 1712209) (lf 1712209)) (lf 2056439)) (node (node (lf 5704491033) (lf 1116999920441557020) (lf 5704491033) (lf 5704491033)) (node (lf 1515687) (lf 9297969755648862617644) (lf 1515687) (lf 1515687)) (node (lf 68725718556701) (lf 130855172161606) (lf 68725718556701) (lf 68725718556701)) (lf 9372081034554964132026)) (node (node (lf 120957017759898) (lf 963877534721294388) (lf 120957017759898) (lf 120957017759898)) (node (lf 68723570810925) (lf 1112496869227397128) (lf 68723570810925) (lf 68723570810925)) (node (lf 107598678076773038304280612) (lf 1062957271447273514) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 141304359002305)) (node (node (lf 1017911383462019235) (lf 1144052856904466556) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 811075) (lf 882808893070671932) (lf 811075) (lf 811075)) (lf 1117020816129196200) (lf 3408183))) (node (node (node (lf 1188963496369373188) (lf 3359103) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 12617883812) (lf 9150449837458353291292) (lf 12617883812) (lf 12617883812)) (node (lf 7852499029) (lf 122056528871456) (lf 7852499029) (lf 7852499029)) (lf 8389566565)) (node (node (lf 10671546503) (lf 783718703467708456) (lf 10671546503) (lf 10671546503)) (node (lf 3825639449) (lf 9372080991117006307372) (lf 3825639449) (lf 3825639449)) (node (lf 69825364418591) (lf 140752387571806) (lf 69825364418591) (lf 69825364418591)) (lf 139105067180221)) (node (node (lf 88521357582479) (lf 109964250579008) (lf 88521357582479) (lf 88521357582479)) (node (lf 103915996946589) (lf 12013830180) (lf 103915996946589) (lf 103915996946589)) (node (lf 134706081079461) (lf 8707800059272789360708) (lf 134706081079461) (lf 134706081079461)) (lf 3211529)) (node (node (lf 125905692598437) (lf 9150341748868272947224) (lf 125905692598437) (lf 125905692598437)) (node (lf 1026937276495052932) (lf 990906279244038224) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 7315693613) (lf 3293509)))) (node (node (node (node (lf 1597573) (lf 3211609) (lf 1597573) (lf 1597573)) (node (lf 15503532199) (lf 954873082366558232) (lf 15503532199) (lf 15503532199)) (node (lf 128106595131529) (lf 130851011411976) (lf 128106595131529) (lf 128106595131529)) (lf 131407344877742)) (node (node (lf 9961593097067773902854) (lf 954870333587488792) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 385065) (lf 9150548917749667250206) (lf 385065) (lf 385065)) (node (lf 1108007568553951430) (lf 14764703786) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 2023655)) (node (node (lf 32437673631771) (lf 864785695783780396) (lf 32437673631771) (lf 32437673631771)) (node (lf 94905178124558541550665770) (lf 9298122889031309770816) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 17248805025) (lf 1153006175592464410) (lf 17248805025) (lf 17248805025)) (lf 115457138711704186634747966)) (node (node (lf 10625612834976808796184) (lf 136352865214584) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 17114341567) (lf 15570231400) (lf 17114341567) (lf 17114341567)) (node (lf 131407143297191) (lf 9445732873716808532038) (lf 131407143297191) (lf 131407143297191)) (lf 3326235))) (node (node (node (lf 303109) (lf 3309923) (lf 303109) (lf 303109)) (node (lf 128104447402149) (lf 9297915703657241051164) (lf 128104447402149) (lf 128104447402149)) (node (lf 1925259) (lf 103363622961166) (lf 1925259) (lf 1925259)) (lf 1056873)) (node (node (lf 13959954568) (lf 837755301926486044) (lf 13959954568) (lf 13959954568)) (node (lf 103916265447589) (lf 1035937876733116456) (lf 103916265447589) (lf 103916265447589)) (node (lf 6376087579) (lf 114362363281476) (lf 6376087579) (lf 6376087579)) (lf 8389615723)) (node (node (lf 6241361947) (lf 1026916381881040942) (lf 6241361947) (lf 6241361947)) (node (lf 33539064504349) (lf 1144050658216755320) (lf 33539064504349) (lf 33539064504349)) (node (lf 15369789603) (lf 8707745996286051516448) (lf 15369789603) (lf 15369789603)) (lf 70927023841401)) (node (node (lf 1319069) (lf 1035953271707844708) (lf 1319069) (lf 1319069)) (node (lf 106115557171361) (lf 936836691409895456) (lf 106115557171361) (lf 106115557171361)) (lf 128108608659657) (lf 3244331))) (node (node (node (lf 9597689991) (lf 3408249) (lf 9597689991) (lf 9597689991)) (node (lf 90068884532266470469812234) (lf 6862999529118679597084) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 102157552558725185994768402) (lf 122056126218266) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 2056419)) (node (node (lf 10182981046451145162756) (lf 783713205909569566) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 1466535) (lf 900825490133614636) (lf 1466535) (lf 1466535)) (node (lf 12839492372788973043740) (lf 127557308317776) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 70926889361469)) (node (node (lf 1302559) (lf 1116999922052169780) (lf 1302559) (lf 1302559)) (node (lf 106115557187741) (lf 1044933528968298504) (lf 106115557187741) (lf 106115557187741)) (node (lf 128108474425541) (lf 1153049056546455594) (lf 128108474425541) (lf 128108474425541)) (lf 17249050873)) (node (node (lf 55528894308389) (lf 7084252369413516525592) (lf 55528894308389) (lf 55528894308389)) (node (lf 1859779) (lf 936856486645727300) (lf 1859779) (lf 1859779)) (lf 7315742763) (lf 3391803))) (node (node (node (lf 10268778631) (lf 3473791) (lf 10268778631) (lf 10268778631)) (node (lf 1433647) (lf 1026930676673052700) (lf 1433647) (lf 1433647)) (node (lf 6241820741) (lf 140748226822176) (lf 6241820741) (lf 6241820741)) (lf 16980582645)) (node (node (lf 1253401) (lf 864783496760524840) (lf 1253401) (lf 1253401)) (node (lf 8120639529) (lf 1144024268192858158) (lf 8120639529) (lf 8120639529)) (node (lf 12913288357382309134366) (lf 130857722298476) (lf 12913288357382309134366) (lf 12913288357382309134366)) (lf 141304224653533)) (node (node (lf 122606218076303) (lf 1026927930309902400) (lf 122606218076303) (lf 122606218076303)) (node (lf 7084401006900703232156) (lf 13153894451) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 9003074085041039229092) (lf 8781641078763290329156) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3326217)) (node (node (lf 125906229502117) (lf 900814493674995736) (lf 125906229502117) (lf 125906229502117)) (node (lf 12027736546106338197510) (lf 1153042462899437660) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 139104127639725) (lf 3227975))))) (node (node (node (node (node (lf 90119) (lf 3244363) (lf 90119) (lf 90119)) (node (lf 8412490009117514285188) (lf 9297933715856727310360) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1035937878814244998) (lf 87970057289736) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 1135037413930598572)) (node (node (lf 11342651529) (lf 878294296514854936) (lf 11342651529) (lf 11342651529)) (node (lf 131403384938639) (lf 6420223629252828135454) (lf 131403384938639) (lf 131403384938639)) (node (lf 134155184283858) (lf 114360215797796) (lf 134155184283858) (lf 134155184283858)) (lf 16980549845)) (node (node (lf 2214797321) (lf 963877533915988008) (lf 2214797321) (lf 2214797321)) (node (lf 16711622837) (lf 9298023803242437673012) (lf 16711622837) (lf 16711622837)) (node (lf 14967038111) (lf 882783596853936142) (lf 14967038111) (lf 14967038111)) (lf 139104664395965)) (node (node (lf 8191210140627843104918) (lf 1135014321366990912) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 9298023808193998979228) (lf 16577511494) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1892455) (lf 8781695121958818873412) (lf 1892455) (lf 1892455)) (lf 3326223))) (node (node (node (lf 1204363) (lf 3195229) (lf 1204363) (lf 1204363)) (node (lf 15503515783) (lf 900806797361922076) (lf 15503515783) (lf 15503515783)) (node (lf 1044949476249747592) (lf 7674584199774221926408) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 7449976913)) (node (node (lf 11745353871) (lf 1116976279800709144) (lf 11745353871) (lf 11745353871)) (node (lf 532521) (lf 900815594260381736) (lf 532521) (lf 532521)) (node (lf 5839167513) (lf 17180917802) (lf 5839167513) (lf 5839167513)) (lf 113643749955258445950943288)) (node (node (lf 120409073901723) (lf 963877534184423468) (lf 120409073901723) (lf 120409073901723)) (node (lf 855787295844221082) (lf 1117009269243183188) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 140752388325584) (lf 8191291202118238208026) (lf 140752388325584) (lf 140752388325584)) (lf 141304358887615)) (node (node (lf 106113677910173) (lf 1026937272601968724) (lf 106113677910173) (lf 106113677910173)) (node (lf 17114325167) (lf 15973376110) (lf 17114325167) (lf 17114325167)) (node (lf 1908841) (lf 8560289163674697580624) (lf 1908841) (lf 1908841)) (lf 3244321))) (node (node (node (lf 13221798021) (lf 3359079) (lf 13221798021) (lf 13221798021)) (node (lf 128105521160329) (lf 900814493943431196) (lf 128105521160329) (lf 128105521160329)) (node (lf 5436465167) (lf 122055320911886) (lf 5436465167) (lf 5436465167)) (lf 958563)) (node (node (lf 10403111059) (lf 954848892238331932) (lf 10403111059) (lf 10403111059)) (node (lf 1098981675520925874) (lf 9150548923247225389096) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 14967070931) (lf 130855037943876) (lf 14967070931) (lf 14967070931)) (lf 16980599003)) (node (node (lf 6241624093) (lf 837768496066019380) (lf 6241624093) (lf 6241624093)) (node (lf 35738221977645) (lf 9127223304) (lf 35738221977645) (lf 35738221977645)) (node (lf 1876069) (lf 8781587015776552484896) (lf 1876069) (lf 1876069)) (lf 8658083905)) (node (node (lf 1581217) (lf 1144039659006836836) (lf 1581217) (lf 1581217)) (node (lf 9445602264933595545760) (lf 1112503468176310308) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 136904835899561) (lf 3309873))) (node (node (node (lf 11208351879) (lf 3187075) (lf 11208351879) (lf 11208351879)) (node (lf 7315234859) (lf 9297969746852769595420) (lf 7315234859) (lf 7315234859)) (node (lf 14430134419) (lf 90170691190816) (lf 14430134419) (lf 14430134419)) (lf 1728691)) (node (node (lf 2080579607) (lf 109964250300446) (lf 2080579607) (lf 2080579607)) (node (lf 1368215) (lf 963880282963492908) (lf 1368215) (lf 1368215)) (node (lf 139103053766869) (lf 127558113624156) (lf 139103053766869) (lf 139103053766869)) (lf 114852675792889672658288700)) (node (node (lf 52228882915343) (lf 109963646165050) (lf 52228882915343) (lf 52228882915343)) (node (lf 139100906021037) (lf 12013649934) (lf 139100906021037) (lf 139100906021037)) (node (lf 134706081112293) (lf 8781695117560772362300) (lf 134706081112293) (lf 134706081112293)) (lf 3162371)) (node (node (lf 95119098552483) (lf 9297861658262689251352) (lf 95119098552483) (lf 95119098552483)) (node (lf 11953940565910645915652) (lf 1112518863486812228) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 15906726115) (lf 3440961)))) (node (node (node (node (lf 548883) (lf 3211601) (lf 548883) (lf 548883)) (node (lf 1368103) (lf 7084360455804573614104) (lf 1368103) (lf 1368103)) (node (lf 128106595147973) (lf 107761266884616) (lf 128106595147973) (lf 128106595147973)) (lf 7449927727)) (node (node (lf 7379454317793297612932) (lf 837753102903230488) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 130853629116558) (lf 900814494077648926) (lf 130853629116558) (lf 130853629116558)) (node (lf 1761367) (lf 129753378816036) (lf 1761367) (lf 1761367)) (lf 16443416757)) (node (node (lf 828750302635278472) (lf 1116999921246863400) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12416524441) (lf 1144024268998164538) (lf 12416524441) (lf 12416524441)) (node (lf 140202699612319) (lf 8707754993589701623822) (lf 140202699612319) (lf 140202699612319)) (lf 9445872513900345000124)) (node (node (lf 1318945) (lf 117661167083606) (lf 1318945) (lf 1318945)) (node (lf 4228341791) (lf 16577593424) (lf 4228341791) (lf 4228341791)) (node (lf 131407277777123) (lf 8560226107782356140102) (lf 131407277777123) (lf 131407277777123)) (lf 3277077))) (node (node (node (lf 1597587) (lf 3342685) (lf 1597587) (lf 1597587)) (node (lf 7046766631) (lf 6420223628153316507676) (lf 7046766631) (lf 7046766631)) (node (lf 647179) (lf 8560226073697495678984) (lf 647179) (lf 647179)) (lf 1056879)) (node (node (lf 14027071631) (lf 1144021517937393688) (lf 14027071631) (lf 14027071631)) (node (lf 1482931) (lf 7822284270745919422504) (lf 1482931) (lf 1482931)) (node (lf 189121772027928) (lf 120958896275516) (lf 189121772027928) (lf 189121772027928)) (lf 1153058410315284712)) (node (node (lf 8043618171440365453450) (lf 1135014320024813612) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1126004372998078618) (lf 1144031966519083094) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 140752254009504) (lf 8707863086577828479002) (lf 140752254009504) (lf 140752254009504)) (lf 140203773386943)) (node (node (lf 10805829785) (lf 1135023667417153620) (lf 10805829785) (lf 10805829785)) (node (lf 8657575997) (lf 882803942785318926) (lf 8657575997) (lf 8657575997)) (node (lf 7047274537) (lf 9445777915210640457808) (lf 7047274537) (lf 7047274537)) (lf 3195173))) (node (node (node (lf 1543577607) (lf 3457393) (lf 1543577607) (lf 1543577607)) (node (lf 8560118005452542083208) (lf 8486276978811053899804) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 7449862223) (lf 140747018862606) (lf 7449862223) (lf 7449862223)) (lf 2007267)) (node (node (lf 3556974611) (lf 1026906486276390940) (lf 3556974611) (lf 3556974611)) (node (lf 93696104730989123072213014) (lf 900815594528817196) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 16846119067) (lf 122059079008326) (lf 16846119067) (lf 16846119067)) (lf 17114816699)) (node (node (lf 121508719730843) (lf 109963243511860) (lf 121508719730843) (lf 121508719730843)) (node (lf 68723839311917) (lf 806222407751811080) (lf 68723839311917) (lf 68723839311917)) (node (lf 59930162274341) (lf 8117504231320823922724) (lf 59930162274341) (lf 59930162274341)) (lf 8658034753)) (node (node (lf 6644129827) (lf 1135043454868357240) (lf 6644129827) (lf 6644129827)) (node (lf 565315) (lf 135802839924778) (lf 565315) (lf 565315)) (lf 1117020816129425576) (lf 3473717))) (node (node (node (lf 7305658333200028598407) (lf 3416479) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7315234853) (lf 900825489059872796) (lf 7315234853) (lf 7315234853)) (node (lf 6241820755) (lf 108862389141536) (lf 6241820755) (lf 6241820755)) (lf 8121131109)) (node (node (lf 14429659287) (lf 774711497837576203) (lf 14429659287) (lf 14429659287)) (node (lf 1515577) (lf 9150548925446248644652) (lf 1515577) (lf 1515577)) (node (lf 139103053717661) (lf 127558247841886) (lf 139103053717661) (lf 139103053717661)) (lf 141304224768221)) (node (node (lf 88521357615247) (lf 1135009370007896122) (lf 88521357615247) (lf 88521357615247)) (node (lf 106115557073053) (lf 16577151002) (lf 106115557073053) (lf 106115557073053)) (node (lf 134705812644005) (lf 9445624786226239815748) (lf 134705812644005) (lf 134705812644005)) (lf 3547567)) (node (node (lf 125906229436579) (lf 900812294651707416) (lf 125906229436579) (lf 125906229436579)) (node (lf 954873085387358340) (lf 936857586157355078) (lf 954873085387358340) (lf 954873085387358340)) (lf 1126030764565946594) (lf 3195205)))) (node (node (node (node (lf 1138821) (lf 3342673) (lf 1138821) (lf 1138821)) (node (lf 11342766243) (lf 7896071238244798824472) (lf 11342766243) (lf 11342766243)) (node (lf 128106595147913) (lf 122054918258696) (lf 128106595147913) (lf 128106595147913)) (lf 140203773485231)) (node (node (lf 1171595) (lf 109961364463640) (lf 1171595) (lf 1171595)) (node (lf 4362461229) (lf 1144024267119116318) (lf 4362461229) (lf 4362461229)) (node (lf 122609976631447) (lf 13153894442) (lf 122609976631447) (lf 122609976631447)) (lf 974935)) (node (node (lf 828750302635278472) (lf 878297596391964716) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1531963) (lf 7896161332227578953792) (lf 1531963) (lf 1531963)) (node (lf 14967087265) (lf 9445795893325266255886) (lf 14967087265) (lf 14967087265)) (lf 2089087)) (node (node (lf 35736342732825) (lf 126457260105830) (lf 35736342732825) (lf 35736342732825)) (node (lf 12953575611) (lf 16577708126) (lf 12953575611) (lf 12953575611)) (node (lf 128108608413863) (lf 8707854103567829532742) (lf 128108608413863) (lf 128108608413863)) (lf 3195163))) (node (node (node (lf 73733) (lf 3318163) (lf 73733) (lf 73733)) (node (lf 7046766601) (lf 900812294920142876) (lf 7046766601) (lf 7046766601)) (node (lf 1925315) (lf 87970459942926) (lf 1925315) (lf 1925315)) (lf 8657936465)) (node (node (lf 13959807112) (lf 878296495806578716) (lf 13959807112) (lf 13959807112)) (node (lf 1482805) (lf 954873083440300072) (lf 1482805) (lf 1482805)) (node (lf 6241869907) (lf 130854501072956) (lf 6241869907) (lf 6241869907)) (lf 1153058410315186360)) (node (node (lf 33537319477275) (lf 109962840858670) (lf 33537319477275) (lf 33537319477275)) (node (lf 35738222026781) (lf 1117019164847833190) (lf 35738222026781) (lf 35738222026781)) (node (lf 106993846205060452603936802) (lf 7231970441589584003104) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (lf 9445881518900173848766)) (node (node (lf 106113677893785) (lf 1117010368419266646) (lf 106113677893785) (lf 106113677893785)) (node (lf 106115691421857) (lf 936847139119169562) (lf 106115691421857) (lf 106115691421857)) (lf 66527500738601) (lf 3457321))) (node (node (node (lf 4764852231) (lf 3539315) (lf 4764852231) (lf 4764852231)) (node (lf 90067113590792198824411146) (lf 7822203199355556839452) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 22549241934) (lf 108861986488346) (lf 22549241934) (lf 22549241934)) (lf 2023651)) (node (node (lf 5704687641) (lf 1134992877333479452) (lf 5704687641) (lf 5704687641)) (node (lf 1515671) (lf 7084387488397454164012) (lf 1515671) (lf 1515671)) (node (lf 1567320846287716436) (lf 140750776959046) (lf 1567320846287716436) (lf 1567320846287716436)) (lf 2072701)) (node (node (lf 990895282853224602) (lf 1026919680415924276) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 68723570810909) (lf 891811141637423112) (lf 68723570810909) (lf 68723570810909)) (node (lf 107598382910851810972958756) (lf 1071964470836232234) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (lf 17249067257)) (node (node (lf 1351717) (lf 5829873772398985314328) (lf 1351717) (lf 1351717)) (node (lf 1614019) (lf 1112496872717058108) (lf 1614019) (lf 1614019)) (lf 1117020815994978472) (lf 3424567))) (node (node (node (lf 1188972292462395396) (lf 3383707) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 129754989961380) (lf 9298023790048298139676) (lf 129754989961380) (lf 129754989961380)) (node (lf 761941) (lf 127554087092256) (lf 761941) (lf 761941)) (lf 8389566517)) (node (node (lf 14429708439) (lf 878297596123529256) (lf 14429708439) (lf 14429708439)) (node (lf 8120639541) (lf 900825490267832366) (lf 8120639541) (lf 8120639541)) (node (lf 12913288357382577635406) (lf 129757942218856) (lf 12913288357382577635406) (lf 12913288357382577635406)) (lf 139105067049149)) (node (node (lf 105014166282383) (lf 954870336271843392) (lf 105014166282383) (lf 105014166282383)) (node (lf 139100905971885) (lf 1466410) (lf 139100905971885) (lf 139100905971885)) (node (lf 130307497435301) (lf 8781587035567761784900) (lf 130307497435301) (lf 130307497435301)) (lf 3227913)) (node (node (lf 125906229469349) (lf 6420241640352802766872) (lf 125906229469349) (lf 125906229469349)) (node (lf 1630279) (lf 999913478498795600) (lf 1630279) (lf 1630279)) (lf 8389500973) (lf 3342661)))) (node (node (node (node (lf 1138823) (lf 3227993) (lf 1138823) (lf 1138823)) (node (lf 11745419427) (lf 1026930676404617240) (lf 11745419427) (lf 11745419427)) (node (lf 128107132035209) (lf 140746616209416) (lf 128107132035209) (lf 128107132035209)) (lf 139654017663150)) (node (node (lf 9961593105863866925062) (lf 963877532842246168) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 532527) (lf 6641602578033813061672) (lf 532527) (lf 532527)) (node (lf 1108007568553951382) (lf 14898937898) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 2023639)) (node (node (lf 85232590831888008332066826) (lf 878307491996762156) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 94905178124558541550665754) (lf 9371909865326282195008) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 17248788689) (lf 7231970438291049119770) (lf 17248788689) (lf 17248788689)) (lf 115457138711704186634616894)) (node (node (lf 1297071879269629980) (lf 138551888011388) (lf 1297071879269629980) (lf 1297071879269629980)) (node (lf 12819325103) (lf 16577790056) (lf 12819325103) (lf 12819325103)) (node (lf 9076870068535266394310) (lf 8781695123058330501190) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3490077))) (node (node (node (lf 565253) (lf 3375461) (lf 565253) (lf 565253)) (node (lf 128104447402121) (lf 6420241642551826022428) (lf 128104447402121) (lf 128104447402121)) (node (lf 128657491771530) (lf 107761669537806) (lf 128657491771530) (lf 128657491771530)) (lf 860241)) (node (node (lf 1204243) (lf 864776899690758172) (lf 1204243) (lf 1204243)) (node (lf 134702591025317) (lf 1117002670025932840) (lf 134702591025317) (lf 134702591025317)) (node (lf 14967087323) (lf 120959433146436) (lf 14967087323) (lf 14967087323)) (lf 8389615675)) (node (node (lf 51131384569883) (lf 1035935128356700206) (lf 51131384569883) (lf 51131384569883)) (node (lf 68723570860085) (lf 1144052857240010876) (lf 68723570860085) (lf 68723570860085)) (node (lf 15772475619) (lf 7674737335355692335136) (lf 15772475619) (lf 15772475619)) (lf 8658083965)) (node (node (lf 12953329821) (lf 1117018061242564708) (lf 12953329821) (lf 12953329821)) (node (lf 141300197728417) (lf 1153019921635999776) (lf 141300197728417) (lf 141300197728417)) (lf 128108608659625) (lf 3260715))) (node (node (node (lf 10134560903) (lf 3424633) (lf 10134560903) (lf 10134560903)) (node (lf 90068884532267569981440010) (lf 7084360458003596869660) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14430150867) (lf 127553684439066) (lf 14430150867) (lf 14430150867)) (lf 2056403)) (node (node (lf 10182981059645553180690) (lf 878300893987373086) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 1466519) (lf 7822284272944942678060) (lf 1466519) (lf 1466519)) (node (lf 1567320846287667228) (lf 129756331606096) (lf 1567320846287667228) (lf 1567320846287667228)) (lf 68727329235005)) (node (node (lf 18144022454287) (lf 1135014320561684532) (lf 18144022454287) (lf 18144022454287)) (node (lf 103916399665325) (lf 1112516660436992008) (lf 103916399665325) (lf 103916399665325)) (node (lf 128108474425509) (lf 8117450201319434911804) (lf 128108474425509) (lf 128108474425509)) (lf 141304224751809)) (node (node (lf 55528894341157) (lf 900805697581842456) (lf 55528894341157) (lf 55528894341157)) (node (lf 1613893) (lf 990899682174271556) (lf 1613893) (lf 1613893)) (lf 7449960491) (lf 3506491))) (node (node (node (lf 11342520455) (lf 3539327) (lf 11342520455) (lf 11342520455)) (node (lf 3154468879) (lf 1035937875927810076) (lf 3154468879) (lf 3154468879)) (node (lf 121510330785989) (lf 11006197796) (lf 121510330785989) (lf 121510330785989)) (lf 16712114405)) (node (node (lf 2214797335) (lf 878307491728326696) (lf 2214797335) (lf 2214797335)) (node (lf 8120639513) (lf 7084387492795500675124) (lf 8120639513) (lf 8120639513)) (node (lf 14967070935) (lf 140753327095916) (lf 14967070935) (lf 14967070935)) (lf 141304224653501)) (node (node (lf 122606218043535) (lf 1035935129564659776) (lf 122606218043535) (lf 122606218043535)) (node (lf 9298023808194401697964) (lf 13154803780) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 8707908163813707907236) (lf 8707863109667572662340) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3162383)) (node (node (lf 125905692565637) (lf 7822194189957278826520) (lf 125905692565637) (lf 125905692565637)) (node (lf 127008023060679) (lf 1153049059969204328) (lf 127008023060679) (lf 127008023060679)) (lf 139104127590573) (lf 3260743))))))
set_option maxRecDepth 524288 in
private def p29429 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x375601b8dd48efb1f8c3be4dd5820a01d23eac0531dc5083616786491baa1f52102c24305d9006e106801b040928fe522829f147d3bf634287129da711842684e35898219a23f5c24705d91e6e3b6879a8fb30b3c3f587d88f2f21a43cb47a99da61ea2413ce35104d3bee2eb85d50a72169277cc043048a08321f7c3d707dd3bde6358c53027232ba77ac23700f53bce0fa824c9de30f6c21f4eef87ae011c1f84d659abe1b646b24eed84ce32526e1c2b11b8520ae415884d0fe53bae36687349dd30b4c1464ee78e4e0a2430f4ee58d4a33ba771c10700e93b867708137028a316a770cc73027e314276fc8f3123e0a6c48b432b85620caa425c86110953b760a38cd89db7117c3344ed9846e377a429c8530c9134ae69583191ab53b5e011820694e712a45394ed58632326a769c84d0ef13b4623b84d89d9f041c03d4ecd81ba3b2e3ba878b90d21e2a764c2e307853b1e240847f1d6d3b1675281a29d87040c06e478d90b21e323cac79510ce1fb2760c21905193afe082807b806e01ea194c2b106513af60cc8ebb8f2a219c3d147ab8fc61eaa75cceb7087d39ae34f8e6a9d6f17b42f586689d3f025c74f4eb5875a067a759c02f087d3ac6392861e9d5f1a1c3344ead8d920ca2755c3dd0cd13aa608381a29d0b0c641ac47e190d21f823dcce850f713a9e18583c29ce30c241e2442f885e10ac7384ea5909a1ea2751c869104d3a8622a80bc89431a7c2504e9f8152017405e4e9d8d3e1a6c2884e9b85ba19942d04799909a1e6237dc045011d1bc637886fb0cd13a66145862287830eec1e082ec9d2f0ad415980329d2b164c20784068f8f20dc3e34e93902e20bc22b842b09b105de0ba817705d93a46109858c9d1f011c1f94e8d861e045a745c0f3093d1f4e34d83a30fa51cd634d87349d130c4412849cf8d761a4c39f86110e3926161578305058d0c9e1588326930326144c0874d139d3a1e03a877f8efe3a1643387729017202c2194e838fde203a193c3a1064d1ace34c86b29c8b025c72d448d8d3212323bbc8590eed1ade34c86b690eb391443a4ddb8d32376a734c099012e39a2740c3131bb503ae07581129c87025c1cc8e42863f0ab408e831e9cff0ab418f4e6d8132025c736418381d6060c73ec2d3022539ee43b88749cf3025c05c4e77897a059c08f4e7585c60f2a739c1bb079139c6061811e9cdf1e043f7c8690fdd39b61cd83cb05ae060a246c5cb091939ae22f84a09cd30e9414582e70305399e3fe88590f053476418886710193416682827f1a391fa63f487eb10e5399604580b68f9b21843e647db90ee1f6a731c21905160b4c1254e61874a0a2a72fc099012e31d46288167186d397610e85a29cb70e647284e598ab619a2711c6990622388a72bc6990b8e1ac272ac6991c45394e1cd83ca9ca308641454e4f8cbe1c3a726c3a70c39392e34482c89c83051c62d47d1874639023b7c76f0fa139263a788be9c73026471c8099026a050c62d4e47855e0db41808689058d391643b885a930b1d243a789848f6f21443db4e4387960b541454e4181320ac4367832e90bf218442f4e3f8d0a1c3a165c2af059538f613a85ff041138ee1578301058d06263e5885c830b061417181889c7331cc71bc13d18a138d643487a49c6719743854e318d121c3a717c6890d861c3a716c76f0fd138ae1ce83ca9c531a6433f8e2505aa1ac2713c6990d060c1c3584e258a72168a3e5c86f0f951f4e36787348ee31dc43e982ce908f21dc4234e238cfa1ac2427c851109d388633082ec9c3f1a341644e1d81f60bb270dc2b10d361b3c33442c5855e0b12164c2af05910c76156831c85231b0c399428f851e0b841484115861e03bc08a422983a208a270cc7f30f1f21343c74e1788be122238ac4c502550b0e15782c28e231c5432687109c2b0ac4364832c9c271a7c077845f093d380634c867f1c01384615883269bff1a647084ab58d3237fa2c2c69d044215042d0457f956a2ac42528aae879b193432f8486823315fc32785848223046416b811087930f3416983c89c230c4434086b49c1f1a2c2bd4e0d8eb60e7439a4e0b861e09423f8c8590fe1382618482511c0f0b841e2481d8fde21a440e440787b2101a702c699091b0c4435b425384a60b8c39b4485890a19442464e03856a03c46e242538d36127c32f8730849b093416a82529c030c4435a4dff86261ad26fec2250a7216824cbc67f0d5d240648085b1132d096604a82589bf70c041e34df9909a20aa6fbc3cf0a9e01041f24df588c219a23e0c039046a01da3b6c76d0f8137ce2f2843e9be301041e783e503ca37be3fa87b5906e1ed26f6c4c70cd137ae2f286028f7721a43dd4de98506027a6f3c09f1b9337243dd4de5899610fa6f1c0411bc308c46efc05300ed37762ef828104b1376e33e86b2813f024404f4dd9808208cc2a681e29baf0c2c1e54dd590de214a3fcc8670ff1374e02b809e9b8f0ea43618dc69ba3025404f842d04b1373e433877e8217042c1764dcd90ce1e526e5c7971b9321a43c047b190b21ec26e3c69b0a121d4c39a4dc58d3a08741764dc387461b3c1954dc183d207e401941b7861606dc0894dbf8d3618646dec2250b492b362d485b5159936ee10e85a08aab16a429885549b7306d40ad4db781de127a2c6c5310b1907ce0f381f30065) (q (ReplayFast.packedGroup 6 0x1df47fccff901b93fce01f80531fe53fe600480749c3300fc70c4ff781863f327fac6cf07461cca7f9cee31e0e3c627f8c4c503160e840974fef90421b920cec15d075606727f6c8190ffd3fae02b886f10021e1c4294fe988be121a3d4c7a903353f9e1e685ee9fcb133c2668fe38ac215cc33444339bf210ca797c09307a2015c0af80131e5d3f8623984d89fbf08842a081d4903b03dc25147eb87c62074257423f847e1faa7eec4bb1f9a373478b4fdb889e1da27eccdf909b1386623d8fb91c320f8a417c793105d3f5e143828905d905fe0bf818105d93f5623384a09fa71f540298f1d8892124478e4fd1892e11aa0f7c1ef00653f3e16981869f9b058425e811e9f97019403382ec90df112c4374ebb8976057c08f8ebb03353f2601182089f8f3adc6f24fc58a223f0e392852e9d8711dc7614fc187b237ca7dfc1651f663ef60cd8fbb9d4a1e127dcc47b1d853ede03682ec9f6711447d94fb5818603727d9c16501393ec61d083289f5f02642f28de51f5b0f747b74fab813602e27d4c28501413e9e2f28de5813237927d2c3a11009374611a8dde8ed709fc0e58dd0819f072c13181e1019e1daa6eccdd90f6a1fd47a14fa38d063dfa7d0c5691e093e7e228816701413e762f48f9b8bce19a27ccc68d05953e5e01680bf04060adc0704f95857609f42c3861c9f271ff44144f9189220fea788c5df03963c427c7c6890c0d3e3671a86690bd210fa7c5c0971eef17942b58f769f130f5c21f4f87845601da7c2c4731e993e0e2f288669ed711447b54f8183a616442a24f7f860e1aca7bec02d040d3dee2bb8eee9ef30c1c1634e678576399c6e94f7790c23dba7bac7810fde21b27b9c16f01513dc626686689edf1804778c7030de638d477886689edb0e7c4024eaf88c23aba7b5c16701393da637c86689ecf1bf43004f658016027a7b1c4110aee3c1203cc231020a01e2757c6c71d5d3d86023857707e93d7e6e78f549ebb06940544f5b87461b3c39c4e598ace39627acc5390b413d5e04d80b69eab09fc6e94f538ea21c3a7a8c6d709b93d3e22f849e9e27114c7894f4d846e01dc78383e2821b1a3c4c2410b821a042a7a5c49b01f53d2625a84d89e8f0f8c7a2c7f90fd93d0e2a683e49e830e7c1954f3f89f23cf641a87fe9e7715cc303868707e93ce6343870e9e6f1fe43b94f358fe23c62795cf2b1e613cce3b682589e63030c09e811e81eb03c407a80329e5f1e0404e4f2d891213c2795c7951dd93ca60e582589e4f164c2014f2587de3c8e345857c9e43018c019401184fe00443c0809e80231eec04885dd04fe1f5c00882589e3f3c1c1f24f1d8ee61fe41fd485784fe379c42b4f1b901220a278cc03f1e1d3c5678a82589e2f209426c4f158f86202a789c04d1bd121860e988609e230a1412c4f0f88e60f8a786c1d1006515e62b285790cd13bb623e83e69d5b14e42be4e91801a078a73bc46d09b1377625d887781860482437c589057521b623d83e290d3124441e48678b261872430c55f0b1e151242cc0690151215e2ee827f04b5215636783a30651214e1418dd290a3059c41d884d80120272421c593080d21060348e94907b015c1fd427184e23bb241dc0931ced1c7e34a8e908d4f1a3c24442538d36094a12bc09504ad097604a825c8b1b1a542c643e3879e0f8a12fc09504bd096e04a825a8d2f02546ee43e7879e0f9a1f0c3cf07c10f961e783e489271a5c24946918d221a9a38ec6930e3d1c6e349871a87fb1a4c38e41238126048a090c09302410fe61e883f885770f441fe411f8126047a050c09101410aae15582ba813b024404e43fb87a20fea402c2b11d591f8e4308804859f218416747c38fc61f0a3cec7e30f391e4e3f187928f0f1f8c3c347d790d21f5a009c86900251ebe43487ae8f3f20ec3cf483790a2210a418c86f10a52086437886c903f21bc42047dd90de1f723d0c8770f4114de41b853690332134410476b90b21daa404c859103d1ff642c87fc88bb219c22e476990ce1da23b3c8670ecd201e43388308c93215c324480590aa192229bc83d0a6d117640c845c886720242194803900e10ca3ebc80508651da64018432859f1f5c16740138ed2004a3b5c76b00251d9e3b380129e17026404b81849ba711340488dd29e0b01141f84e818d323a024e7c393139d397634e8e5c9d17119c74542918d360a4272bc3111cad3a3e1eb8e8e9c5316ec7144e258d3a3892706c69b1c191c5604c8714932f1a644cb4dfd8d3a37f2096c099025904a604c8128825f02640974131813204c2205c3d90815100e1ec84028153025c05447318d361cc2197c2b1065d0cb6158832c8e731a6c39c47338d361cca095c099025511ae1ed846a8d6b1a6435a46b18d321ac2357c6990d5d1cde34d8736819b0ad406642c7855e0b1a2d1c69d0b4536f634e8dbc8b4b1a742d2459f8d3a167a6ddc69d1b75168634e85a088130f64204440587b210122a2c3dd0a890fb61eb83ec87eb0f5c1fa43f387ae0fca1f8c3d707e1075615981d49b6f1a7c6db449d8d3e127224fc69f093d128e34f84a29d370f5c782465b8cb63a6a700c5c71c0120d642688349e130f3c082847b00ea0f8c783c7ef0ee93c1602384810af20fd271ac4c31c693c0e248843307f6201443487fa9dff017c77f4f018b0e174277fc06105d9) (ReplayFast.packedGroup 6 0x45641fe893d0c160a3a8b3c099087a180437f8e1512da1bf48b3897b22d245ac8b6c1bd119d45ae8b48099066e314c08e81b311d545a604c8157119e0cdc77b5167887a1d8430047e985f619b419c86bf076a1fa437251658ce60aaa8b1c689058945863af830d1bb5457e276852ea2bb0d2c4b69149138545064b6833112ae02644e183810cee1afc8a0515b8cfa1aba8acc6110e8e1b041c951578d7e39fa8aac7410e3b1aec38e5153873e0cba8a8c39f0c3d453e0148017229b3e8c7028208a29700a400b827b0415452604c83671c29251e4a3896292df059c46e4947928e0d2c4b7514790422172458c8b10b72234a8a2c6c10e39450e2098842a283055426986e6a27f0c1c34182c49f2b11347ca4e499c92234a89ec1f104e944ee3848604a1c70f641ed90e2a2731d446ed51378d022ad289ac787107144ce10e824aa2630dbc1e4502b896a40aa34bc1cb0d2d1c1e3838668823f18c46c540c5818a039c08f512f80d200ca896c2bd0486080a82bd0570f05188e21b8622a107177c841512b85ce0922067c095019d0b0e18282c29aab098c6aa51298eee3b3a893c103033544960ea8032a24710dc0194ed7802a3b5a890c0230b0a101a6e8c0391ba1447e20a911d80c6101a88dc5390b3d44660298ddf1e6e21ba090c319027e048288bc0c702da04aa88ac0691085444e11d81d10405444613f809ea21f15d42b18668a21b06cc054510b808a0fca156c2ad071e1f62870c099099e0c8c8704f9580ae373c3fc8f95013d4426103801b03a60b043344fb390d2015c7d98800a20f12ec09c811ea20b00ec1f15103883a3c12880c40d07d941a6834858ca1ff014c15d50fd8766068a87dc3e321f320ac26b50f788be43d607b849ea1e715ac30450f1881a0fba877c0cb08d543b63438486a1d720a43f883e0a1d31bfc30450d3881e3bba38dc6bb0e353ede0358fb69d1b021c7464b2782fa04c2581c6a5164d204e4098456941f434c50780d501a62c0a507ca0f13b9439e1ec843e941f283c06c8a14a1cb01a420250e381de1282870ceb3025d437e026844700eb416c03a50dd802a3f2286dc12f1f6204aa86cc44108ad435e0168208a1ab01141fa483d889a20f2869c9dd14be035c53850d1888e115a867c22b00f5432638487070af51cde27486870e150d4e28483a90e6d0d360e884350876010c030803286830d341a9834115fd2b4656890b314820ccc52250b395a20cdc19e8ad2957b42cc55f85ad15792b6e221845695af164c30e828b00d2127c2054ad194862b441a48ad695ab0ac415790c881db03b45718ad506662b6a076c0ed15ae0cfc56940ed86720d2c56840e981da03a401950cd807601d2865c447013d3a1e223804d1d0e027a864c151077e1c041c048519b9a373c2288850a18f1e6440950c58ab638d2861c04d00ae3042860c0f3006542fe34e869b0c4542f634782c8a1770b4435a50b9807e0f8a526ca4d0be6294a85bca070be6280a801c673200542d63b7887290d71f6c43550b38b7216bc59b50b1887242be34e869b0c3542b60268076a15701ac2034f4d80763d32037c43508760b7c0378e969cdf39bc6e94dcb9b9e374a41dcdcb10753bfe77f808e95772aec2da85b916652aee55f85b315753cd626c8f35105142a60318404a02f025480b50a788ae203c852c7ef1e31428e02b82baa14337e426f509f892212ba84ec14d0e2913766ee80e3067e1372798c4bb1e61426e23b8f48a13320ac26e509788a213e284ac5dd04b9424e02983faa12311cc22b8e8307c5423e10985ab0471423611285a0a117171c1255089899604b2843c0331d2e087c17646c58d8a1b1c21f439387260ff2842c0150046082a841c28104b5420620b8063108537fe7008dff07e541fe3608e7ea0fb1aec1fe507b871a0ed283cc64d0ca2141424f82e30e6941de1c583b4a0eb192c32c8488a0e70de44c24d1d9a3a13da838c5e50c0941be3618734a0db12d426d506b897e10fa39cc3a90e7141a60e6821504b1419e2f286009f5b17947d6843ea0cb1edc3e750638872180a830c03720b63b8a82fc03720bb11043ea905ba086115a82cc4c5025d415e3bb8dd4a0ab014c6ea50539bf2135a828c6990b9d3e6e30486030d8a3e6a827c2d3100941362b48dea88673d2425a8432a09710e430050498cc617ba823c5e90bce120423f86688027072c00950458f0e205a797c0c31e5d410e3be8816a0831dd43b987af0ff2078c2d482baa07f072c0f1503d8ffa204281dc4bb0fad1f166e787c4a07314e4203503787b23ae281ac03b1e1d215e133844d10ad40ce2f2861e8f731ee403d4f0980763c22818c03b10d940663469018a05f0f943fa87f70f6a1df40f1800b00ed40b601c8fd2a057124427c4dd9808237626f7cdef03c540a623990279fc220ac1f150258efa01da811c4c9098e3f8a810c4bb1fc1407e02b844d0139200e3fe8802a03b10c47f0501b9fc220944148dcd0fe2047c00183e29f671e1c7d9501983fa0b1280bc5dd0fad3e8620e8fa0a02b1c9430d501385060282808c5dd04ce0962807c5dd04b13e960978fa5025540361228208a00f401c1f14f75807e3dd2805c00d04b137a62298de8a01311f478c900790563d22802c6d909bd400e17b8690a0030b9c1464fff818638627fec03f1e323fee3f987f70f1e))) (q (q (ReplayFast.packedGroup 6 0x6228f2c0c70065478e15782b30411478601f847b0fd5477e0209090a3bb0b9c16a8112a3b70b840c351cf8c76473c66991d78882475a8ecc24104760bb28ebd1bf08ad475624891aaa3a717741358f28a03711cc25d813920354746318863f1b65473e31d91c9a39247363188cfca3970e7c14651c98c76471e84091c58c7e33da8e1c02d040547061448858a37f203c8dec7ef216546ee13785dd236d46e67458032a36f1db43da903f053a3ca28dacfb9026642228d9c4bb2365209e0d1882709bd46ce09c84d8a3630a240c080a8833f0ecc0cf4f17896a050c23e8f16840b08f410251af818e04c28d6c141034508a62ca8228a357058425e84f8a353050c7af51a7898a04b28c6c093231946960a7812ca347025c02e80431d2d07be10081ee9efb00647be51a1a31604bc0658f9ca33f05f48cec0a9004204c28cdc4390c09466634e869f00d2102a8cbc16f02593cd623e8f34a32b3c643ca8f30a327072c4e151918d3a102a8c7c44b21253a0e7418adaa31b12f43b44fdb896a177c7ed486f80a621ba8c5c2b5056204ba7b8c4cf1ee146262219090a30f1a9425851858d120b1a8c1c01d0062080a8c0c2bd00350b1634682c4a2ff193432e8580a2fb05541be51658d3e03dc176514f86fe04941c351418dfe41ba828c69d20a13e167c281e0a1731a142c050b388f642e24e1c04113853cbe2268f2e9e5700fc7954ebb82723aea3f4c74b0fd13ece2268fb286830d04859485780ae215a7dcc03f1f713f7609c8fdc9dc700ec771418985ee0622090c4bb02413d2e4cb914e9e871d248a04869889a21a2037c2dd00dd14de0208f4288bb01ac7a543d587aa14da1e9c3d308b93bb601f8eec8fcb16a43f2515585ee4592889c043222545161c69154a14711348514ddd8722451238fc13d1bb916ae2d5871ea2f706041d380a8a2f31d7474050bd860a42f2839c68920e545de0778e6a90c317ac4304e8b8d3e3a2a72bc67f1cad45d6163801a9d073a0c1f251738e1245628b8c4b509f145be0ae8130a2db1a342bd4e4d9c9a186a8b5c5390b7e36ea8b4c44721213a3e2b88e8ea2cf1044782515d88363c12866c053219943fe22090fea2b313140a784f0a013050c804514b82e6132c0a5812aa29300243d2878b01b9431e248844909f141fe2b58206a0af193c33f90258b4a17427ffc3130d653fde13a8dea9f232b6c8638eb89f0b1ec43de4f5f88e63d22786c03b1f093bde271843e9d570f6c7554ee1826a3ffa4e3c457138e203a75cc1351fed39b609a8fb49cd31a043574e6587ae11fc2708eb89cb71064728c5711ddd39161e884b508921da2721c05311d537be20c856907e1204e26c84431bf2204a690c04508220fba684c7ed0fee373c3be809f1a0b0a7403b49c78fde40c24e1cdef07c91dae1188263009a00e403b87731b9e1dd43dd876a937f3d7c3b949a7a04a1fda4c9c04d1e1125ee02690571bd125b622f849c92af12d47ed493d837a056a494c3671ed906268b28189200524261ec806d1e1923ae2248f90919f03bc08948a18c2e10fa43fc6bf0dcd21ee7708ef68fcb0854307858c8fbb19bc2db87d185fa1a42150c8a1012e269c4bd87dd137e0a844e1874b0fca1f444b68389053e24f4147860b10fe21ec83e89c7074e0a2c1538219121121fe49489a712f61f744df82a113861d2c3f2827b04f21f443e6907e8fcb0a8421e86008543269c4bd87dd137e0bec04b914912da264c150827506ee255c3a78673053e24f410c8e630516169c1d38691138e216c73d915885430a844d3897b0fba26fc4c9914912da0e2417d89290132025c0eb81f112ae45943e587e5119e09cc3a78d091a420ed414f818f02be21fa467c9290fba26fc4d3897b05f6075c4c981f112ae45943e587e5229225b41c4914b06f6233c3a783b5053e063c0c9887f927a39a447547dd85423e8c4ab8d0510fe3a041bd87dc90ff270c1508d051f46269c4bd843d0052005c04b86010e9a09e43e88209229e21fc12281bd016534167d1843d0052005c13d827504120c446ed8600934f0a8421e8e451a0a26fc8b0830d0d661a044d3860104f5269e4d3895706de03644674d058542026404b8e5106e20d6c1b789c312da233c0e38e6d1c8623ac49e811d0e923412728c2a11c713916150836b1c7124a61508331125225ec71cc1c7079124a6198892912ae44f44c9c2a7121124a6199915c85431cec8b382a112da22843e8c7d1138e45244e186bb04f609e4198835b06be075c4bd8957071a0bc433b82ab0f921dbc73d887320fa18a437248a1925222844948097054a25ec72d8e44877f0e7c14542a1854225ec8b38097132609ec1df836f0172233c28f8e3893270a844bd89291326391614c893c93273914450c2a312111f7645080d3119d0a863ee892913260a844844993812e264c22c8e648fbb459c72887dca28319b42dc86909ca30c5c0148017012e09ec13c875310fe0dd4104829f127a0e9c728507f83ae270c43f837512ae0bc433b82aa90ff0eac1c082a703e224223eec3890e76025c4e3915910f21f74410887f2282233c19b907f023a02e447585191e1545061d5831722ce1cec8b4827b06ea45028b4c37b09da45a243fc73b138e456443f8e2d10f21f748b6818f07120cdc83f83b5023a0be447581ab114145663608389012e) (ReplayFast.packedGroup 6 0x22c4ba408181022dea1c2c593202a2b5a040c45516e20e1416d82d107860eb473c891f017a020456e4385870a2dbe16e82db05a20b7c5bc826516f50e1613082dd05b60b4416f8b7904c62dd494a8b7f05b60b4416f82dd070a2dc49518b91029e2dba951d29516fe0e1409992a1807e4a7e853847d0856409a94ac04704e64a5277cc2730ad63be294ec441214d4a6e0408acea3a70eb448f438585b60b4415882af06fa0e1437f83ca9b9337248e94bb38c7e2eca94cc0710169079601e81e4909b213494bc80d21a121366e78dcd109947c67ca91f0a52b0acc157857704154a4e207927a96df3b845b74f2185660ad41ec8f20a317017441c4a7794ee0cfc534408589d6462a040c081010a3a5a948c11b02a9462e262918a96c318c45b041219b9a04827cdcf9b0e061822892c06907b2025c87284071d16165c892528f8ace3e328dcc06907b2025c8dc528d846a01ea8dcd0e5224246e2937d26f19151ea63d4807aa5171e8c0cd50498cbe412229fc53f0b414a263468668a50f066c8b888070f454a160a18cbea18b159c862528384d23ca2940d22907c549fe0be80a8a4fb145424244fb82c23ae425e84faa4f715a41f650958396474c84a827d062e467293cc7ff106a13da93bc4cb02fa04aa401c3d1096a200c72152758d120b2a8d5cf9d24911e763ce8eb890730f5c0228e9689fb112c38c849109f91e768d5879d107149ce48c81dd1255036e01e81410572036a938c35b025d079615c81e4a40f105c90390e496df2dbc5b682ec96f32de45bb82ec96832b142dc8b40a1730f7421b86052172180a27dc797106613ea84fccf3213e3352937c719192549b63168cfa888b11142218cf2a4d73b8463b526985920df2727c6511c9d499e098812b02960ca2383c507093d1bde37b87069c43195471052658c9e17ba931c34b14a549861858112a4bf16a4851521f8b6a28da883c01b1efa487a426c15f109a441a92ec35d0261496e03184150809421e065812e8447421c11182ec9e8b3d148595259820a11ec50e5257a1ce109292ac6dd20d9494e21c84f09e03151c7805251895629427a2cf4510d1493e36e84dea49b3c1c81a524b8dda19a2924c7090c0d491e6e7880d08ad0c4e1898112a48b0e7430f52438d3a1a642ea5241855e0acc101523f88a6028291ec51f0d66175a91dc12f2473032c3345237846a40fa91ac3dd0a7e10fa919cddb0d661a042785231829e1c52114c067045148be3ae8fa28e27192c32a869b0e2548b6268843e82f33f6c0bc522b8b263c9c855861b1c9a127c32f87349c970e0c725837c8ed311443b452298fe61e3c07252278d1a26125afcb5f16ba0bb27dbcfb70936102a912c69b0c41487e1b1812ea4170abc158837ca4073dc409843d58f061ff443441cf839e0f527cbc0191f2d467e265919ea34f05348d351e1846e44628dac3dd03a600ca11fcbc5178e08fa8c6c2bd06293cae06a807a938f12ec79540e181c2271c8da8cdf18b205bc0558c1323c2336481a87ed0ff218e4671851d19b6390c6658069231947860b780ab18264274010918c836311cc84c903482f31fb481a40e1938e46d466f80e1006a06c4643804302f2304c81887f50eda3c2400580531996482c42c518da0621fd43b680a904fa487c64d41b1836237da0bcc17919b600541ef83cf0086304c81887ed0ff2390c66591e1240633842ed844f2319478624791e0a3e31fb48594d05820a04f406e40e1938e337c07091f88363153c8f887f481c3271c8da80e10156304c01d8cdf0362336481a87f70efa489413e80a900963412912ccd9206a337c64d87f50eda487e133900f00163c220d8c0ab1826487c0558c1319360f7c04b80a904fa48941ec92030a2e06c2912c0ab1826482466541b19d1600cc0e490110f7a1fc481840e1938e46d405580a3035606c40d2817902ea337c64d8267182600ec1ef847b020a40c40618f090fea1fcc3fb800b00a61db43c7877d1996403c070807b24060adc14d849f08be283a911c1790151488630c85cea3c304148f0521f80963c2290ecf191056485e25d847d027a136278ac2810bbe072c78a51938a9a098c8c949c7a36a271c221863b19e2190428e8cfe938f271c90b863b183542760b7909ca4370864125521987320f1290bc0ab236946fe8df8adaa42b1fe472149578bb6255a909c6e1104d3f363cb8fcc9d7b058475e8eb8a42311ec7364ffb8076040478c847d02863fea907c491132148361d691ad820646b2905c27d2022326a904c0531e11481e24791f4a1433c6423e814321421fca902c6d10659480e202840b0b2610a2882c03b20b9424e40787ef220a20443bb880d0ff2110484984a7219948063f79034a3ff11048484fdb812a3f6a8fec319026e29a28fdcf09001238628f7c7f50eda3ca28dad1b5017920c641888490b55473e2aa858d108e20fa389c7130ec946d68e791ef236a47e63148ce0a36b473c8f791b5210247ca8dad1cf18e2332c8da8cdb23ef12448fac10323c146d68f791cf1936099c63891f704fa47d40be85dd007e11ec1f187f50fe61db43c7825904b6003418b91b4a3eb473c8fa8c70a3ef473c638805d015205f48facee118b147ce31a8cdca3e346ec64d51efa39e337a8f6c31912c940061719000a3d70e6c1b783c2a3d30b5477451e78696)) (q (ReplayFast.packedGroup 6 0x263e0598521016d24564cd84a9131d23d648a82a3053223d248ac8f1053a2452580c335069e0d1c58052c187ae15847c6522380d2488c05e4de18072378295fc0450822018c04752bd846247ae11b8c8c96f7011c5bd4b5f85f22d7a85cc3d7217108a611e8228a3a318ec8e841a7834e47aa3f4c3890fd11a5e131869696b3158c5ac41cf8bc2073a7a1c2fd1e85479e07b91e69fab03cc7ea4bf980162fe27fcc0371ff144268f191088023099c00852bb8d9610fa95cc10309614ade23b8ed1105e341295ac0450ae209141f9801b021a1bea959c7210c354ac63458486a1bf00dc08290dea55f059c25e8ba0a36f098c8db52ad80ae1c94733c61f0c3609f42c38e669f93111c7e44079807201e2947c55b251d20ae1f2882b09b52d660e9859916b14aae74a8015254d01d62208074a54b393414552a38c363934775524da49a378a900cf1324021e024d3c9a720694a6e1d98cb890df198c32784868c2b1854437501388a6404a4dfc9bf1ba901ae03580c7080a03dc38a5295880648568558f4ea3cf141c7a7519385a60a2a897c2e30515363667f86291a0136266c48d850c7a36326c4c6390c6a3622866c71709ed38ce3428e330b05429623d8477197d2d163a78b4496431d0c3a3873f16412d163a68b449c970b7c333849e876f0b4c1db839f1c951f1613f87c52221424e0a18fbea0cb014c721861590021df46ea453f8c2a089429f500da2ce1044031903917b13cf64758f3d218d3f2622b903d10d1048609088248afb011478283ef0d1614ec2be4f3f81c202da5a8c5e900c634845a8845f08093c8e265809921cd3c5616a853e9d8f0cfc0c44c53802a01b47ac83f097f73b1c5a74bf18dfe41c25ecd1671e4634825e9cea51d51150602e80a8844308842a085a29797057c80f4bc984c63c525d0c45109223cfc41e4b798d023fa25b1c30d0cfe1d8c3594b618e96479a5afc19520ed233e0e2830b119d20c6155906504711a5634a853110612b463338653090529a62bb915c86832b441a08a6914ba0cd452f4a69868e0cec5344b5b995e04f46294b598bce15125abcf070a6d2d467f19166969f0f5c8354ad598ee050c6734ac180863f2404745018a0210fa554c4851491262e37e9070926f119c07980cc90871a04359475f873a0e5c36a438580d2101a005c00b169e2dfa005cba1169e24dc00586410c6218fc5a48b9b0ad600ec5d38bab0bca3d9c5c8909108824a52005c98b16a20b4416e824908aa1904318800b08522e9c1c28baa801718fc31886410cce0b7c5cd800b17962f242f28f270b26405424f400b8c6200ec118875f0a8e0f943fb877d00ee002c02589c31086098c5e9475f85622aac1578aa90102194c16886670bae174435985930ebe2f6456a848317f611cc55b475f86660cfc556875f15812d4616882dd04921154332865308462d442c086b515762fc4220909308ad2d4616882dd04922e145a8810521992d4601d87750ee61fbc3fc83e51e0243fa4c5cb5116c2190431f804116c62d7c5ab84410bca115432986670912108c848847b237e2d644c6898b20d62d6a5afc2d105be0b6c16e8b5f070b17941c24b6d8466464a159c09705660ad41ec912e926f2e8449b8017006a00745b68b67088e42448df8b7917222e54743c5e520d52de63188ba696db02ac0404937810224dc0558b66926f026c5d082dd05b60b4416f8e8705162db45ba8b7904c6072c49b8dd9173524de13f90a5082e24dc7904b6d855e3be45b64e8797423a1c5b682b3055e15ac80650a5970a3dd46e94e8785ba026c16d828b04ea0b7416d82d105be2dbc743827f16f13a1e48b891525352f968528780969f2d3c5d04bb3806e04147434b4f969e2ecc5dac09b25492dee16e82d104a22dea5d9cfa116db18fc5cd4b4f96da2ed45f28b4f1f422eca5f2c07125492db65f28b6d1741462e8c58ad696f70acc157857704112db65b683d705660ad404b803300d2012c73c80810ca6199c5a48b8516ea3d842438dd50a2e1dcc90a8b9496db0f5c15982b5012e00cc034804b1cf2020416e82db05a20b7c5a48b8516f200e411883d1012a072c13180770eea1ebc0f082dd05b60b4416f82b916f64a8c5b68b792553030c00952a78ad2103c1f852a588aa02da5f2cbe5008a2d22951c2b1056a05bc0a58128a3171bfc13a4be59742011c5ba8be5008a0b741688631174e0924118918b16ea0abc13a8b7b05722a7a8c5c5e50c7e19045cd8bab0dfe2b5a5f2c2dd05b60b4416f826316f1020622a808117fe038431d8be5017a39e604b918a97ff115405c4bfd9f4202f2433c42b1fc102065fe80810c8218c431f8bab174e2e6c37f85e510ce2b5c5c28b7f08824a8c8538b9097fb18fc5cd808105ba0b6c14685e50c8218fc73c92a517fa1bfc56b8b7e97fb2ffc5fe8bed0e122b5a952c64117560b7416d828d1cf22e44951c0810dfe179489d860104e6151c5ba80411d0614545ca4e798c7e190416e808105b60a342f28e7908ae203c3f78bab17361bfc56b8f1916fd39e631f864105ba0b6c1468455088239e45cd82dd05b60a342f29295970a0e1616e82db0cce0b7c1c24e7997fe2fcc84080bc95af15a430047c58f8a0aa2040cb7b010209d416d82d10786115475080b916e20eb415982b1055e010c8d1894d12ca0cfc4c385ff0412) (ReplayFast.packedGroup 6 0x2c3c0878a2502d244f45614169866205a459a868d03fa0b2a0b4c3310fba216c3d0821105aa0b4c14d8afd27022a5c708838b01ce065408d816901360a2a108d37b06620e7c977410f855e26944d181b9060a0b0c80c913d03ae07ec0f58b35158603a43ee85b7021e218c03887b7211e084459c8afd073e4dba9c0c92927022cfc1a88a82965f2cbc08ac08702294e161538ac2a6fb12ac594868f09d64df29c1c3770dd14e061b28326a6ff16cc0ef8188a5230ce41c485f10fd221ac0c79290a6fb12a4243845f165d4dee14d8afca6f30c041b583c29f973f2c054537781b2035444648d1916622ec0ee88d0a6eb31b409a8c54a6e70c343594dd78382375a9b8c30106d60f129b7c69d044a0bb29b6c61b044a187a9b5c5770c05088611085a307ba00ca323c5e50c35152e6bd854b1a9115661318c968aaf155c3238558a6d3010481f4d5784fe0a0c6ab5123a246328c1318c8e95e701141f74af195e22bca9b3c5e5215e3aac71a8df2a6cb11cc87d536384e618228d5c27323554d861d1832ea073348423f848122ce018c20880450876130c9af8f21207219a296dc6a525b54d7e34f869d08054d767f18600a6b709344f752cf8c76002a57ace3508fe3adc7c4418b85ae0b4c0c543e987d2385a0d4c5f9087d049616982d7035204940c34af195e22b8c39e8ae095e31d143a08af095e72bd4572874b15e54a3e260843b251d408e81192cea6b30c041848208a5674d3c302438fa69e09cc1c7456f886e0f741ed856f0b7a4acc33453578d0e120a9aac6ed0df23aaa9a9c48d12e94d460fe8600a69f1bd43828eaaa05f00ec817534d846200e46f444dd818612ec23e8f190fda1fcc6e6878f1bf2137287ac2e105a60942415c6050c061b5c2a3882a8a1b143487a534b842a184c2c653498bca4b8a3b4c4b50ed1417601c905ca68f132c0954813896a204a9a2c063082e023a684c04d088e00ec68453438eb21cca3cac7f11022436238fc71f0f2a3bb29a0c14f20b14cfe24a840aa67b131c21f533b88ca443a99cc40d1ef54b0623f92c08b3b01b42ce8406a66f1a1c856c461090d37a602690ad0efe37a299ac59325294cce20e8e509ccb12047324bd9a2ba14e45ec5331a1e200542024179879e05e2997c41907e13ac62f285291d6214ba3b4c0910ed106b60d680eaa0ef0bec0c9c19320ed4cb6186876310854cae1ce8eeaa65319dc1a582aa9fff1a047ff4217808a085c37d532786ea24f27bcc3ab0eca2d1465c46838d063de2193c125064d43063418307059103e607c90c08f9f20dc3e7508384ca420a992c4eb09054c8e27484829d77030c75d4b2785620ad42658b26a643030c682531f8eea3752592cb21168a2c9285dc65321754c760808a12a63710341c253198116094298bc04323c52ace1d98ab2a62b011c8f153138f763ca2988c0e11cf22f72987ce4b08154c365d8827f17a1372613f8dc91ea94c2e54085b9146d4c261338c96a60f1b54755530587320f2a981c3ef0b014c061ce8734a5ff0e743ac83caa45300fc776847d24514a169428c6ca5fb38dc62d813518e54bee3668deca5f3315409e8cbe8cb3196424352f7815a038271bc1431c6d448e1379122a5eb038405c512384ce31fa21ec43d22454bce26284c101994bc662f8ce7027231da8a3c13d19d93906644826319392d6e0a18c66871f10dc303431f871e0c7a462c34510fd0e4e46188c500650bf62b585ce847318441c9421185fa084411c47d18b721f422d8c5b115012cce65a826519452b365998acc96632cc45ad4d65a28e1b8a5a1c3050382044a59bc56b0bad1b6e36d8d6519691b6e36e86db1af529fe48485a08b6328dc2d88a7e966716a42d98b369597151c2d98aca966304ec7204acd966616b45984acb921e16d44e04ac995922b345658b42a5df0b1c3268328a5db18ec3148d768437183c8e742178436085a895c30f1d1a021c8954f939ebe3e4c4754d05806e11dc6824abf8d4a2afa81ed03d1079422e188908aa517057c428928aa5d737343d191269743059425a8ba0a5d310e42888617074e146439952e78bda10fa972c04122d145260b28fbf2292449a733c057089a399a971c6af132e19f4300501382ca404a374c1f10dd1085e10b8032a5c313a4242466f8cde16cc34852df903a3a2c24e846502614b763658730a5b71244256524b879e3f6a6f9c0971be547ae1869232a3ab19cc8018fcd9fde2172697cd2f1f3a1be42b386089a5f180c30285670ab6492a614cd2f23d630a2697c233046230ca2a5c54f0a9635e2681cd2f02ca340a79ec4bd02c211248ea8f3d106600247e6453d8a7a0752283c50710394b66331865d09a148de01c9236a1d711cc87584de90071124401522d8ec614aa2a1c03103aa198c32e854324592b2e2d78aca9a5b05940af8d2c959316e42d685b315914b5e2e18e5c88033a2c019840101f2128a08bc071022d357665c8d330632357296ac1dd19194b4e17082d304912136223884ca5a3407c82290d8a59f17947c452cd8c3e186c11285a2a56f030c25d8037256d3a4674880dc80eb014c03a4f1184d63c42965c165224d4b2614480a8a58f118c230812e90d71afc372886b1cfd4b160ee8b608dd30c0c8b146458dd219143754aff8c3237f21aac2af06060bb21a1c35506862bfa961c1c70785)))) (q (q (q (ReplayFast.packedGroup 6 0x13cc1d183310aee15ac661803f079e2e745cc81d70a8e328404a872d18be030c43b8c770a2e339c23e8eed0e3e271c25d813d0fda1fcc18d8ac31b9a1e3c06e80e3018a0bd433b82ab0f921e843b8816b00aa07343b34b2f892a4ba442c48778ad615dc7708cc28e5b15ac6508b9f1736151c2bb85750ac60e8c0a8910f098e3aac661882b025e480c0a7815d02fa339c77687ed1b9e1ca626f8fa719f1137e6248285247d05461398cc3007e2e7c5cd85e90dea32840a884df19ce11f477687ed0fe6373c3c78df910ee33bc26486d50e521cb490b8c5f165231dc56a84d908562cbc90191af003200b405f80dd01c6040415b8c1923b2080a597ccf902ba05f47d48c489653052c0b9908890ef492c36ed07119f1137e2f483b184e644ea0a8ccc3062e1b4c1918c5f0e3e339c9358151165d0e8e2b58b9f0aee330c5cd85750a8e32cc1d8887719ce11f477681470fda1fcc6fc8b2918be02641d1865f0bd2133c59a88551942137c677924b19f240dc58444df8a3a137c36e8cfa966b15ac2a38577198632cc43b8ce71652317c1d184cf0bd202641d88b9f1736158c2ba8b3519de05cc7599202966b15ac65085470aee330c659887719ce2ca462f83a3099e17a477687f31bf21fb40a3924b24aa2cd467c8cfb0bfe2c5639086d4874715ac2a38577198632cc43b8ce71652317c5cf8b9b221e13342b58b9f0a8e15dc6618cb310ee339c5948c5f10563bb43fa876d0762158c2ba8b1519422e7c5cd81a524ce480c1cf83a3062e40cc8418cf896532ca438f4b35828e11f425a8ac30dae181243bc3b10ad62e7c2bb8b9b0ac615d471a8877029a2c54597c65f0de63cb258ac82b21b521de2b58cb318be2ca409d83b10aee2c543f68dcd10ee12f428b8cee96530c646504b15a166330a54bcee118bd0ec62b58cb318ee05042bb8cc30a8e2a5c1d88ce708fa3bb458787f308563f621d8ccdd198631dc659803f07ca3a0c3f98cef1d4a145467d83b123592c3e66e90a719852a5e2b58cb318ee05042bb8cc30a8e2a5c673847d1dda1fcc6fc91a9249e33bc57ec51919f52a5e2b58cb318ee15dc661803f0a8e147c67d847b07620f9c3f98ea523590276224805702ca02747dd8eb490570ad4065910e83f30b54163911282db05b48d74035806a11640fc47cd809a3d3210acb090b3d07e601a80430aee15ac214403583f22a5c57e882b003200d437f86ed0eba085429287cf221e0a6c0de930a853704cc59884cd1f4908560ad930b04030a6c0a08214806b15dc2b585ff0d0a08040fc8a97006a158c2b585f90f9a2c242cf92e315792c269b68e250c352a5e00e80170ad617e45848b9b173e2a5a584c82b0aee15ac36b854716111f3600b80150bf21f348734b0999ce330c67784b508fa43e47764afd8d3a1a6455e4ac3a1323bb2552c6ff02b52a5e21f86c51347131c88747cd8f9a1012462cd571a19212e27184ed1f4920ae00e80170bf23bda3e7c5f110e500d62bb856b0bfe1a1401a820180861f3c5a440358d861a6c100801d006a005c2b185770bf217fc342910f109610fc25984cd10564cac71a87d30e1e0df40de815490571bfc37e875502b2370c1a08ca9166220ac657487380162e2a42fc2e10b463932425c69b25f610fa3e7c07105a20b741288b9b046e1f3c5b786ff0c7a2eaa3e7cb7f0cce18ac31e8ba71756262c2458b9108fa2a923e6c69f0d8e4cea3dbd02307e11c1e04385d48cdf0a842d9899a844f018c11385a28b1b114425a801087d3103c79342cd8a62212c3f182cd0b190ed6361867d0ea21c321afc2d305aa029c0c5829309e6182c38d430583823a9a14dc215028e31ca127c26718d1086e4a1874b128108566358143195d017e04c805f23c908462de911a835f1a2c1f441978cf2085410d410f85561f3c2aa40f781ee1c1a086c10d021e2cfc08ac37b0421043e0cb8115161204340878b3d162a2d840eb81af161e0d9413a41af8e962d840eb86bf23aa17c413c4197967a0454584810d021e065c2dc8b1506f62cfc3a58365161e1afc33981af0ede21cc31a86e4835f0d94587837b167e2b0c0d78b150e9619cc17d82ab03ae4a4413c41af89d62ca406b8a25094a2cba0cbc10f162a2cf40cb8f78822b04341ba810f167a2c547bc907326fa2892086c10f167a2c5417d8a83021a2cfc336874b022a2c247bc835f161e0e240d7869110b6217443287db104238b48ab88c502720ed20d7c5a70b7216cc2d68ac3166a2ce418181f72265045659e810d167e2a0c0878b150e9619b417d81af152e41dc15387e715861f3442f82ab0cde400c0eb80d3166a169c2d68a2516720c3c08a821d0a72168c854824e835f034c51281af05350436541810f167a2c5417d874f032e1edc594810d060a2c2480180d310ca289471681af03262a5a3dbc0d916120c169c19384832f16cc0cb86851669043658a8b3d0e9e043c17d84e90d0e043458481972006034c4328a251c5a064c54b829b81d60c3c9c241978b4e16e42d985ad15862cd459c81f50bfe3ab2086cb3d134a268c9c18377021a2b0c51285b9032e34e42eb86c50b6d043e58a8b3d060a2a0c0878b3f066e2c3c4948afd06922c249c1829b158516de2ff8efc860b2cf458a8331021e2cfc108c4ed127905a6053828a821f0cc417d874b06a20d2c19c8a831612) (ReplayFast.packedGroup 6 0x168c9a78e0785aa381a77ec3dd07b225fc72e88fe9d67141424e49bd939616cc4de485f886e0f741ec885e9d5b07d41254ea78c7a01da74cc3110d613a0e34d86c31d5539d6178932897b732a41368c828b130f5c1ec8bdb0b122faa10dc21b126938be33f85809bc725043a489428d6310dc72a86b10cfe18026dac0771c6244fc5d54db1886e0f6c3018b9b0d8639623afc437086a0c343af83c69b0723643a488d497571b0c4954b9b92621d0c496492b92561d1c3a789d2925726243a18982913f06744c38749130506763a7874d13a101de1eb8cc9113e360c0ce8077086e31f45d58bad19fe180c302856b269e324c65c8ca704d224aa44fc89f183e00ec67d8d8319fe2eb45d58b9b033a10dc1ed83d923c234046f58b090c0a42e4361910e9b0718ec6718d8304ce329a6c1c19d08b2248a44fc3d9113e335a5bfc437256526de1328ca69257067403b8cb90792474a44fc9b7189e24ac1eb8cc900ee31f47d98cf50a26338c44f90b2936f0f5c66480ad23ae338a495c07719da0f5c66484730a5e0f5c664819d086e00c400e83db1b62120c34786870d16181c1058cff1926153c137892a833b2dfc0ce8ced136e11cc6c18db188b226326c1c19d0e592dfe0ce8ced136e0f6466b87a1a53a338a0cecb7f033a053c632807718fa3b844db419d833a31945bf83dd07b62eb45d586f7086a13c423683d919ae26dc03b8d830a2612743d04d8398fa338c86c880f101a1fbc6e783e3179601046278c9304e603820cecb7f07ba0f6c5d68bab0dee10d427883d919ae01dc0ce815d23ce1e842968ce31b064b4462747a187b2335c28987a119e9360e0be819d886a06726b7ce590c012e762d685af121d2dfe5bf8cb900ee0f2463e83ad08b225d25cdc3d919ad2e6610e85a497231a241044b7f80ee31f465c83c9075a25d405e8089020622525b7c56b04e92d864b288c1068a0cf4374894c967317cc4be4b358d1e0b2a597c90b0b72270253bca77123e0cec4a64a77866a0ccc48c49c79306225425489788e331a7417282e90d363a621c7c2a3123d01de38c89b714ee313c070843719c618fc67d89c70ad618045d58bad071e007401880770456082401583dd1ede38c436486c30d12081c6538cb9005e18c41538d010c3e029c144920326e247b463240778e3226dc1ec8a77189e335c67180ab183e014c01d844120b601da4e3c9b707b21c6453b8c4f0156307c01d80e119ae2eb45d584371926378c3ba87ef138e0f92594c63f0c6a36c253bca770e322c3e31f8ce294ef26dc21a802b14ee2c3c5d58bad1a02227c5948c93008218ec1f28cff0a8e3eb48b48cec96530f6466b8a771a0233ec04d8719016e2eb45d58b0f048a2ca431d8cfe965310dc018801d005601541c78f770412399c7178600961f1c646714a778e3218c46714a6d911222dc0698918938f151c3018601269e09d24dbc3d71991227e1ec879519ad21de1ec83d70841219e31f86311b691f264c890e311311c6628d87c90e32116423d898c8f930f6c1ec849d07ae35bc6c187a1892211644c84771827600fc26e472d87ae1212394c729136e129c4544729894a12ac44f471987ae14842424345918225941a289868dbb025c26492e683f707ac0fd80328c5b0b5c73a44fd9f66333227dc2851939137e7f684ae885701142638f0525620fba1fdcc59027a33621d1ca7706660d2c536431b9482498c52242f5813213147e04151897604f476840c59986151c77687f31bf2031490b8c5e818b330c5cf8b9b018a33bc265815102fa0bd418d85471dda1fd43b68055191a179467c837f8d2e328218dc4cb01324acc21f42f5813217ec21f819d805e04ac0b5c3650261054667785471dda1fb46e78c4902a217ec7918ca11eaa33420a8cc490996026402a8c8d173e2e6c2a38151269e06a20a8ceed1942072c3fa876d02a20c5c13f826304ad05462658eed0fe63a943c784d3165231dc56a81031f7248a405f82b7026206741bf40c58a8e330c02a8ca11dda1fb43f98df9235231dc23e816b0fea1ed46468041079e3f6c67c91bf19ba41c4130903f257a02c460c40558a8e15ac2bb85750ac62e6c6618b9f07460544887805519de03146738eed096a1fb43f988071bf246a463b84851ebe04cc09e8c5f10561334095846b02ba05bc2479097189105ae25a86d709ad03162b585770ac60e8c13990c90dba15dc2b5805519de031462f844f198605ac67d871909f631dc290862d19b905ae291926a818b15dc1d185630ad6432402a8cef173e2e6c2a3857502a2443c661882b029e4564650871508da117c0ae80c519f6147c8df8cdc818b330c01f83e70c5a1fb466e8dcf100e137c27e8cd108b2439202ac56b173e2e6c2a385770aea158c1d181511d56031462f809900aa339c74385130a2a33e49368cdc80ab15ac0628c5f07462e7c2a385770aea158c0a8882b229631dc5cd8eab221e01540b58ca119863bb40a187f31bf2219c6618eed0fda373c3948cc31dda1fb43fc84d30132131c0be82f482d7328404c8317098e330c0ae93470266053c6738eed0fda1fcc3fc8df91fc210ac218816b18920bd658780ad267a30645978cd100a60fec24781cd890a11aa0b5ccc31dda1fb46e787f50eda09fc7b2825e818b015418b856b0aee330c2a388770e3e31dc28b8ce680ab)) (q (ReplayFast.packedGroup 6 0x10dc1eb82e505d22f3c8578beb051a0a046f143bd886e18141ad84350daa0e74311438f886e18140cb807707ae0b641688eab1c720dbc1de90e126ea360a1a9c08d045601dc1eb8353118a0e3c2ab82d905a24d3c5ed8db08aaf065c04682a3053a245c0e39304871f10dc1a98603011a08ac4628197003a00941ec830d1c521714151829d071e245c72692191bae023c309438f832e0c3434c808d00ee0f5c151829d0c5e245c5f4934f24310d4e0cb9161032e0dc4703808d045617fc8288077086e0f74018801d00560f642e783530b4a40cc1cc921926e20b449ac8ef10aae0e3c4e4874313810e3e1eb83db03ba352423b9357071d155e4ae874312c10e3e4d6874313610d4e046822b0bfe41440cb8371086e0f7401583d9073a1b0c6df9371078a0b441858ef11e720a74499888b01ae24ea0cbc353011a08ac03b83d70aae0e3c383819712561a6c44f829d0c5e4d3c2ff893524422fa20cbc6990aae0e3c1398353011a17c41eb829d126a20fc9a7861305b60b740cb8f22907f0d4c3838077086e1dbc30047078aae3a9c03b83d717c62f849a78707113d0e3e1a9838f0119155e1a9808d04560f5c2ab891f107e2f6c462c031003a41fa41fc3530aae247c75383d71aa5155e13a8557128210dc9a8455792820d4c0468ea70be201dc1ee83d90bfe25f414e862f121a24d40eb8557107e211c2d5897f1b7e23124a0c08d045600c400e8e3d011a08ac03b843704ea06e4971889e921b01dc21b83dd00560abc89f889f125617fc6da869b1edd23de08e8d1e918b3e8c4954845a4e607640ed89588edf25d42e2889e8e7b17144d04707886e0f741eb86050c0209cc717461387ae086c9a78b5504622f0a1a9c2a70119086e5a98231178106e6018801d0ad608220cbc0ad0515023610d808d0cfa1a6421b83dd07ae0f6c0158ddb1f463a041688311110e3bc447c8483121902361a9821b032e184c03b843707ba0f6439e87071b7e180c2e785cd27061d3c1eb83db12ba023414889ac811b035c06c88a911aa02340dc81108e0f01dc383892a8e7b1c1c03b892b0436184c1a981970be201dc1eb83db0d360e9c3618e5905ba3c8c14583b3015e2ee21a9c70711fe086c03b83530ede24aa1a9c707043623fc0cb83a720de0d4c3b7898286a70f5c1ed850512f212944bb82918d0e4c8a10dc7070c2601dc46287071b0e01da0cbc707032e23fc14f88f6832f1c1c3098077032e0d4c49a8291108a086a148c0770e8e251434d8437269e0b6c148861d0e9e170c4a04353832e1c1c03b843707ae0d4c39e892b0d324d3c30f8bcd05022fa239ec3d7004a1a6c39e934f01522f3413f8bae8e7b10dc34d873d269e187416e8eac8e7b0ea414843538e0e184c03b83d7004a2e6c42286e901521cf44c789d10e8a0d4c4ea498f80ee1d2c3a0835313a51cf603b898713061cf41a98988918b227c422c4370b8e1802374c8c51aae0a046834197832e01dc30987070dd11dbe1888dda8dd30f5c13a8bdb1e4e247c11ec74f1259065e38386131d4e17c403b843707ba0f5c1ec81d70ad608f43b788550c0640cc30086e90b4a358c0cb476f8c261c1c753807714da090c11e82450ad6075c2f884370c061ba46b08f2d131e25344be81970aae170c42289830ede02cc0de8b6122a9263e21b8245086a00bc7a681311ebe18742e180b3131e06f45988f658e9e23527afc3d71ac53d3621b823d07ae3ab430e8d63875e18bc6b14f2d886e15ac30186e9047a075c2f883d7004a02a40578ead032e34de1d783b31a6d065e4a6893512fa065c4bf4ead87ba0f642d28dc7206535861eb80251e4602dc05480bd02ee3d745eb83af16c129b62b584370c011c1e3098437086a0f6c6b083090e0e29b41e282e505b60e741cb8eac973710dc30e85bf0c0129b65cd86131ac21c1c536835b061210dc21a83db038e0f2c16d839d1d5b1b546b74b9b80ee0f5c34e869b0c8e18bc5f54a6d886e1812383cd610612184c03b8ead078a0dcc1b683711e4e10dc1eb86030ad617242df8b9b269e0b745e68bc10492098c3838a6c97370f5c34d8bc3179e098c5cd4f27886e171c3014ead886e0f7401582e505b60e741cd83971de24d3c8b0802f086a04c403b8e731662236c3a188d49ac33ab44898d6100ee1d0c8b0890e9e47002c5ee4ead9d5a35841eb801d0d360e741e2934f06e22f349208bc104c623ca756cd6105b20b449a78e389ac3358403b4e558952221a6b0c9110e921cfc4878913061a071c97f461380ee184c6b08e55061a0c2474ccf271221395603b889f1d32361e47f874d122135863098f231d4e0f5c5f08be300ee10dc1ee802b1de24d3c6b083af0c5e361c30d86c31c623ce472a88ff129a25dc18780d711293956184830b11f2241406b8886921b035c48246139e4624343094d539ac209946a9490d80ee3a9c1eb8be117c64d3c6b083af07ba10dc0158ef11caa24344c1862f1256361c361885f0e6a3ce42828977094a25e2486cea707ae01dc21b92190c3a1ac63178d868c273c8c03b84370d621814300889f0c460b8475686128c47071c1e54613921a0f5c0128399073a0e6c47b89130c4602a430988c49e470f741ec8e5d0b460b54791891100ee1ac4793c749121d3c8e2c38ea707ae2f845f18077269e3c8c6b083af1df93c8e1ee83d90d3a) (ReplayFast.packedGroup 6 0x22b236dc437086a0b941cb93068d4f0f5c1ed86a68a971d0c39f89d086c701dc0ed83630e7e26ba1b1c47b01190ade0ed898c833b01dc0ce82b71342123410dc2a71221076e1eb83db1189065e1eb83d908b2108206cd37712a6034c44e408d87ae076c09983630db6227c046892f01b212143b740d980ee023406c81db113e1d044af819701a622b20cbc363011a227c4af81db1ffe24d206cc1db06c6227c0cb894d01a6036444a8fff12ed023604683630d320f741ed854b04360234274836322f2227c0ed819700ee04cc1eb8d37141d086e04683630cfa227c34c81db0266065c21a83dd07b645e427481b324660b4475586f70d9204cc017843502560f5c50788e911ee25240698890811b0d8c33e889f0db6076c0998197011a01dc21b83d707b61c4438590e10916086c0e1876f0e8e283a36dc89f032e250448b894d130e0d8c0ed8133011a01dc1ee83d707b624bc36d83811c361a04486494186c6076c099808d086a19f43618e830e1624ee1689232922f01dc3a681db113e0d8c48b8fff12be24d606c89ae922f227c0ed82b7122d24be21a83d707b623142784917915a034c4af489f9f460d8e03b819706c6227a46dc30305910e3e21a802f025e0e3c095473d826610d41eb83db25f21a9c278436383b604cc0468077086a0f5c017873d122e0abc3448363025e3a0c497874525f2236c27488af095626c2497c197005e076c0998435011a0d8c09783d707b60f6497c937511b613a428b889512ee12742538978923f1a1c1eb83db0905245e0cb8917129a247c1eb848512ee12ac252889521c625e248fc19703b613a4486c0d912ed23de19b88f691d3237c06c88e88edf26c406c89608e7b076c3b784e9135a1cf40ed84e9135a236c06a88a891b71a2415783dd07ae0f6c4c28b830ded0d8e34486c906c61c323b7c3d707b64d5c046871103b604cc21b83d70ede438497c476f935a02340ed870b0d121cf606c895c8beb227c03b45cb87ba0f5c8b641db832e01dc0ed85cb113d152e37b82d11bb5076e2e5854b1342076c246891083b70a9c0ed454b83b60ade3a6807683b7065c046807707ba0f5c2a581db0b060464342876e83b7065c0ed897c847b12ac44a41db8a9608f415b8197011a01dc1eb84ed130e227c2f98d4b0bea23fc0ee81db129a243448f45f5832e4d4a2a5c5cb032e152c03b889f0bea3e8c49d45f5806200748a645cb847a13b415b454b847a0adc2768197011a01dc1eb876f1b1108f615b8197011a01dc018801d047a152c4c3871106f20dec2e5820304161a1472b89348b97065c2a58987011a1c441bd891f06f225341eb8e3312fa077c497454b832e023403b83d71282172c08c897d0a961b646c285a90b6a3bf22e5c3d700ee02344a088db0db6065c39e85f512fa172c47f81dd03b6250a2e5c5cb12e91cf603b86d70e79250e48f83751299250603b86d7032e227c36b8fa3032e02341eb8d89127701dc018801d0ede25d42e58208847b01dc3a6823c91b7352c36c8d4886e70f6c1ec8eb2847b0adc0cb808d00ee00c400e837311b61c441bc837b047a082c342893597561c2a11ec08d0e220dec03b823d07ae24bc1378d54925f0f5c64148db86e601dc39ec197113d1ac6346858286e70adc1b986b10e7a236c486c375227d236e39e88db12be02342fa89c507ae24440ee8d49121a3ffc23b89ae921b0f5c1ed890d0d02120a486c8ad01ae26ba2fac3dd07ae17d239ec08d07ba0f5c486867f0e7a15ea486c031003a3e8c10488db891a2682358c373054a24ba2fac67f0b050dce03b8747056e0234388837906f600c400e867d06e6082c38586c307ae24c44b089c90bea1ac21b9c3dd07ae15ec2c185c723050ade49a88d5056e3e8c45d42b7926a235448683d707b624ec44182b711b219f42458372856f0adc49a88d5121a065c460808d00ee0f741eb83db0dae1d0436d88db0702386c3408372927724d446a8197118201dc8bc874d11b124d60cb88c1122f1d3c03b490d832e230403b8f65032e23044869179110613a4464843507b60f6491982d70942129c466490d80ee10d41eb83db11b213c43a588d5118b1a042444197838e065a45bc3d711174c24662485f806200743428b9086db0db46fd483f886e1c1e1cc92448d63077c6a5437381ae23220cbc08d00ee10d41eb802f0792065c898835b06e204bc1b983cb061a360c31c8d3d026a348a1b9c43707ae00941cc839d0736187c05486e9128a1cfc4a14197811a01dc21b83dd07ae00941ec819707960b841cc839d0736187c05486e90b4a251449f860d0c72362a0cbc3c9032e0234018801d05b20b4489686b122460dca358c3c9003a065c018912d061a023403b91230c2724bc3a4892c8aaf04740c88c5086e70f741eb83db06e61bdc94288b6877b0e64145438f8a121f4a1a9cacb165d086e1eb9374832f0f5c6c4808d80ee0f5c753821b071e065c1a983991bae3a9c10d808d077a0f2470380af05150ef61eb8be117c608ac00e802516fe09cc22c92bd011e30b21a9c21b032e0d4c21b83dd07b2217c30e862305aa168a1c7c6411ae50d4e10d8ea700ee0f5c358421b832e10dc1a986010ace4dcc21b83530c02159c2b5819700ee0f6c1c7821b077a155c72c43bd877a38e210dc197011a17c41eb82db1e46086c05883ca8aaf))) (q (q (ReplayFast.packedGroup 6 0x24e41cc83c306621b9c37285f712460d6c1b7896907260e4409e8e7e824b26744d2874300ee15541ee83db07561d94338885b10ba219442387db1cf61f2c71681250662064c4b482b10d920c3c4a886890cd20b94402430f832625a43648331134a10dc018801d004a00bc1a483470726248c27689290b6e187c49c899510624d2c4cc419386660cd44a89383124504961c6874320f60a7c152893912464e0c494895112d245543608ddd063a39fc1fe86970f363ae2069c1a7056e26742aa8031003a0094017835f0e761d4c3ad89a112ea19b417d869110b621943ed8e2d03260db416b82d306060c3c4a8889906962d7c06988e707261424092818712d2046c35f83891cfd064e018801d004a00bc0de81b30726239c1a881928aab0f741ec85a70b5a39744cc436d834e0adc4ce835f0eb625d42aa80870af60db4705457b8af615521b6c21906d915ee0d382b7133a0d7c3ad89750af6167c15289228b3f07d48954555856e26740d3835f0eb625d417d87530e7622642cf898d0aaa15ec15b899d034e0d7c3a989a10cda1d6c4ba82fb0e76169c34888651c5a2174410885b0fb60f741ed868b1c3625a435f833910fe0e2473f8b5f232915564d0866d086e0f741eb83d91cba26642d6869110b6218c42388370aaa26543458e0f0b0207d4302455587b20f7472e89990be61f942aa893903ae486a2cfc899095626722bdc3dd07b217346df836d853e24e21afc0770e9e25d40e383091c550ade15b89a50eae043c49f89a0856f069c18882b713421d746ed42b7834e05244cc860d0dae043c39f86bb0af61d8c4ca89750be619d42d4838d20fa21e443e881f1042213c2aa86e50dc6190c0208351253d069e48181a7133a0adc4d0810f0ec61c7215bc1a7133a45e444c82b7245e035c4a841a7920600c400e86a10b72069c2eb899506be26842cf80770e9e1d0c4ba89a5038e0e741b6895104124b522cfc73b0ea61f744d2859f10b616ac4cc435f932a16e421b86d7021e17cc300835f0eb61c76153897486bf26942cf8221133218346d941a7834e01dc087874f0e8626844ba89a50d0a071c1ce8e8305a20f2a0d3c903086a0f6c01783d90e76250c4ba81c70ec21d6c4d089a50cda3d0c35d885b10ba39ec41089cf12720e644ac8519093a264415189230e3a239c053835f030a4b0c0d392708e3b0e5427a871c92b30e644d081c712b21b942f892f492b3071c00e802506620c1404780bc92870a9c48146718d2219c4148898c92830f5c1ed868b26491f2625284ab0f9124fe33e8e8305a244e249ac2af12671a24334491b868e246a497c2d9230924b6361867d1ea508e61ee83d904720ff4499860b0c1a36f44ad4927925a24942528926922f2cc4464429187ae0f6c14849118d0e122a277c6871d05122e1eb83db09de122a2cfc3dd07b208842cf460f8c22183a486c2e905ba4d522d5c8470c1a16aa47fc5f3135d23de0fe86b091e710dc30090190c0923a621b843507ba0f6c017812f21c20d6c44e866891c717cc4884221886e00740158025005e0f649b682210c3523162d6892c8d630f741eb86b091770f741ed82af2511227e1c4886a824b1424092489d8d321a6c3b248459382228c25489b2907f26f42e3c5a90b5a27022bdc5c70af520c61ee83d917311f7e16b82e704a11e7e1ed83d909391d7e33b866d12b906760ce810f130d0d8e087836313a915ee21b83dd07ae1d7c33f81f50c0a15ea307c60f13991dbe306893e8ebf0f741eb8e2e878f0b7c1e346db873a1b6a3a0c3db26790d3e34d92fa86870d3c1a147138e8e2d12335c13d256d076e08181da8abf157c7c0430b8ae2434a0d6c30b035908a614382288c27106c579450d88ca1432087c6d7021d033e3d880ce8beb1134956454b84d6425226ac0951791123601f9280878f0b5c7db423f848a08fa1a2d2431df50c7e20e92b485e7050c76142ef82864a82109c6990e25076e01f921083b304d475e4197887246820a4c3dd07b24b5a08ec0890845043e03b874900ee043c08e831f1bc502ee07080ba823b076c08e814900e2116405e4149821e052403b8363032e0e7408e83cb0602257433b83d907ba36fc4e583091d32084c18588a9173a0bbc1e483311062076417941db821e076c4ce431f821e052403b8363032e0e7408e83cb0602257418588a906123a6414a82f38c2644c40efc0d311a9076e3a48076832f1d244e9410f82920c3434c811d06c60f741ec81970ebe0f1c16d82e1073a0e5c41f8eab1f4625844b885a50cd619fc19f89a5091a043a0cbc149061a04741b184370662076c0cb848d0b8217147d186b30cd61934087839d26864c1430e41dd908a242c47c81df11e5043e48989cd139225842f982f303ba043a0edc363134a0524186811d25fd05262fa819d0292253433b807712ea065c24685c50b4e170447f897d12fe077410985f30c5e473a0e2c16718a106fe254889482933e8c2fa411d8292067408e81db06c626241b98979038625dc2538894829304740df81db038a3e8c06ac149111a22ec06a89528293036446480d7110504762a58363033a071c4c4811d0fa614144bc84a90386225208ec1b3038e063c0de819d11c6259435f83d711820d1418f811d0fbe1e7c0a484d309aa12144bb454b833a071c4c1436380ee0d8c2a546f78956) (ReplayFast.packedGroup 6 0x1da06cc60d17d5034e01883d701a501de396819d00620f5c03b810f04262f8c06c419d8062147c046410f80ee1cb4018808d0b9a147c34e80d9806202341eb89950be6268434386ef1d56034e9678bdc80ef1cb4018808d086e3d9c1eb83db07b235ac28a849d241e35fa018c03103ba022c0694031821e00c403b819d03721aa41eb83db01b206fc2448904837f0364087803100ee06740dc86a907ae0f6c24481de81b3086c0188077033a06e43ab81bf086e036430083db07b211cc11c849d0a3214540708d971b4a344c166d03d21b108e623c847108e606fc0dc810f0b4e03640188077033a1cec4dc89b313761a4c35d80d30dc6170443889b50c1a0b3210dc45b037e043c0188077033a06e4354843701b2180444e875701a617041b684590c362fe475586b9094e11e444388a5115e228c3068ba50d2906fe0df821b01b201dc59c421b854e03640188334837f00c403b821a837303640188077033a034c3b2836d06e621140df85f3021e03642e7858701a600c403b819d0eca0dcc1b68239007e06e486c880f0fde1ca41f141b981a600c403b819d0eca0dcc1b681b9086e036430080e11a221ca47a390a28473034c0188077033a1d941b9836d037210dc06c860107b236440708d0f088e4344407880d0fde373c11c872907c6000414f809e837f00c403b819d0eca034c1b9836d071d047617d869110ea451206cc1b9037e043c069811d0b9217141b98239054e0364487423980ee271a0dfc10f006201dc0ce81bf0ec9077e1538976821f034c22c839281b33954483407781b21a9c01880d9265a034c1eb83d908b2108c045836d06c6043c3af873b0eb601dc4b0888d11f2257435d87d10952216c4aa8e7b23ce08e41ca88de80ef00c406c932d01a60d8c03b836d06ae077c4544357821e1cec1eb83d908b210842d3836d07b6400c42e88210912121434584d30a2a1e7c42285f30c8901de01880d9265a034c1ec836306da071c1988357047a39ac03b80d308b200c421b88d51282180497a407787ae1214275807711050d8e1eb83d906da4cb41ed89d1115a12a44dc8373093a49f41b141df87ae0f6c24484850d1e13ac0ef895c871f26e44e884a911590dde1b7815a863b23fc4d4430f8be6228a06cc31d01b200c41bb830f0eb6043a1bbc0d306db116408e431d806203643ac830d073a0c72187c30f13a10d4e1eb836c86a3086430e40d987ae0f6406984590842034c06c8459071d0c3e37b89ae81b300c41b1876301a6116408e81c7086e1804302856706a24de41a980d9061d0d4e2b5836f04e90776069845903b90c3e46a88830956232211ec2d71d91084e1ee83d9107e39741a941bf8b8a034a018c03103731164069419384ea180a03bc4a9119900c621a802f0a121a24148922f00620ddc03b8193058e0b6418786c90dde04bc23d891683271424917803109da4c9a03bc509245e00c41bb918500ee142491781b9060224aa018c0d303721424018802f023a0a447238689086a24ac03b8193058e0b6418786c90dde04bc48b8b31110612ac46a41938a120a4472381b9032624ac03b82af07ba0f6c378869f054a249a0c9c50901a604741488e470d1222544bb81931efe12ac4c14193823a391c34482af07ba0f6c1ec875d130606fc4bc869f09421bc416b82c68063142434480d3023a122c0c987610eba08f40c987610a1213b41bc80d307ae0f642aa82130842108c04580e100620abc00e857b040e15bc14782a51dbd15ee1bc92748aab0abc49793548a13034c1eb83d90846142427681bd01a6022c48f852f0ec211ec4bb82a712091426069811d07ae4b8406a423d92ee08f44c143b587ae0f6421084230116173a13bc371079106e60dc8277071f071c97a42779b8e1d4c13b81b90d361b0c187802f071e0cc427787111b8613b438a438f8ea61b0c13b869b061e14242aa838f076915563a981928a131d4c03b81b9196a18dc65644ef94ee259448d8948876b4d841be42778ea606e4361843504ee19f41da8e830e160dec49d427780ee06e434d86c3061e034c2848089011609dc1b8837b09de1cdc06c42778d861c3442f82768373034c1eb83d90372022c21144ef91aa1d3c46041b987ae06e427784e915a1142606981dd87b20f5c211411d87ae0f6408e41b981a60f5c1ec811d0be21a6c361830f0372077409285ff00162f4413183fd924a246406b888883bb06e434d86c3061e17c421b83dd00560774284800b1de20ff2284c69b0d860c3c0dc843707ba00ac2848f6f0dfa1c2416882db00ee32b41e282b9075e2532284c69b0d860c3c0ee83fd87fa036446843fd86f624f20dcc69b0d860c3c1c981b90be210dc1ee802b07fa4d549a78ef100ee19046a78cad08fa051c1d788c91ce625da1fec00b17890e4e43b80d287230a2c30e421b8436261a1c6c6771cea42d4372436d8232172c8c1435f91660a9c460435185b61b6a1a4c2d105b60f2a1a3c2e507950cd6471890a863b188c0ce430f87ba0f6c49a42f785aa0c0c1a242b792a612ac44641a78cda0bec7e68690832706f48af41258d0a3a0a069c1a7056e2674069812505f60bfc17b8975113225443538b43131a03bc2528990824b26744d2874300ee1554018801d004a00bc0928975038e1d8418489a10cda1aec348885b10ba1f6c73d8821139e)) (q (ReplayFast.packedGroup 6 0x1fcc3da87f90f1e038c00680091bb237c40f082bb18ee151c11585870b9e43042428a62869731cc22091de82cf20ec7b5412384fe0c6425e81671f3e1e043cb87bb0696048a1afc85110190d5e2f285f486a701044e183e5053a39ba1a5c00d04ad0cd604b831d9cca0fba187c69d24490c063be8dd085f70e743aa906e859b05fc7e542b7807601c422a880f101a1fbc3fc83e521fe108c7804291898211fc877423984ea418a110c5770c1101d601b8074843718c463d4075820a01d2109d05b1bc1077e8218ada83bb01c475041bf8ca213420d3d06519b50676055819d19be069c6658f3f197a21048fc41a78996336c22483d1033a337c0558c130966390c3fd9017193506760d381bf033a332a0dfc4cf099605bc42c8069037e164c74a8289197a1cd432380e0837f338c3178ce0834f13345c58b8f099e39642658cdb087202ac6098d2f0c021be437f8669034e06e68328cca834f157c13a419d8996336c0558149a0ca304a092c68f11b5047e10e85bf1c49046e7928f0482330464544829d15250466153829f150d045623284671f8229fa087c68b1db5039692d911f22ba184c8b58e13257d037e27584e9070d0366072800301bd035e31f8c8c81ab3a7c05c40d3803a3bac95d8734811b2aec7128abc80ef0f4425a8f0280631044872402f881a10146298402805708948e5402586960e3200ec01d00ee00c4046843707ae0f6c1ec802b08b21d5c21085c50b82180430d802f09e612740128d6b1b1612444da860d137500960178031011a007421b875700ee0f5c1ec84590842170430d8025092235b43138d68805f00c4046801d086e1d5c03b83d707b2116421085c10c361aa41ed80d3005e120c28a8d810c4e35c2017c02f003a01dc1eb83d908b210842e2802b06da034c08784a70639034e017848f0062023400e84370eae01dc1eb83d908b210842e0861b0056171430084351ad635fc6c58d75089614440a4860f08ae029c4068dcb1a1500be018801d086e01dc1eb83d908b2108401585c50c023314012c031011a007421b875700ee0f5c1ec84590842170430d86a900561a6421a83db004a00bc28384a105be0b9c75586d5239605240548d6d1a1a0b346bb402f803a01dc1eb83d908b210842e2802b137217cc4d9402b803a00c43ae808c803b01dc21b83d707b200ac069801d08b218042de8420803b007403b836d114a272c01780d3006202343b28373095226d2069c01d01a6272c0158031011a17c403b83d708b20a4479189ab26aa1a7c25289b481a700ac018808d0be201dc1eb869d26aa1164791402f806202343b0802b0be210dc01785a70c0a180406a80d701a5035618084370c0a0dac479402f824a00ba015c07708b200c41eb8cbd0c7606e200ec125003a046401883d7005603542c380771aea0ed401883d71b0a2f9c1578077011a1ac42b7811e803b007421b860501aa10dc00e860103fa3e6406a8437003a18040fe80d911761ae4346819d055e00c4046833106d60dd4474873d003a00ac018808d0e76235446081a711b1036621b860105b2387a00ec0d5055e161c018808d07ae00740ce86ff26aa0b645f191630ad6046c06c401d81aa0abc3448e83005600742c38031086e0f5c08c861b1b0a362c08a88f702374e0c2e741158c1a24c206ac1bf033a03540158437022a180430280d7928201dc1b680d7056e257206bc1bd0062023439d80d7135a26bc339900310ba20840ee815b06ee0554198836512ee046c44f896a83bb00c4046873b09a6145437586e306961ae435d89771c1a26c206bc07706da00c404683db07b219ec06b88ad03ba145424e872883bb06f403b836d0062023439d815b06ee05541988365112a046c44f8890822b035400e807712220db408a83fc837706ec1bb41bf805606e61eb8031198904661eb801d0b4e171c5ce811903ea23120cec5c70b4e01dc0ce8b9d01163bca06ac07706da161c06a807707ae0f6c22c84890d160ed2069c3d707b6034c06a8489086e1a1c345860081a70db403b402f87ae0f642108076805700ac03b83d707b200bc2e4808b084900be01585f10b0e01dc018808d086e0f741eb80d30b061ac43258653024a4bb430d861d06da1d6c1b98315037202e4018808d086a0f5c0178523036606f409592f906bd06e6012802f1fae029c07d40d3973a00ac03b8031011a10dc1eb812501a64bb4857856f00620f5c31d8d728057161c015412588b201da015c07708b20ed200ec261003a00ac06cc4370c050076151801d005700c445b401d8056098403b8031011a10dc1eb8605003a17245f08be326a9007621b82610c0a06e400e80d9248206fa06cc5870062023421b83d7024a4d5430d80d9122506fe01883d7178209a45e641b98062023437f83d717aa2f5c9aa402b84c200ac0cec5a70062023421b83dd07ae0f6c5ce860521721a1437f81f7033a42bc11093550eaa386c2778bd4833b00c4046890d0b4e01dc2c4935505a24c62015c5a704c201dc21b843507ae00ac1a9808b24ad0476336811c8293183c3b7894480ef01dc4c6819d006202343b18975029238044a14149806202343ae89a10eae1d8c4ba84370c0226542f981b90292250a0dcc9a5006210dc1eb89990c3618346c5419d8f92267203bc3db07ae01dc244410f861e22b203bc68b0d02) (ReplayFast.packedGroup 6 0x9fc5d94013807a004a1a9c35f15b5059e02b8166857b014c3e087750f5e48da07fc63f01fd08b6264837281ff0354071844b0a023a8415e822d01fe31240c8d0d1101a373c1a940ff845a03fc31d8cf681ff110422b881110122034403880f1d46025c1168b9f010217947b080ff1f1211b467784b30922204c8638191095d08b622a80b90ae21074885846d048a017437d80fd063e0cc40eb90d9102e1eac4088809028608b487e838e863f3e8413d831e857b3a84071850101aa112c15e929d19850d4e7aa8ca0857b11c422084570c760d4c02a82bc86a7312c97b8cc4857b0af422a8528857b20343fc8441057a30fc84880010576161c32387250583190462742bd848a41444308081045215ec1398ef90436418c7be82c1057a1bd433483531fae125c0e6457b902e1eac40687f9088211542c48587057600048ff857a8b133f0c32345838bca3e52280c501188a4a5c6e78c451eaa3272280c5010b0618ec674458399ce110422b880f0fde3e848598cbe8adf057413e8e9e8a03035422580e3010218ec04b8ce710c22e4c67485e50a0232fc7b085559f123abc56b4553899217b41b945339eaa3292298ccef19e23e8460b448b99fa14cc60e447584e643a222dc0e11af5112e31d844b0aaa473422a8bfc8897142494e845a871f0624258431d8c6e33ea06ac0e301aa14c431d831d19ee0e3c6248fb319de100c23a8c5e871f025c21a83e5098a33bc7c88c5e863b475c0408455063a0e3c225929909163e846258fb319e1122e60b8fb31805112e6608fb3187d0e3e04084550896122c82e856f1746312c6518c1b0396011420e910307de15b423f803d1e5e0e3c630448b998a30fc1ab86411991112e647856f19050c7604b82391746323c662844b19e240b460d8045083a0c72225ccc51746026c04b8bfb0916154c225448b812e33146518b4f0bb2182c01c87d50eea1dec3b987af0f761fe424590fe8473179421a90af0471152e04b83e501c1112e60d8c03012e0f9211cc239218a112a298c53101c60354313854a8af74834654454b8882115c4088809101e1eec3c591d701022ea46488cf9198e417460e8045083a440c1f7855d0ada11b401e81031c6a12bc736849118c633cc5ff817d0a963292298c0d501c6136c29891d7239a18c42998cf3205a30722b7cfa10169154e022841d07dd14ce67c8fa1198d14c631886410a2a340226dc6311921136682a8c088917072c01c823104c646dc0f0853120d219e4424881f0aa50ab61568f5488f317947b34475a1a241145e540d581aa11c604d8bfe81ab18ec06a8c4b19ee11c4662863119fa11d464784551946448c0e5852908821154265817d1d3e09f422b880f0a5e1eec39282570a220c5c7ea813088eb038c6748c8f20ba306c63091230272107413c8155148d11c622a80e088df3f5428842ad84c609fc989878083cb00340f2422d88ee040c749879301b1073e7ca8c3882130ed425e40d581c6475c23c848b1d4203547d0810918923ecc4268cef0806317a084cfa1173e110422b880d100e1fe44078ea30bca020421a84b301fe33bc24884f707f21c5c2c3861a81ff10d425980971f42408c20190d525e239da06ac44108ae205c3d5880d100e1fe440a87c7101e1eec75185e508aa320c7ca8c3f039e330406a814504da3ad41d681a301fe042411641cf896a124427b83f90e2e161c32340d58bca110422b880d1f2a30fc40787bb1d4611540e78c5502fa156464b80d5250a072c13e8ed1086209620e7c44108ae2df45c0880f1d4620542f883d1027212ec23891b30c82136c237847519921af4372872510e2191c3f18c970b0e14cc0e7422d82ba2df45c08e9f04fa325c94182a9039610c42f185e1045a095c26d84d9055a1b7c23786488abf15cc856448b88f217948eb80e319ce32fc6448fa1182a00e46f08fd30ee633943fc864121fe122c676447981c611e42878fa10aab18c467c450fa3ae14263188cc688f31104284905d08ae307440787bb08f1142682f8c088a03441460a42b790221ddc1ef805300763e1c15b44ef875a4a6a25ed0af1bda0dca245c587202904de09b8e8486ff1eec1bf44838f761a5c64e44798d2e302a238c0932075116e3188cea88971c2430040e381c631ba0fdc69d0d32174a00ec01d03f5017e00e805e887f007436e41a9803a06a221bc01d1ded03d600e80f4842f007410b4223803a088a07cc01d01f103a600e80e8886b00746f94401803a1002201c01d1f4d0ff600e850087cb007474341ef803a07ba1eec01d23450f6e00e8f8c87b3007445043d7803a3a5a1dac01d0d890e4e00e906a871f00747e3438d803a37921bbc01d1b810dce00e843e83e700740f94033803a00ca1b6cdc918d10d8e392852881c718ec0718c7883bb143c06940e383ba301c0718fa106d50d4e040845502fe3a7a071c63b01c50d2e265925d268d086e13990f281c7038c63c834b18ce09cc10d85e5227631cc94e8c6c8697007410d85e518da2dcc040863f18ee0d2c384913b0c0209842a3928f18d237cc0e58353186d0d2e1a58c6c81c731b40718c7904364a74639836306d718fc63b436396e6020422a8f8b0171038e6368c7901c6086c13a898b0c8231f211cc01d1be64a3c11c40e398d6319c15c804104da11040ad820118e611f478c87f50fda))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9d404b85e51f12326c0e581e321aa118424387052095034603a8cdd190e08cc04b85e51f1233645c58b8f01a232b40a382b903c209345168a9f02b20b2c7f28f8e83c3011479d82cb148202ac0ad40d180ea321c01e8cdd04660f442378c13049a014c6e888ef0eea02f43d78c9b0396004c0f080c301a231640a58a2c88df025c2f28f89008a3cec64d81cb03c642b41fa41e3807a025c2f28f8917162e3c2a3902303c6336c3d68dcd1fca316475c80ab18e10b06160820b80ea337465e820b00ea337465e803f07ee336478c87f70efa3b6460987f31bf202ac6389009242e336c62c817d09961564139815b025a04ac42a846e8ab301d466c8cbd08fa00fc78c8cdd0fee1df476c8c13015631c40a1855902b62aa22acc0750cf50d5616882dd04a249020efc435087e268a06ac0d506aa077c89183f70bca025c1308deb215e41c458486870ab209b41318c9516ee408c8a0455996ea31fc8118265228232020efc1df187115161318c9a86ab035403a83551c82014c95e8037134e1564641435586aa30fc6248c3916da30ea1aac34f015a171c604434f99ba32f4105cc8703a72db464d40d584c203541a781d30c6e312a0e9c26103a618dc6748cf7006e3b643bc8ea5015e31e40a182a51d51074e038807504c2025c0238b8f19be2e2c64d85771ec2179479d8f8904ca181c2308cad076a442433487df21ea074c2a2859b06aa082a1a7c0d500a60d3c61f8c491e1a31121a7c0530b960d3c6748cc51e1a33da1a7c26107ee37ac2a385750ac601541a4834e8d2311f4561434f8cea325c1328ca8869337ac2f28687012e0dcc58490710dfe45043a08403069e02bc70d82af069245f2343c2e11c4a39322e5c05300ea172a33ac03b1e3e3b622e5ccdd197a3c3466c40d584c201d42e580d5188619d431b8c208ceb29a462540d584c203540568c1b0c6f15dc6f540d584c2337c0238f610bca3cec06a45cb80ea19d413085cb0c6e312c624863d20e21bfc62745cb80ea172c3434689a012305a2e5c261015a172a343c2610bee19ee66f8cdd197a18f45f887a08ceb311466c80ad182918de61d8265187917de65682651935172e60d8c0f08fa00fc83884350dae12cc87d438f8bca0e3a2e4c2731bd5088e1118fca8a1f15dc18e44418c8232e21c7c27326d50b062f28f610aee10d407fc461090e1a1c30040d5890e118421a40b5831e02e2040c56b063901d631d82c1016a03fc03a818f010203543188ba919fa15dc7b08641208e3d9c680431d8e124d8a160c50f016b01d406a84410c7e17241c78057016a0b0499990610bed0b067d98cee816b02d41c7805701fe03542e4807508820b0499985150c6e418460f42c18c7e02d407f8515063902d61c7809b01aa172431f82c100ea063c22a8cf7266602d21c7c0d500ea063c04080ff058218fc2e4863b008e2e8c6258cf7012e0e3a2e4c2c10c76475c66245a99eaa327a160c075031e11547d585e501fe035431f805508f2180416085e5012e10da2bdc2732491155621a80b881ff0fdc03a818f01fd0ade31f85a88323190467d407580ea43444068dcf101e1fbc0c890b30ce901d60c88075056d14ce37c810886bf18fc66142b787ee038c2208457101e1fbc85982b7181d064603a863b06be0644868880d1b9e3d542bd8c0a86bf06441af83f701c6035431d88610016172c2998097015617947b08b4d0aa906460c883f701aa115403884271ef618ec8e241918b9218fc0c845c98c760fdc07180d508aa14cc7bd84270c7e1722299c533189519e67aa8ca28ceb3d5464b46738c7e31221afc35f0ce318c431d8cfc8c4f42cc60745338156306a1afc6270c620d7c626448b88fe3d821afc64506be331c7ba853286bf169c2f883df09160d7c65246458c7e33e2321c01921ad189e03a8626845b17a4116462787ee038c055860f8c623072302ccf507ca33b22e9c47725710ade0558c3e8427057490141df84c630ea06ac63f01a9073e8328c4681ab077c1fb85d3191a084c06a82b7181103561fb80d50c6232442f280ab1872073c94b42138ba6084a2fbcfc9182d0ade15b90d88ba7077c02085d28beb424467245e18a4634022e9c1df0f2a21b22e3c2631815167e6f5859f0c01136e376876483bf077c28484db07ee03540ef844108ae203c40688110f76373c3bb8de10c76122c42986970b8e172460c45c78b8e172e6018fa1189517260558c488b8f02ac60545c58d1e121a2dec4b509aa302a1bfc85306fe1e0226dc1df09b5160e79b918e8ae3011420e84d9812e0fbc1f884810aba2bd20efc58307ee03540ef8c3f1906110422b88110eee37840558c0e83bf0fdc06a81df18923234220845710221ddc6f080ab1831084e31d8c8e83bf0fdc06a85bd015613640ef85710426190460f42138882084a2b8c51d0ae116ae37c86008ae311041098c1683bf15c432081df183d15c631d85710b5513661fb80d50882115c4088777015613622decc390882115c40887771bc2300c7d0863b189516de24790cc8b57306c0efc1df1bc116a6320852319f5167e38482748b1323ac6784583976a18ec0c890d1101a373c7aa857b0b0633122bdcfa1194515c62f28501a316413224bc0bf025111c678e8de088b7116c689444b8e5e187a1c7ce9b10c215c457a83f4826f0eb4132813686bf) (ReplayFast.packedGroup 6 0xaf603a8cdd0156310c1d782bd193504ee03a80c302ce04ec1d88cac8127004c03a83570126131421a8c4281270d5c27c80928b1320043be8078812701d41e88c43190e304c5c58c5900a600e411c809319ba3b643ba92a9193513e61ab807518862e3c6438b8b012e10d411c84c10986326c27c8cbd1fc6399486a44f996da33721abc357080601d466d84f900ea3ecc63844f9889a01d464384911936072c1318f55055a09fc3c0878508621eec41a84f904ae057418b91a686af0d5c03a8c87182615663b58c9a86af01d462c855919ba4abc66d83570609156603a85e51f4247c465e419f833e338a0e2c16503891406236805700ea23ac3ff880110321e1c7aa8d5925b6356a0d3c4c503ae1794430856b0c02069c2bd84dd8e061bcc91c8fa4897b3e2c11c446f886a130c23c85630aea4d9a1fbc5e507610bf67a5899a847f376c169906e834f1a7417582e50d322f1c11f82fc802701d40098cd8833b154c25e4013833a004c2f280751826069c62c80c31a0a3e543c441a780ea304c20181a68027004c0ce80751f4232f402b844d19363dd4888419d80ea3364237819d07ee01d46438c1318b208c424bc0c3020a3414765807a88df01d4009819d18863164055807518e23e847708cbc833b0fdc009846f0132179403a8c43190e304c24b819d1f12493465e449780ea304c0298c87007a08c42f28c710286040403987791d4a43f46718ff30a0232f2237c3f7002601d423780ab188511be6218fa1197a3c643fa87f30eda37e423e8c8718e2050c7a48cdb02fa150464d827d04c6072c80e825887ef004c2f280751886025c1fb8c1308de31641fd8497197a12c67c48ad7266e3d8224bc4bb006e11f426e8f19195a1fcc10d8df91ea111be04b8075002617949048cbd1f122b5c7b084cd21d90fde00980751f4202ac6388cbd03ae050c23e85a71e321fcc3c78ea51032040c87e84b101b248340c442c190aa40ca009c2c10be2004a1bed17f06f90af613282bc871f0e3c79c8f6086fb4b6426886510b010dc695e823318110d6636187530e1d0d263a9906e858301d466e807506b20d246568c9b00ae113488887830ffa01d415e8869075e0b021a4c35900ea0d24643803d193608cc02b844d22221e043c187af0ffa497c81f434984e60d221acc0750bee09841a4c07517e20c1631e8ce28583338c1ab8cda857b015c22691110f8a1e0c3fe85af2145073e952861c8027004c0e78c4a837f0ed40df870e83c7040c0a186a521fa078c2e941d38a9a08d481741cf8026311462481d3180600dc76c87750f16073c9908c34839f074c6018403039d074e03a8c43016231145b58b670bca30dc0a181d3187e106c8ae86130ae609540aa848708c2230c1b9425581323f941b941d3828600fc23e83e3200e1fcc6238df90806485c61a40138026074a0f1c8090f4d074e0e98cf7015a306c01b8ed90ee61fe40f1820b8c7a33fa0f1c0530a3216220f0d00919e1074e03a8cde81ab4af406a8c2e826f074c66e40ff947216cc51d40d5a57a08cc61340d18066031623480cc8027179406a8013086a031406880ff1bd609d42f280ff0c0237ac056843501a2093437f837106f604dc6468c1919f608c40578c7715aa0ecc51a4137815e1794056843501a203fc30087050dfe37ac1bd81e106ce0fdc09b90330c3609f42c392fd0806078c0298037257a377c3ba87730f761fe415d842d0892322c7948c9e83c730540a18c0683c309340ef92bd147216cc3578a3a83bf18f460f41378dfe025c1da85e5086a077c0f082e10e5e04dc72641e18bca0ff48a041df88061cd40bd92c9004204a207fc5e5215e02b421a80d1049a025c1fb8b090d0e02bc07f815b040209d451681df257a30620efd071145a24b42dc8a5081ff0fdc2f28b090d9a077c19783f70bca2c24068824d01fe17fc97e815503c21c940f192bd08b228da0f1cc07182e3cf460241e19dd6408c15782d107960e020efc4031fca2d248328b9481ff41c437f91412046100c15782b105a205541e5837c81a315dc07f8f60818b034406280ad015e056c1008ff7049a151c13a8a2d257a077c60c40c5886a12cc2f280ad015e03146f586010dae1bfc1b881e10416339a0f0c24d03c607846448c2918e633b42a68ab283c307840ef41e38c7a33220f0c1e10a9a2d6a062c547018a32246148c15007a377c3ba87af207e3272062c0c50a8e077e0ef8c83192e0af460741df8cea302c5b68c08826f4b642d140d18bca0f441fb80d104e602b4057815b0402077c30086d703c632fc64e8c1518e6339c657803f012a014c76c823702020eb43ba877b0ee61de43f087c71d4a04dc1ac82a90332316c18b825502ba125c3b341e383c6082e6618c191fe631da0f1c435096607846078ca918da00dc76c83ad17a61de20f0c47d21323c620efc27307ee02b4057820102b6179485780550bfe07d40fe8b090d0e21540ef8c1518e632bc0808237075a27641828a3483bf151c02a815b0402077c33a8237195228f4519833f1461077e6078b49180e077c34440d18bca37ac83885750ac601545848349125a02bc0ad820114a216b42dc8a4f023e28b2009c07519ba082c1608c8701a2304c64d8dd10eea014c01e823300ea0f4404a81cb0026030c62c840319b6112482040d181a201d466e8c870466)) (q (ReplayFast.packedGroup 6 0xa41014357868232e4214834394de1d3c5404305827e319207fc0ff0b7216d454242bd8bca00a40ce42a98c360ffc288425793ae28a42558a2a8473234c46584a91101074e0a38cec81db074c0768343160e0cec586420d96422c9438987491645074e1d58b0101d9069e1319368834b1dfc04f41938da60ca206bc7050cd1035642a9151065101b603681ce818310a4202404f81ae321c06b80131996035c0608c13009e064a028d0351e0e01e2027c0d52556035c65e8b89171a030460985931f0609f403481a50816326c66c848f046240d423981cb04c61fd43f687f713861f1c3b6877d0aa2152479482570862178c1188079055201ec004804f00a20be41c483d3041906962c9809700d208e41f2930e826f3dc47e040d581ae030409b80d5197a02dc06b8b8f171610d426184c11fc60af206ac0d70182304c06a81938ab2310a06ac13701ae32f406080d5049a064c2a281a518b233646098c9b19ba069c37f8304834f17943008547246e1ecc3c79320834b33745c581d28327030405b80d7195a09b466c80690326316409f81a7018202f40d28356834f316465692c9034e326a1abc2751459064e06b8b8f1716179412a819283a717948cc8255086a180438286ff1ee24b8c2cc8ac8834f0c6413a8e11154106462d58f70826f035c0608cdd0a8a074c60940d78be2002c09b81a70322035a15ec5e50b3d064609b85f10016030415e80c1032218fc60c419f96da302a0c8c1370be2002c0098191033e08e4620876b1931067e0cf8191826e17c400580c103220af611c80b68323030405b81370322466421a84c3098218fc2f8800b19863f8c15e4191826e4af431f835704c2262c0c84357a05e151c15ec4790321069e11c81a6826f030409b8c09026e322409b82bd21be30e215ec013026e32141ab84b515b60af41c64357826e004c6428c8b01ae164c32387250c82324a15ec44300d2164c323840b0e2e123c68e8456826f04dc06082bd182a0d5c622804d088e18fc6738f8304fa491c8654357857a04dc0348357088618fc6738f830b2609f4323840b1c82327422b8717091e203c40687bb100e3ca421884f686af0af46728097026e18fc67385930c8e1c943208604857b0dac25a8443057a04dc0d3806915b62034403842d0b260d5c323442d95b60e364088777257a3afa1b5c137034e0af431f80970bca0dac9558f8919de132c3358c5e86d704dc0d3863f057a0dac034838d1f06164c13e86470816141401c8c9f1982098c2fa9035085a47ba1c6ccef0c82147467d436b818202f21abc5b708150d3e24784f6857b069c09b80c10c7e30647c1884104fa303c2398c0b00820f8c0e5826321221fd42168f32834f030405b41378182004c6668c11026e333c66685e5071a19ac62b41378182004c6088039088604dc0608013182208c42f2863f19a22b5c36b84b515b6203c4088ea30eee135c795906c826f424465d40c181820d5c0d380971f8240e484082bd069d030615e85f100260d5c09b836b190e420466e8cd90a9a050c776847d0fe637e47a480c086d7069c1ab82bd012e0dac65e4137857a069c09b80ab1a6904de1ab9081057a04dc0d382bd06ae025c055836b1a750d5e1ab82bd857a12dc84080d6896f004c15e8c8486d717947c490390abd0af629b836b057a420425b863f152d14de15e90810be2002c0d380970a9614dc1af454b86d6069c25b82bd0a96171c04b8fc1207231547c88cc08b8f025c2af8cbe8a97420404b84d30c7e157c6614537808a172a1b5c2bd2102069c055836a857b14dc02081a70b8e038c25b801318ae17dc2a582bd199917de02085f10016333c221863f19a208e48488ccc8b8f02ac0d344b7834e004c25b85c70bee420409d82ef19ce2db464e45f782760bbc66645c78bca14dc84085c706bd14de009863f19a23e8465d44b7834e02ac071908106d5124e5b68c68818314dc3f988190f1e010481484b709721534875810301820ae491440c19f7247d42e980c109261a943518fef1035171e04c80631072171c7c445cb88224d7c3db45c7a2ce10449af8fe48b37040c25745438052150a2afc5e51a42459c2af8f888a03050489342bd82724a7a15bc1031d75069e05c82b7057a069c8408137190d069e0d38cbd056f0af42809081056d14060d382bd21020d7c06b8673008218fc8b48ce689f318fc65942bd8026332c15e80130a46190466b419f8026067a15ec2bd06ad137613a860886af004c66542bd8026069c6208cbb199a4b9464241a79f42069c15e841100c63484202859d08fe145c1ab43b184ea41c215ec1a71f42004c1d88d8f0a460af21d8cfa10a46190431f8da0834f069c1c9c41100c634848b384050ae63fa21b8c59d06af384c95f824b05ae127a0d3c013034e332a15ec63d1b29069e0098fa1033f18fc66841219932315c65580c30241059e1b88c1882a345fc3438735161104860908150829b09cc8c04149876a38c2049c57b012504ee26284348127053426284dd0c01004e04985e500260e4c04b85170171024e03a813b18e2336c009809318b2131421a8fb31885024e03a8013027631c466d8b8b012605840618eb9026a059c6e68c430f4611bc0cf413b80ea336c03a8149002601d45c580930bca02ac621813b18b2053429181a719c60af4656850122e5) (ReplayFast.packedGroup 6 0x17947b882a881e7013c1698b5901e62cc42db40f3819620ac3908446818304540e1802d022a02ac0c7804f008603142ba8b590182265c0e8804f00c6115c2f281370f9e0424097824101160ddc88e840503d2119c0798e8b126e443c2658325025904be02780430bca06fc1b5919b025e2cc42e34137809e010c2ba8b590bca17c42ff81371662167c19c854b06090306027802d008603142ba8b590182074609b8158818300b408a80ab00c6013c06282b502121f3c060808b06ee101428e8e8a8213026459888b5054a22fa060c04f222615dc242806308ae010c2ba8b590bca023c0df8203039e00a41ff80c10dda04240e8832d16620d046568cb1187a0d4c8df8d5e818317948cd812f08d6167c06042b5805a013c02180c50aea2d642f285ff026e13e208ac02d00c6115c0278043018a15d42f280b9012e0f742dc82b5223a10140f48ab50a5e013c5ac81dd0dda045488742b58a5e00b402780b907ba025c062857516b2179415a81090a510ad601680c50172013c2ba81dd0d6a0b5c068919b0abd0346021857516b207b409b80d083d3018c22b8043011e10140f480f923b108ee76a8c5883bb0d8c3b2413780c6115c04c8f21026d074e35a876481a3025c03480d10869070642a8430805b03140278b590bca42bc3e78575005a04dc0ac41bf8032470a060cb15221d00b605e81c7009e031406080bd016e1f3c0168b310aee10a453782a5148d00b604b85e5215e15d45ac8f7102de465c0d49117025621540b48019005a06fc34181f71c7608343b2817f0a0a28b41538a44837f080c1888309041a1d940bf8505063632e2060c5e5009e2d640628575215e17c42bb8873026e07fc0f680b7012e01a40198937018104de04c813683573b74656417f83a632e20b4c0d50d9e0c949b68e20829308f493040f3874a380a062c0f3018a36e4027906702d2010c043808923c605245988e8102fe07040df417f818a05a4043804f20ce36e402191e302922cc407980891d020f240df4169a0ce179485780f3018a36e40278b59017a02dc2a281c10356025c4028859050e382c2e58b310a9210a41da838e828f051c65940f3818a013c5ac85e5215e419c37c86ed130a03cc0218063010e02248f18209223a10143348029022903ce0e180bc818b24f40b49067009e05fc0628241011603cc05c81dd071a0f120eec1dd0882074c3208edc828f051c67341dd809e010c88e80630bca180c02784051c46077470a893703e639243378d5d1179077602781e7080a0264201840081e7018c0458405223a013c120823b0bca0f742dc8dc522ca03cc25b40c5a0ce05a40bf8e23009e17942f880bd016e43d43ef8e0900d220140ee8b31018a4dac1d1835106060d5a0eed0f5100a465c2658526837f0d0c53e8a810b6633ea0bfc16920ce013c5ac85e50df21bb40bf804300c609040459185223a10140e88b31126e077405c875d0bca1bb4027804301aa018c202823b0df21cec8578b5911863c840f9866909320f041a081be83bb090485783dd0b7219a424c8dc483a3026479085e282ff419c39d85e502d2013c5ac85f1017a02dc87a87df00d220140bf8b31018a4dac1d1835106060c241a08311085206fe5308a4714fa4dfc54040c5812e03140f9417f8bc605bc15a812882d3419c0b4915b02d2419c28585e502fe461471882d505a61b0c30f828b015614ba0bfc04f0a16018c021808f20ce4c5c0a48b3101fe05a467d85e50c86082401481d121ce06fc0bf80ab039e0ffc0e38441075e0b020bfd0af079202e418a85b902fe11741764169a0ce142c37c8169230a0b5416981dd01560a2c1ac903283bb013c28580630086023c833931702d2179485786f916b21bb433480b9012e0774831855e83bb179400e846921cd05a6027850b262e179483386f916b2010c0a48f63041200a40ce875d166203fc1dd847b198505265ac80990bc6052404c85e50c863e9448483b501aa04a41d281dd02d2187a2f1c5e5215e1be43768f7101aa48ea285c0b7012e02f483383b50a1619f43ae870e8a17025c1da85e521ce013c5ac90af0b7220142e58b3101fe142c2f1838f0851178e37c842916f637d47b0450b812e0ed42f290e71662013c03490af16b217c47bd84050746119426886690a161be467d8a830e862a022e5c16f232e04a426686c7056a24cc3214297926e00ca14ac29714aa0a5451a42c193ba29cc53a4297852e29643a58a5a855306cc096852710aa0aa2097c12b025e242473082c08b8f167c19c84408b730e948e045b7851616ae2d5829f053a28d22d5ca2f054e295227ccb310b3e0ce427c459f90aa454470844f989f232b22afc5e50a523ac439280a70551031606284348ab3294c5218a510fd229122a8cb0f19f5152e3208cac8747002c7918bb7195a1dc45fa433987462974533833914bd152651b82a714dd151605b81ab238114de4ed9251149114164db8cb8896f1174293447d82f64b2222bc69f232111062208cac888f136c7b4876488870e948579203064a0352218d36d0516187a216c45f08150eee07f8cdd19de204c67343518fbe0d44128438d877648641ce9032860b32e4182838c874b0ea41d2861e86a337141a84305860a33b21c6c3a314ca297c53387e914b90e267b8812a86a70d4c409847d1a3d0dae01a8e3f076a))) (q (q (ReplayFast.packedGroup 6 0x4bc02780270be2004c0f88029005a179400e80d510c2025c85784bd096202ac1548403033a19f42118b371ce203440ac834319ad0356144844a803b00740ee8761055100b60978123009d00760978029004e17c400981f10bca42bc25e801d015614a200ec0270be2004c0f882a903ba1be409785e5005242bc02788610dda19a42b584751dce025c25e84b1003a24b4016843508d203ea016c02d017a24b4114886101aa090c102817700ca02a42118dbf0b9903564968f7d1dae48847ae829b147d00760ee80270be2004c0f882a90df204bc2f28029215e013c43086ed0cd215ac23a80d51dce025c25e84b10c8e40cc10a843508d2119400e80fb839a025c102806503e5007604b86ad0b8232ac9b78065003a02f405380fb036a0a6c1014215825e013c01385f1002607c4014856b03ba11d401685e505521bb406a8097215e12f425880bd084632ac56e8ad9037a0cdc52341dd805204bc2f280270be2004c0f890af097a149a014c12f0bca0774014804f026e1c940918e3883bb00a415485e503ba1d5409b41dd855200a42f28137073a41ba0e6c423166d0706902859e811b169c046416d860e0bda0b4c4bf085503ce4cb80f2824715ac2e4410f8d3e043a08ec7450239032626380c8819f00f406741218a720852030c061042d042e5ec911e821310445a8409385d20a52014c12f00523e8405b4029809e04bc2b585f10026009c0f885e5016e0914828802908f215ec30086f301260f947d780d51956335c64c8c57075e0c644b140938026009c027812f016e00a42f2856b048a414443085f103e2042404980b8821315ec0904029805208ec0098027009e04bc05b856b005211d4122905110c217c40f881690e42215408486f90cd2048496f8f7102450426027812f016e15ac014847502d221543908727048a04242e7859520a221842f88013004e07c482581dd0216048496f816d05da121418a82bf038105a60098027025e013c2b580b7048a0424014847520a221842f881f10bca1d9426d84470df214a406a81690242032c0b8920282d31794218412381960732084c12f009e15ac05b8245005211d482888610be2004c01381f10bca1aa408485c10c8e1c9c39087510cd2412c30e828b05ce128c0b44109805204bc35486ad009e15ac05b824508ea414443085f10026009c0f885d10b2a048c1718727094604243768669056a3dc40b442b58026009c027812f0ad600a423a8121805a04820b4c683090a190c2354123848a010c77f810b017104262f2812f009e15ac0148475016e1ab40b4904b0d52004c013802d048a414443085f103e210c436a8669021204860918caa8213032c2214029809e04bc2b580b7048a010c2f282b50a4e0aa408486c31c62082401483fc8213393c00980270bca10c417184a10212132c09042b5825e013c2b580b7048a004c013827304363be41bc9063220e32ec666921d18ad0aa6027812f0ad6419a090c12119990a56172828b061d090604c8f7106e50706877866882d307042cf82e302d103260648fd0847b0864310423b8a3a02e211cd21f14f904be0098027025d080e5358a61066629ba097c12f19a107e6327865d0e1d07de16c82e904a107c60058bee83df2cc411c41e98b8a190a0c6c1590671038e0718d3e825f18fc6654123999e3264620812318ad0346666813d18ad00b665582651931009e02785f1004e00b443985930c8e1b0c2f28e4d215e15ac5ac80d1078e1c9410285cf1f4619f486e933f0cd103462f285931c9a0d24323402d804e1794027856b0c01009e016802707ca025c05c802d0a2e009e02780d1008600b417a85f1004e0b7c16d82dd00160f747908bf7176e2ec4986818d051625ba013c027005a013c09781e908de02e20f4c0d100c6115c027802d16b217941e4857b0aea38d42aa412f838e009e0f48097017203440318457005a07bc381804f16b21bcc334812f03d20bd470a86fd087600a401380970bca3d2c22081f70c0613b427481c308d607e40f8808b0cde33ec72483af12960cf44b141f980c6010c104808f230a0ffc0e7c2d5039d07de016804f01a2010c37e844105ea3854381843b004e025c03185e50bfe13b427481c3068211ac0fb81f9011e0ffc0e741ef805a03440f7804f08f2262c0fe85e5025e0bd40f4859f1ec6080c4a380550c7e08ea101ccad196246fc65441ef8bca1804027857503d204bc01682f50bca1abc83881fd0b3e260465c89471aba18fc69541e981a2018c22b804f005a2d642f28ef121ce074626184c1221e180209bc707086103462f8887303a200b42f2813701a21c0c30040d1809e00b45ac80d0826f0b9409b41d1809e15d40168b5903a20b9416d80d19c6a03420e8c04f0aea00b45ac85f1026e03444398e34826f17941749199051642fa097c04f07ee00b6016804f04e62fc42a881158c7a190466e4109874a1cbc28840f39c4e381400d40d1886a02da062c27320e103068a38c64805b03040e380c10bca1c1c02780c50aea38ec016804316b208f41e180b901a20b441208203057a14a2060c02d018a030408a804f008615d45ac81d10156063c02781f700c6010c913808f0aea0b1c16982d703fa07e434182af08ae17c408481ef01e604bc59880cd0cbe1c3c195855905160a54282412f80c6115c027857516b2) (ReplayFast.packedGroup 6 0x364a218c00b1a9910ae0058d8e8853002c66544238016321a207c00b197910260058cdc87ff002c5c743f78016310a03ac00b18860f6c609804d08a601d21edc0b10039027e60a804d08a637543b98dcf09f6027a18ac62b18ed0bd64bd8c1884070bd4601820318810bd67f580b7816e3042101c0530c2901d66ea87731b9e01d404f40f190de080a03ac285193500c63148c8e801718c417a83db0062002c07892070c6201d422a8315002633521f4c56b08e90f961228b3681e31154078831487b71154005801d062a004c63d43c798ee124c63340318c62115418a80130062331a1e0c15f1a350c5631d831500150e7653c808913c1036e08180da864b11cc257403180ea00c431d84550016004c8e38cd2856b018c20882b5008a0cd218dc17d1f890c2e00e8faa85eb002c22a81f081d33bfc29e80e8858f0d84098420788ee166a097d081201900c60188207025d00c600582f500620b1a17ad33323a10bbe3158cd0840f002c7d0804508aa1044031916703ca07c600e80b883cb025c0f291b88063002c1038455003a403405c91672072018c2088045012e00c41c281f106e6126c7ef916b0b2e10f495f893702263ba493f420785de081c097c12f00150bbe10382c780ea18c431d8da2840f19c41c9800b8c76002a0f4c0371d9a01ea0f2c385052e37f493f400b83ca01d40058cd283cb1154009807500160c9205dc4cb06e502de11b81e48017115405b800b017607a40348e95238907a600591cc82eb16146dd85a10412081c16a868f04e60b1a005c00b08aa03c6009831a801703c405d800b2526103c872845f08aa004c05e919902e903c604b80bb08aa004c03491990016488c177804701e215dc7b0830b06ae21bc846840b092a2de40f48909051a45ec1cc845500261904223886685df02ec22a92230c620bbc009863f19f2103c1c290e5044a0cf4969828c85df11541ce40bb8176331422a8013017614220f2c0371bd102ee31d81e518360bd40f28455017618ec0f2845501c20bbc8df8d1485df079422a83df05de145c22d42ef88aa038401d82ef08aa0384320851d1a2d07960f284550026183a0f2c63103ca115405e8455002619042f041e588aa004c3188ceb078218c422a801303c90f063188455002633ac01d84550026190468090910a3a11121ddd11518310ebe1b984c10912193c3458f6e874b04cc8fd43a396ae4a32177d1891a2907961778c7a81e346640348e9b008e025c7b0848b208e0f6c7c491b525e60b5c17180f103c90e7628b80bc842b3a541f4840f002a007c34f83ef17f608521c7c15f1a050e3615c89f88707390c1bcc49109bd0dde17391da86d728943088a0a856b1a7c15a4363a6be3e6a1afc4f108ae38d21abd0f51d810d4e169830686a33a2c24f84cd02550cb6368832c866f15cc19b433d881e4a4c2b48b790bad009e19486d1004d0cde7ce8254866746cc4178e6c84270c5c109432388ee28720dfd3472112032c0df8f7d06464a22196c6d306e50bb6096812b0642031c176432b848a3df2187c0330cc60752138c0a101ab09fc1418ca4815709c4599401d803a190400e80d50156190400e40ab99be18e400ec0ab061e007400986311a01007628e801c864b18c466a430f81560c3c18ac0752392334a187c63b01550a5e2029121052d0bb68ec8f7c8157007428e8ce2803b05c400e80ab1f420c3c18a82ed07250c6e3188644862b05c400e830f025e02aa187c0ab02e200746708fa10c563372176c52310cd04be7d0863f00ea18c46cf40ab82e20074055850902e20074055831b237e02ae187817119c6148c00e8cdb0156336465e84b519c2113c1e78c43007e0bb4665812f0086070c17b412f825e321a187c30f06be0c3c0b8801d062a0c6e3188cf2862b46fc187c17119ba00743158ce0860f0e041c1827305910c160008f92856b1a7420441dd848a17420b8c17103ba331431d8171197a077615a91bf03b90ad615a8cde85ef09149a242b59e7e47cc07081dd18860ad47a28cca85eb342485942ed88e63d1c43442bd809a014215ad08123f105c615e82b502e201d466942bf820a040c61142bd857e0af48408171056a473215fc1710c620af415a80b7081e445467e42bd82e2471415ac63b02e106e6325865882cf4af40b341718372337a016c171064200b20dcc1b923e50aa608384ae847701342c641018072050c0808f49105a20a43da878d1d2106e60dc840f047618a46709115016d06e611d81dd0372304a14ac5cd1732175a0c5c18b01d508ee20e8e510c5208ec8408ce08477321c6658295015608ea14dd13522e10a566658c870c5233845c78b8b0476011420e84d90a5108ee6218dc9193508a603e8838824b42f4092808e842f018c709893706ee4afa10ac40f0b2648541f44203879a043a0eec1dd19e105d624f82d705c605d40f2d0011f95036e0f280da83e3107402291030aba4ccc89241dd8c76336a0e8c5730c0107360a18cea836b33ac09e8c6281ab18bc06a4193a4963c5a0bbd2dd0e621b341b940fb8c5e03ea097c4d5193503ee32080d580263382068c5e70b49013e0a59086805b052c096402988720742013c1931c2202641b940138be217940278027025e004c43081f10052025c00e802d0a660aa2016c12f0052009c2f8801303e2179485784bd0a5e)) (q (ReplayFast.packedGroup 6 0x47d409a848f0922496c62b45a59dc231721a8c60506a2169c840851f007e11ec2d283e30fda373c2d48cce8b4b3ecc66986390bb50d46302835119e2167e31a8cee815701ac28f814f015609ec27783c909d62b7a1a8c47b007e0f7c04d829b026601ac2cf8fb30b4901ae20a925b00d63a2c7f883508c0b181484085f68c0b116c7a284288bef13e431a84088beb3ecc66a40d9809a03622f1c4132669176e66b908119f5081e41e8fed040d172e7de901e850711dc0a18103230e3c6c80240938c26024c732425f813e02ea0cdc0190ab9027e4378fe680eb134c0ad819b06ca45ba018c09b04be01d4269825f013e182c04d8031051e176c2e58283096229a424290a515f6107c18a45e18f86208a2edc09f04be17563148c7884bf097c04d80b484bf097c1ef84d3090a11cc141860b01360a3c04f80b908b22bea12fc09b04be02d22bdc6e90141097e2ea825f06fe3304298c5190c5e33221bfc4770286040c84982ef80020a6a12fc09f0136175412f85c5016a134c2e58a69072615ec1778feb06fd0a6e081914884bf17542e5861322ba1a2c04d80b509a6121c22f925b04be14643148cd319fe214c08181431f7643f212fc09b016a0a6c12f90130f0a3a940a192ca853717542e5860b01ca169c314897b0a62334c248829a87ab011492d83d501e1175604f8faa85274774149845385c639f214dc45302ca0a6c80945d3851e28322e7c09b0165172e04d809f0165171e22c8a1c8abb106499783ef0aba15b40dc848708c6480a2decf7121cd15c6206935f07da0fc482384e1002e439a078c40d21e203c41f84555899a133c887906289fb144428c8ff48907050c081803f08e63c3c850848d0fe61b6437088190312174a1c6cc5d0a32319205bce5b0906155204fc4fd031e026c05b809f09a6182c8528485051e0a0c08281c31419027e04f85710c5e0e322b8c0b1013d13f60c7809b00e90ad673c82b489f7112481544d59cf215c224ac40d09f90cd621c92a2809f133402742f58132397c09a8c5d012e059461a420389022bd203bc44900ed06ae0238334816f00c404f80b71ef6103472d8a6904060bd205bce5b016a134c30581ab092a155466880b1016d06ae72d81aa892b396c30580b1090602dc66844839cb612520d5c0b103563fac67b41ab92f6189460c409f803a25ec25b400fa13620944148fdb0f1a003c06e40318b7a00c405a8c67013e31b463a84b5079e114c26a8c68813f00c4241809f0b8a31e204fc031013e16f424180b518ce13ec603804d18d2114c0d544fb98ea12d422980910c163e840728c7918de176c1e8880b0f8613ea2dec031013e14642a444fb9e2231a2241c3150063027c018848308a602d42e380b109f60f3c90085bd182d171e6419201016230222e0ce590c0513ee9a68c0e8063027c2418031016213ea19ec5971e9e0cf416b824889f714949a6834f8c5e307a018c0b508a6322c25a80b118123c4c3c187850ffa20d47218c85081a13ec0188def002a1494202926f069d13ee3158c8c8907146c04f438d8a4a307a1bccc1919de33440f4ce4308ee04141bc409f8962108c00e809e834b1a7416c82e90d3209242ea40c3818607a2077c103071902d603a818f016a117462284530906170427d85cb1cb615ac65f81a5182a010c20f82450bae171c28c8ce520261e0c3fe8869199a4d1492d80ef0625172e05a85c98c56339a0d2c04d034a3b8a2e0c0b50b811256023802f081a43c424a92b11ddd120e05a8c4500ea32242e48ce52026120c3c045c988ba14642e3c62f19d917167d080b28b8318a4674454b8c7233b227ec407252a0054878428589fa33920d5c2851bce3c4205ac075031e02d42a581ab016516e63f987f70f1e1df47fc4555881a3bbc023802f21e2159422f849f06770b9c2d090aa863b335c7e98cf485ef32647d98c9e81db08340768cb8835715540c7833b083e06ac2b58245063a0bdc305828f050616de55382a715ed0bde28f83c883570cec0d5911f0b22010c17b925b031e182c14185131b6e197c260828f0bde0dcc04c8f0b0b8106ae19d8e5b0a2616e41418dd303561e048de8cc086770cec021818f0c1616dc92d911f0b0a0a3c289840101323c2c14185c191ba15660b285588b6f144c2db82ee8b7318a466945b79fd606ac67745a58c6a334a2cfccd119de47dc661459b8c5630622bdcc8d1fd632122afc41924f515660af8c5c8a9702d403a854b0aab147c3178c4e8a97144c28f854b0aaa404c3c087bb0d2e18bc65345558c5e33d22a5c62f19250cee3158c4884bf33bc3128cf0816b02d403a42598d2e122a06ccf09081d00360a0847b0fea1fcc3b6878f1f72036400682590676097a04fd34d096d01d603a8c45013e01d463980b108b901d603a84b10a3e15263178c7c87ab144c07240758a4201d20d5c3d510a5002e00581aa87f7002c1fd454580164c42299c00b1b59149e0058cac8a17002c5c545098016338227cc00b19bd137e0058d4689b3002c5dd44c780162ef225bc00b182512c60058c708927002c62c448b8016326a23cc00b19c511d60058daa88df002c61844678016351222ec00b19b1116e0058cda88af002c6a04455801636a2227c00b1a51112e0058d18888f002c693444580163492221c00b1b4d11060058d42887b002c6d7443b8016) (ReplayFast.packedGroup 6 0x16641e484ef02120dcc21b83af1ede13040148f991b6e283a084c8bf05ea238206ac09b00d6061403080130bca17c4198870922760354084841f036e13941b2836f06ea0dcc4cf88e512ce25cc4a7867702be058c1d9886a836f0184009809b01aa042420f851f0bca1c24300806b030a42bc0da90c502cb05941b941b5855e0ac416882db0c460e020b2c8c305ea2392084c5e5227609cc00987090c0245fc58486870a3e1cd2072c735066a0b8471240d58bca44ec13980130e121804840925b082a447c2ce851f0b3216043289079093e44bc81940c786022002035c5cf00c201ac0638099006203540d68a69017617645d48ba71922329408482ad19a9035603580c70062142467980e50be901ae063806b006230744c98cc680d7031c0188cc7018e01ac11d8031018e01ac10b81cd020606b4265848519d6035466a82070b963864247815d017e13f409840d5820600c404d925b051e126c28c80d51a02295c50683b3036e021c114406b80d6031c0d68513006233cc22881650136040c0a085011f7e1e943d180090f16373c7dc857a80d7031c0d68513018e06b4018809b196e06e40a7806a835b00c42844199a1da074424340c78b9e01842f2809906e6131426684b308060184009809d00fa0dfc0a18f35198102768ae86130ae6121a03ec48500c2004c04d8103214a0a1420a835080c3026c059807d00c200c404e8cfd19d6062c65b409d9f56144c03e8fab00c200c45d38cb719e6040c0a083ad235a02747df87a519aa00243c583d51f72331a03ec199018e018401881b502aa3eac04d8103016601f408c81830836277a0c1c485042e278208cc1b502aa02cc0c1811922ba184c20d868b079a05a4243845f0a22146422987328233121410b839c80fb026c0308031036a055408180b3030a084c4eb85cb011201f4043829304e210144678118818f031c14d81991f560184018809b035a02cc17781cd0206121410b89e106de27fc14c85d2835b01840cc80c705363eac04d80b30132097c08180310136121410b8a15053e174a063c29b00c2044404c81991f56097c0308fab03320a6c088809b0526031c24280870062085c11483b30a3200c468040c7835a4984063834a85df026412fc25f0c250a6e0188061033207340818fab013608ec05980e504e2015c7df8cf284e300c46cd837f1b3108ee01881cd020600c410b823b05de3efa11dc03119e508a6557829d15f1085e23b847b1af9046608c816519e506e601885f519e506660cc83b31f56018401881b8834300c40f0810318c64a2c67941998342018401881e10206318c0af81990f4a1e8c3cb8dcf085e09c2109c15f02ca34c20f0c13518c506867d58061006206841d981b98a3e34020d0c14f1f56026c08180b30a263eac0308031013633cc0b281a10f46373c80f806b19a9062e0a2810308ee078208dcfb3195502e66078cc10476325a055c0ab0ab2406c6608ba1197502ae62e8fb318ad024e133848a810b10ac119843080c302ac0498061010a040c05c809b19d23314059814322ba184c3458519090e117c92d811b025f43f467f411b8f46373c33c8cd2815713e4049cfab01260184042809b0166040c8ae86130d1611b40dc886f0a32121c333846308be496c2a5814301560a6c65340ab82063aec0a1863919ae31942e5821310ad024e05c8fab00c218e428c8cc880c302140308ce906fe33c2030c5cf010a040c05c809b1f56024c8ae86130d16121c230846308be02ac03092fd02aa06142ac89d680c3496c20d810301360264030811b05ee09fc505411b9cc20efc09840ab817202147d580930c264574345848708be496c23191dd01564bf40aa82f7008a106c309915d04ce046c0978e5b00fa150c13c88b5006504be89b8e2519de021c2d8411b820605941bf85cb199902ae04d818b23ba184c8ae868b090e117c92d846108c6199c43781b9071204c40ad831706ca0efc17b826704fe215c5468165199d024e660837f197d02162e78fab0a263eac08d81030172026c66286130836147c055896d010a0614669812f1ca209e4891809319e104be73482fc810b026c04240ab8c2611b48ae809b24b604bc0558e13042e06141c78884812705942488a90810b184c04c80850125046e7d581030172026c08d90810a26107c1ef8e51224609e449089fd0452024a08dcfab0a263eac08180b901360ef41ef915d0c26106c345847f0a3e1abc2d4818502360bf67d98cf50ab23b9454a411b81363eac05c8103077a0f7c8ae841b0c2611fc2d481850a3e011417e857d0236199424186570bb60f0447245db9cca184a241c26704f21c644908e6485fb026c0c2847f0206159424186550cc2080c44b82fd11ca47740438d2d0b4624022d4c099098a3e242f6857d09063ecc5ca8b970af1120e5c28b870af10f7e65d8fb319810ef688f925b082a1a742cc8e4b077a184c1018e13112d0ef628f8d8883c30eb490940b9813602cc05c81e12102169c23d810307be121404d83bd08ba13e421484831b92122a1dec41f06a328748ee8087156e0a741538afb077a2c4214dc3b30db2209a0f0c0b903c217dc14d8ce719ee428436c8afc853718d467481e30a3233fa0f0c29b0c6a0784674429b99ce402467740b98536026c28980b88537026c059860506a200fc23d85a50536)))) (q (q (q (ReplayFast.packedGroup 6 0x440558012836f149400941ad8b320cd20b9c00100221484009402d82e6445c0168205037d004607e80110a360002048c01901e23f52014c49308ba0fec0484011802233c401481b7035a013400881b90342396c6698471191d06e60db8011000214941058cf6836f004427c41ad802206b400080b1183506b6008830b08dd03f600083db1ead004600080fd0a4a004431c8cf48023000407e8029002202c40d085251cb6430c31c8cd7183e324c2c488688343164c24a40118022167a0afc639183d00460af80fd000202c40ce8639096a0134228801100021494653419d8c6a30620afc0fd00021494290854a824339a44cb910081fb000422d801d096e013407e845d0b1a122a07ec001003a12dc285845b00520484000852301f9048610a9065085103f623c86330811036609285eb0405030e13c8076817318e46644029800200a428d80c301b232fc6628029015602e206cc0290a420002061c9930185033e59885aa8187033c0618c1a819f0f3c01480010186302c31385dd0fda148460a87690a36305a061c029015702c4000402981b20c2c25b4001806200040148c7a812311dc048407795ce27f42548ae88003173c0008fab008a00a403b8def18ee04847d5800100ee17948ae809b00520e4c53487190c2617942368b7118d231bc633825507a2015c7aa8f950466314497e87830f1200f40678fb4814318d463c4091820a030a036c59300da450a031c105184900060148c6d012200042f28029013631a463b827f016600a40908c7308e63eac20f908118de113402b8f951ba61fb43c18f0f07c21ff402085470576319c2c381dc800304840148c7308e600043e68c06800300a4048800118de3d140558c748003169c01483c718d23eac2f290af000214640af4001a4b6123c20a8063008609fc014812118e611cc5b88c751d1611440ce91111f3e02840008c511cbe1fac873803301fa15540f381eb03da2b020cec02902422f946394091813602cc03bcfab024200a40488c7318d231e42ee863518ee4204637805700ee31d428c863918f9061604c85550351060e233863508810486018802918f6026c05980290242060c7d09333210231e4633836d18dd060e090802909622dcc5b88c7722ba106c309868b0a3e11fc7348c7d1d6e1a94092818313362d3a0c1c02916e22dcc04d818518ea07144768e64824b02642628372824300a40908c511f560494014818318ed02ae055815e830700a47d5851f02bf18f463e41258a2642040148c75255e31ba090cfab024a144c8408120824b131404c83730bca00a4092415795ba0a7c567412598f218d463b4121805231bc6368f4518e9046e04e8156818b23f4151891c813b17946f5837b0c0101ae2f28165018a0542014c06b013a05540148fab0a26068208cc45913bd0276014806b0236173c7d5809d005201ac018841b0a260784014806b0062026c0c28213144d0276014806b035a027428992fd0062026c08181190206060a08dc03118c60adc675409d80d600a40d0407f88c2066203ec4590bad018634285390b0100a6030806b013600a40aa92fd00fa171403f80b30026179404e841b11861d0203fc09b00d6061403e802925fa0554030807f0222156408189d680ff004c2f28393013a01148ae841b14d2184c32f8b090d0e1184706834906e641c413a832f003e04941c0407d81360184014806b02aa4bf403e80ab023601fc05940d7867232e203fc0130bca107c840807f01ae18047408ddb0cfa0b4412385d10b1e067400f8017011d035e2f280838ace38a40e786b280ff004c20f85e5215e230c1b985530e820ff427f861b0b1e04840af8deb0bae09dc041807f048a44ac16083d701ae13ba0afc5e5215e38fc2ff8e59026e482a090c5e5215e180472c82df05a20b6c0da8113078a13bc160411b8b9e0184014806b02aa4bf403e809b01564d2408d8deb0242121400985e508b209dc461837307fa13fc281903326da186c92d85a303f209cc1458e6305c60b4c11c811304ae0b040af83b31a650486030809b00d601f401492fd02aa179430080b30237004c2f2845911860dcc1fe84ff0c36496c09040ab8a32004a03ec0290a56026c0598061036e1bb4055807d013601ac0c28029090a4bf40aa8013083e42043ae87610ea640cc7a0811b0372175c122912b0ab2095a0dcc56b0bfe3e641a0411b823632c20dbc0610bca180403e80ab0ad60ec2055c06b0052121497e815500c2179405581b703721bb400985e525b21344232925b0ea64b320dbc09b00d6061497e8155022215643ae82568157026c035802900c2004c2f290710c0207440ff856303da06dc05580b2836f01ac24292fd02aa06da055c37301562c24343872109a211a4019834d044e0e42055d25b0802447a03ec09b00c217945f886ff04e618040e880b30052420403e806b015507460358029090a4bf40aa80610bca0df40dcc373036f4294463416596121a1c83740298052173a084c413245500a603085e5002601ac04d80290836184c28984eb09c206140b240d58c26106c1b8925a80530184009851300c21794035809b030a03540a9802902c60f24277810906e606dc21b907116de18020dbc4c30bca0394271860081cb039458441638a3e004a014c153013606142f28013215e496c88f8e4b0a3e) (ReplayFast.packedGroup 6 0x56c23b8103016e1214060cfa100f902de4f0814914e1026e14080aa801711740058082805b18a42844029812e088a005c00b0136142400e84b704e602dc2078f6110de0f347bd804707fe142c014816f02960304214842720ca116c265802c8183011c7b0857704e601a4953885906ae423421691088053124c0149321046e1e3c2048779254e37540298428816f00dc23b8105206a1fb43f987f70f1e1df499084930916492c22d914b219e3e5a04dc01d096e14242118231020a122c3dc86968017002c041c50900df18a427c400b8a4e0074037850908ba12dc005810508ee00dc041848b0bbe0a04132809b0852014c98f80ab8f161eec80580dc8137011c28492a700f9020e00e84b708ba11dc0828ffd081d01f6315840880df1424211801d096e149c24581cb04d200e4118869705723e1202ac41d1d1d01362b5832a806b179485782548063046c07f401f9812067c60c40119bde005472d84190abe3e8420384050a42146c19e40018002134c01a804d003e03f4008803100aa324405b8ca5137e335202ac0310022015401a400181fa004400080310a4233aa02ac76b194900d607e8001002200c40588c1c803f00440188cc70062004428480010162264c60e40118022007c01a80010026179429292e3002f37bc56b801700a9013e38484e71ec209d200fc01f006a0044009800100aa005c6f780cf1ef60fc405881c70bfe093402740558026149428d85210bca3e241da807d038e06f402a806100fe0fb2030c5e50ad2018202ac3350bca004c857859900aa01fc88040558ae617fc71f920b1ee23f8c76984652661007e01a80110026179430085610ae615dc56b90710be200040c785210a361494037801704ea033c98181c7037a070c0da801f00aa2c2200fc017003e03c4202406f8022179400990af006a0004290851b0a4a3e243008ad700c2071c0de840d0c0215dc03f90f1002a10147258465093e3f8c16b86cd0da6387c1c080d680c32c2434380d2809f031402782a511e1015e17d813680ab1f4c4b68915114e224c44787e91155013e15380c4806b004400980010a3600442f2809b015600d4027805500ae08fc300405780261794084808280ab1794819864726da16ec30091931bb5013e0008011002600d405880ab00ae134c0c7809b009e033c0e381bd036601542e68619090a429457d829f162101563e980130bca042485785f10ad6159c2ad804900aa01842ff906f06b20b4c93440618fa60184775806f05a63dc41838b3080c30dcc09689810181015602a86190b7e16aa02ac7d3066a39341b9906f11ae22f446987e9117d013e00885e5013604dc00081bd0156004400985e5006a0424027860100ae134c04d800120664db40308e4f093a37ac24280cf038606cc02a40cf802201f622c801280ab01540bf810d0e8e1d0c58940558022179402a825680c3004c058812305164b4c03e404f806a004405580130bca042402b84d3000215ac0d981bd0386013c13a90711c9e38fc24e86c7076a1b2409681ee809f004401a8001037a071c2b3856b0bca4db4819809b009e0edc14540559506399c53d834309ea3672027c5ff077e0d4c14540358156015c2698011002617940009349006a013c6f5860100c241bc17082d31c9a168c0fc827304960152030c0110026179402b84d301564d2401a804f0c0237ac000809b20664db496681f904e6398c02ac0b1084a02341bc404f8bca05440358b090d0e05940eb80d320e207f40fa8158806b00040de80110bca004c01a80ab00aa18048378e4d0b32000405890f505b61b0c6f587d32692015c26990af08b22aec0db8c19028e01341398705191a19a4027805125f1015601a80010022004c05880ab2692015c2f290af00aa41c436b906f05b6393487a83a700c206140de854709a611640c692f911ea00fc23983e706e61fcc259905280ab004402b84d3015600d4000801301623bcc9a480cf037a0152067c5ff0bca4c04383917f01a64dc40eb827302b101569a4805504ea17fc2f290af03ae2d642ba81fd02b20dcc06982db074e3dc406740558bfe1f4c139838122fe1a3416482d30e6900d6055817300ae134c02a8e4f002200d46f585e500264db481980010162026c13a828b05c60b4c87a849f230a437422c840480ab05cc0089033006a37ac49485e50026186c2cc936d000202c4055934900ae134c857809b04e6027438286f5049a0a2c16d8669009e116455d8c8d036e4be415e8c18806b05cc00880ab00ae000404d8035037a000201ac5e5002642bc30d80610bfe02c401a8355030a4db4819934900a906de2698485214a29e202ac4d3090a0a2c87a8459031a030497c8473160601520c6d30b00a905ce00885e50c361664055934900ae134c04d907102e6063413a40d7841a05fc06b418d80221794300861b0b32026c02b84d301564d240b985810d1a4db48198001077e04dc0de838082e71794300907126da40cc85781d70aea07f40fa827302b20efc09b828b06e6083416d8f7102fe063465c40ab8022004c292800080af05cc00880130bca00040db80ab037204246668057037e3d543c187fd10d233920dfcd511e1230aa0dcc173015606e46bc8993186506e60088173000206dc31e8cec82b302640ac81c11662235c45e88d3117222c43a48ec68157)) (q (ReplayFast.packedGroup 6 0x7c402e8331063e004c012400d803a11b401f80130a12122c2ef8281020600341f1414988ba03fc0c584f881df060419881d7003a2cd413a826d0662063c15c80ef075a05245694181831e02f200ec1f100aa007400980e1081d00060008b6882ff000461b4173800230d20b6c001187905960008c4082b300046264153800231220a5c0011805051e0008c4e822700045b540f9800230ea07ac001187d03a60008c4a81b7000462340c9800230e2049c00116c9022e00083f680fb00045b3401d8916142400e807c810f3b84249401d83e2021c21185090502177c02a840f01c20074258800b0ad6017c37e90f31ece494c10d82610266149c01f810308f602ac3d2920c80bf017c284408780161424043845b0a2a017a043c26300aa103c34b87bd0f621efc3cc878d03e2038400e84b10c5e11e437e80871d72124a043c1d703e2015420780e1003a12c48b9852709ba151c06d405f8c5e11e2005c00100150156043805f00aa1022044c09309f1021e02f8f61010b18d427c405f808a0fbc042808703e2017c0be80c880bf0004042841d010e002c009912304f21044022808900be0b5407a850701f1017e00081f1010a007402f800b0026448c13c8411008a017404b808b01d103e607c8a0115de12ac57540f981f227fc2548aec81f3129c2528a0481d305440aa8a4b1492129c25289db06262942064c01d0a51021e00080850016011404383f481173f5418784a0810f07c402e80a9050e021402280970a7a00cc579841d08223f54009817103e2007404b8fc508720ff4584405f8002022c0f880850016004c06482792246021c1738045003a435429e805f02a2055429b408b83e2032416b8045011603a420e80f58d6a19fc1fa408b808a380404583f2810f022404380e985d60b9c17182d71cf2011404b80e907e503260008085001603d40f88e7905d6032402283f5087e15e207acf6102e102de3699152810b07c473c809721aa0214175811301ea3a6c7b085651c6a02dc7c48eb7019205c205bc1f102e20bac17382e305ae02da07ac2d703e20b8c17382eb1cf203d405b801d0a5903d60f882e305ce011402e8097002603d4054853d01f205bc0b840f585ce025c29e80f48227021417582e705c6011486a81f11cf2007404b851502e23d8437e85610ae638d427881d501ea03e402f814b02a502de80082cc810b07c402e804521aa34840a380b7003a021429640b785c2025c8d884bf22f606047c485110a763f5425080330cbe14f47b085ee810b021402283ef083a43540a382d3077214540b980b681c712c4214845b1e7a124a05bcd210a2a128c042870122b2051c1dc873b06620b4c170804507de107486a801d02e23d842b9824b0d6a044c071818502ca0562042c1471a4207c400e816d0a2a128c0b8808507561bf41728e7921aa15842b98e3509e20b4c02283ef083a1ad405b829102a50216169804507de107486a816d0a2a07c402e817f259205c42b986b505c23d8412586fd1a42389404283990151021628a819f010a15fa0bfc16d0a2a01141f7841d21aa0b4c1cd8173875205c437e857303a505b60b9817e828f01141f7841d022a05fc28a814702e2348402283ef083a10ac009862b0875051e69084a302fe05b40c68527075a01141f7841d003a11040b88013028d063602283ef083a348486a801d02e2004c7b086fd0422067c3b183c3061210240d98491031906ce5a085ad0b5e2b1a0cfc527033e124458c81b30eae380458f8ab10c1a16bc29941b3963a1d947ad8b0b030a0cfc1618b04833f110c0c6c62b08a9061658d8a1709562c5a0bfc04507de10742a8416d82da05cc00e84790e02456428a818682e701141f7841d022905b602283ef083a34840f8805d012e05b42a0816f1faa00cc10f828d002614540b9863d0c7211d20b9cb29087905460a884b082df025c25f83730a22145430b80cf0e6505b669084a3029700742588d21008a0fbc20e801d0a5a1c048ac814b0112022c0b2c1650206076422d4165888e11142278491020627cc11981710a1e112a0a8c1350925052e02283ef0112022c00e852d0e760cc420e8d2121aa038c33f81710d6a004c16a828d0296040c073c29f054e27aa071c08b003a05440b280e3153a12ac54c40e385f20e2c0ca8b5f01ce136426380e308821f9c167820f045e162c7128ac482cb022c04482a713e505460458089003a05440ac8165054e27c20b2c4a9032a2a6a0acc0e30922115a0a8c4a7094a0a9c4fa414b803a11040a3c62b09bd04b69758eb8821b17c40b84109820600f423b833281ff0004009800a81fb124493c88ea81bb000462240d78d5a175a06ac6630c9e158c8d540cf89921b2c1b940178bca005c2e240bf8a36171205bcfe30e46136a037c16d22c60b1426e404d8a260352007c0990b79002e1fb845d00161424037800f017a3e84012c07d0a11003e25880b708ee033c284840f018a124c01f81030286122c2f8800f02fa132c026840921662db481490a103c612343f984b9004a3b12026c0c5092602fc34b842304e6013477c82c7025502fe0628493007e040c0a187bd0f7e1e343f88ea505e63bb487e80bf0a8e11e4095807521d1003e207848b08b6040c01f800e819f103c7fd84b6818b050c0ed882f204102de04184b1017a149c1d681450a12) (ReplayFast.packedGroup 6 0x2400b81590002048c0b6801101ba04fc25d85e5011615ac30086d7007a03d4058804c8003005c0ac85e50012054c01f80f9008a37ac139816d000205cc0e0831900560dcc15085b511f500ae0228001007e054c015801702b2179404586010d8e00246f5827302da004406e8173027e1c3c3ae852500610006004801702b201142f2811300fa054c01e80f50022037404c840306e6036c0158f7116b200040b2402b802e05642f286010df200aa022c01702b21794004807d0226158c2ba82410012151c00b815901f2004406e803d01ea05cc022907104e605b418c871e808b004406e803d01ea05cc25d85470dae0112026c1b1029500fe045803d01ea004406e804d007e0594000851901b500fe004801702b200fc00880dd007a03d402686ff02da1be42f2807d02262d64007877102e5011609e8690807f179483881f50c0100f60048f7b08b2022a00bc0170c56054a00bc60b0116004406e80091cb603d407c828f08e60a0400b814b048a107c1f285b7265a2bea00bc009011603e400880dd1cb603d403890350fda492c06d851b01650046008851f01150046026808b00221484059401189a602d40ac808b0012396c07a80112102144c0bf816523ee036a008c0b1011500260048165002e054c01e80db0922022c00880f5019208cc01f861308363c14022896d157237fc08f8b2d0b5a2caa01fc01702a6032401e80db001205940a580c71c85005e00880f5007e052c7d080e9002e18a40ac403f807a036c00b81590012059424880c900a616248c74017807e037400b80f8807f004407a808b0012059401e80db0922112403e81130a4205fc832879d029605cc309809901b1005e06481cb012a004407a808b0012059401e80db08920f4403e84d3096a005c074826b0bba200c72287d71016052c41288330f8602c4309804509f60974236815d062e3d242ae8e36807b022c00880f5007a146405f802c807b054c04585190055007600080da802300240b2801d0296014c00880c900f201443b980dd0ff2390c28b80da803b022c05880118192010400880e90a9e37dc3fa91bb01f100460648041001200440ac80b51e1e1fd43b6803c802305fc0b2801101ba00042398f0f01b61fcc2018df9236605ca008c5e502fe04947708172801300240a5801d02fe041c06480090296004407a803f0746054a01fc0c90012004401f801d02fe037407a814b0116104c01c903508e6041c3fb87eb0efa123c771804b0809007601f80dd002203d40648009029600e4045801d0826149428d81c7028e036c25a903508e601449b287f300961b5c40c84052286123c12984ad0d42083200ec0c90022007407a40438c6a03a201fc043007d0136015815280871484045403f801202ca015c63d028d00460048011005500f634b80f88023022c05980110a4a00b60748639028d00ae0458009029603240a98235049a00ac29280b28057054c045840d02422afc0a34009819201f40458009005603d408583930c26496c22f804d07a900ae0648009003b054c119854d007a11ec1f387f50f6a069c07c40098116105488e807d0b26056405a83d501ea11dc0ac803d011602c40bf8103018a050c0b980990012036c28c80bb028e176487e80f90f4a098c04d400982b2064c07c40018126000478c80078922112423984b50fda1fcc3fc8807103237e447583f909f613dc256832509ae001c004805900b60e5435d866d05fe39141e987d90a6a1922006c4b5060a409a001c1391fba000c813400ba01205fa002c18103e20014005800d0a4e063c2848103005a103c070803f003a10a404187a70f7a00ac0a8848b0c561a5c87e840908460fa423c402b8a1607c41ff805d098a053c245862b0d2e102421182450ad6010c139808f029a03ac176401d807e06040f8802d081e0014005805d003a0034293911d21ca385c22f848b0d1e021426280f7015200ac8d24085830207c40708509012e017400685270926076c3c8876d0d2e108c0218ef9052d00fe0c081f1005a103c07080050a160ffc005809700ba00740068527007e108c0428087082e03541398043098a053c09285e90182102c22f81af01ee0bb2060c58502ea20ac0194085830207c4016840f01c20034293803f0846001400587090436108201fc181005a103c00285090016007401f84170852020c3de8258810706040f88103003a11b402e800d0a4e1e3440481db09261314257848f0922116c0be927f234a0e7c0b7403f807e11b4204854d04660f9c3fa87b5034e122a016c181000a142401680c109f100b60168005830200740f8818f002603842a2840f000a0ffc27c8423020609bc041908109aa107443783cd08ba0424249817102d20c6c13c845f021e45dc87690b6810710240098084800b004c27c810d002613e40c081f10916040c04483ff031e038420780450a8a0074236809700ba2fec8d8886f079a1174002849309960c6c0be927f091e117c087827d090e1a3c04185dd04b6404418b81c9235e47641044005803a11b40f8818f23660ccc4168825000a1db46e6900f0ade3cc2041c5e1095d009634592c0801b12dc077833103e2007402e814908460f74021800d01c2103c74d831f004a11fc04b818f07fe05040418bfb1d6e0494071402580ba0ad48b3841103c90036211800d081e))) (q (q (ReplayFast.packedGroup 6 0xfc41f68e6b002a400493f405798f631cc23b8c690502015c02a82630442319a02bc105006e281c4fd89f913fe02ac4fb886f16f2043c3ba8ec1140a280c77a92c513d1012e011804b00ae00042658b2702fa04c40cd803280af00040be8385009621642cb91ca80a30004265804502fa144402b85191fea4672025c00100d201b41c24033800200cc24280ad00c60444001845924b100ce0118531198d008e004800100c601440568513004601cc025817d09960a2402280571faa04c40139277011a04441b083650662016c04183d90bd60a1c30584f3014a116404285a7010e281c4fc89fb141219dc3a6871b05e2047443c8a05054e1f2c5bc89e90556075c00481d50066012484583ec811b041c001408580120004265802307b2014422c80ad00c605f41448073008a015c7ea8131004e044493b836500b6020c02580030a32100c042408ba57a27a2042c085224603cc1068059010f0a945094085951e2b740ca89fc80e700040398459070901ce0008069228601b2025c00102fa132c0258fd5026249dc0288513015a100c031815b06ca015422c8111000604144fe404b8012000401184cb02fa0f642884023800205f4054802124ee0144289806302b600048cf817d0152008493b805b026601440258023002a02b400185190806132c74e8b2700c60c841b281111f9602148918055225a03cc8c6822b020e00dc03987791d4a04bc0d182670766329a042c00100a205f422c919f0152008493b805b02ad01561278c7880a300240008403099605f474e8b2700c60384207805101b20152028c0630806014405e8071000a060a028c0010806018c265831b01c2103c0288b7900ab015405e40518002018c0be8e9f09960c6c20180e1081e21047ea92770262020c028852f0eca0d2c0ad408386d23db2028c0010012018c265817d07b23a7a020d20918dd00d60568000804b04d401a401f841a26040694003800212dc0418c1f0006147c60a40038082301c0a18025182e000c60d8c0b0bba025425b801f022211dc081909b1136014441289571822116431a83bb183901f625a9028808302bc25b401f803e009460b807d182a000c60d8041181e12dc2368083183e02140d085251822301c60580950bba050c02840858006067460d4083800618e460d407d8082303c5a48b4d00123992020c4b70002009460b8003183618d460c85e3015e30448fb8c06803f010400f404f8c9a4992012c063180e001428c8024808318a460e402582be007e0018c1a803b0cb41974003896e001c25b804f00061464012400380060036057800080070094059801d181e10d46038007182e147c5a484b30bca42bc60a84730006301426784cd003e30340a29029001a01046088c0916b2443c0c8401f97e209cc00f4025800e077c60c4007800e104c0009115183a009428c834e804b001c2098001222a30740578c07004a305c607807d0a3e30540c98c0a80fb0d3c60e4045812e0dca021c5e501a1001e6088043182e1244224807d182a00040578c070a56001c2af8111020625b40a189e3250e05745528def003215a472d8ad709ba182421c816b0089001e6088007181d010e03e8001015e301c22c8519183e0ecc021862f1839010e0048001045a30540578c0716922d342f284030e82010c60285c11cb204e413b811b14dd01f65a68b49000212f460e851f069d001e60a8473180e305c2958007001a1bfc0a28c0c80db025c05d853f24fd018e00080af0a3a017c28e80af002613e431c847880b70e5c1ae802680b301c4083806280af025c21c92e9019e1442028c3d1089210ca022c045180e301401ac1610259009600e804500a21034872919926724c6c03480970a3e392c0bb85710ae615842b48dfd006a3d644cb8025067621642fc85fb05aa0b841af818722b20f2c70f832701d9014620690e526724c6c028833d0abd014600e804f8b363072026d10108be127c437833a806b46642b085691bfa0cec2d0865b10b20b8412a8186803b01142f28435215e007401a8069081a450c99c90e5049a119401f84d10c9a127c16b86b525fa05549858c18807f10348728465012e130c21b8e4b26b900d601a8163086a179404b80611bd6013c3004035803a01146038c05182a304460b81391e79007621a84b3006a012c03480a520661c5c608801d182d00d604b803f006a15dc2b4805105ba42ec7258b5d049a4394046403f8276179421a804d0bca18046f5847d0032011c13a8deb013a0d9c8a0803f0251014601a83eb07ad013603f83f4808b02bc0a540438e8235ba003c47316962d1c003800d1e1e05140208c0d0436302201fc0a7206500c600080ad081a43940188047005a00f60d580f08063059c9ad402d881a01a402381e51ddd00ae0388110803b112407e4011a2a60cbc1d080a8801718bc6b34009812e00060458009000203d472d801c8003022c000851901b600ac008800b01b9000600880dd005a03d400080e9028e1b6401590a102fd00b6015817f028e022c0048e5b02a60004074801105060372015c001005a1494045401d82a600040214017876a1cda000c01702b21794045801101ba00f407a800100da05940158403003900ae004801702b2000407c812302da17942b58601002205cc0e0802b02fe046c1d691fd026e015c39283c88057) (ReplayFast.packedGroup 6 0x4454000405380123dba028c17b0001013605480008097019c000404780ca0002022c00906e500fe00481f2807b017400040398146000201bc0a7000100be03480008033006426980230032134c0178017031e14aa017c001007a10640178037070a146439d8019002e00d400181070462134c00885690ada063c2a381110072121c816846108c633c424b912904de050c1c687a713fa01d44ef403d8832005c01a8003020e00640c78111064500e61188cd3199e09bc23b8100806f00442df8419006a000c1188017006a00c60018107031e04444f7402f8002006426980110ad2396c647802f1926146401888410c523242018ce5b006a016c001402f9cb600442b48639191d006600885691cb600646478c890a3e18e46494019800200d40018019005e008c6729065199a21043148cea805f000400b8035000618e401c84190a3e00bc88a8513063900be28f80110ad218e46c64019800200442b48035000633a428f8cff0a2633c48328cd3108218bc67e4017800202bc22c8001003200d400180110a8e005c72d8569222a319c63c8c6f007208c4137805300f21dd43d7903f18d1005e63b80a1000200c401780350006012c00c8b73002215dc02885e5086a319c01f801704c631a2018c035000600bc63a8c77002231bc0298e4310021df431a87c118f215dc633402f801231dc00c8b7116e60044811851918f218cc63e401998f6006463d80110ad2175200cc035000600dc082811116e22dcc63b804b223200c46374017800200442b9840d21ca0e148cc8aa30bf6011427f850d08ca36dc725852b10b22a2c19b8fe3093e27bc57f80b705ae2aac35a855709b606ec51b40158002011c8cc840d21ca0acc01e4011802211b403f4011802a144c0008011002e00640179101010e43dc800885880330004057915d0022005c00c8002802b0004057915d0022005c0018023002a0066082808b1dea1de440c862b213d00560088017081a01340174011800202bc00b915d0832396c99783ed002a0244054815d0022146428f90f7079a21bc8728739052a1d8c00c85d104560444001810500ae1ea41b581cc8033000487b90e50106044400180570006041c02d823101ce27b2008c41907da024c2748009000210641f6932f002a0244054808f22ba02bc72d8019002e05dc0498097090211fc04681110006021400880590c12448a008c2b1002102361748094810b10641f68093090211fc72d915d04f209d456b84eb034a06d47ce4011801200041968011010a023202cc0590792394c9a0807280b32bc402c40978d323e8c421830d05a20b4c0398125208e09e404b84eb20b1025e06f80268127000404780af0a55016602c89fc8123024428980090832024428f83ed0126025c27092350119025e20c80910a3e0fb400b8dbd0119025616c824903f5024e00b9001010d0246000841907da396c057801722ba21bc011852b012236f411290e5010e2de416b82490bad02462e885cd04321ab4124408d8ba217341888842811731dc6778cd1020e0e0a043c001081a44047a790e480ef08dc67d4017800202bc00b807709d601fa03bc00122ba044400b808f0a56056c0aa809d00ee106472d932f034206941f68279003200544b6847d010e175c2e880d7245a1aa43ae90c10b2a121c8a786671c39021e4b6852b0222024489180c280ef457403b824d08b23bba03bd15d0222005c0ad809d000601dc22c83f080ef011c13c9123020a022a00bc07f010e179400b851f0a4a023c8ae808d0832396c0d08279224601dc2eb8a47245a43043ae8387040101de4b680770123020c1888757047a092203bc5e5224609e40888076811b005c04385e5011e1164292915d0a3e3bbc13c9123049a291c1008ad5157648b4860875d070d021e00080170a3e14948ae804508c21164777819921da121c3478681010e02341268abb19ed02368ae8087057e044477785cd0bae09e4891859504920c241c3820113b5021e777915d010e17342eb8279224616541248309070e080452640878222000c1268abb15aa04144f285f313cd005e00b807f88b20fb200bc009002e1954330865d04060f3200bc00900fe023c8ae800d0a56120400b84191cb6069473282d105ba092491e40178012005c734808d1cca0abc15882d105b60f2c06982dd04a24c54043408d85b207dc1a3808c802f002400b407f800210d42f284e100fd023e2898022811b1a7434d8ac9041a3002043c73704f20e04076408580120cb409392350cd1020e10e85c31d1101ce16b8fce80db01b459f8743167501b639f87491679016e6428c8903d2322a02bcc7318ea07a463740518aee15a4126404b846e31da011c00100c602b400181050222008c0aa92fd023100ce2a48c7a80470004004806302fa2c9c2658023015a01140288003022217642478033012249dc098813302b60d84196832106d20d741b2805700b633ac01b806d009633342c187d480db008c67584190b91016e0048001015a000c0318b270046014408884cb008a1764019809124ee04cc0ad817d02620d84196832106d20d741b28057020e11dc0048001164e008c028809124ee018c0ad817d099604c41b2835d06d20cb40568111008a01b402d853b021e0a9450a405b88b2012c02d406d93fe21bc0878609013d016e000802300a2)) (q (ReplayFast.packedGroup 6 0x782005d209000500260308007800a0024003800100c600140b84009801a0192003c00d081d000e001806a800b004c28f80130002001c0028cc9001a31f4289805f003200ec18e8079003e017c009800d000e31f400c85130002332401d831d00ce123c083807700f61de440c847b0551001e005800900261cec289801108b2001a005c00b0025002600980090017116400540098e76004c0028709041a144c008808a800f009c017801b00ce0014384800b0e76004c289800d0022022c10686991f46001c00b80010102002442186b3005a456432882e106ee033402480288013019c34c8013002e001438482d30d5647a400e804d004248c4004838109d613942358f9d0089007616980130a2600340028709030e453c09285fb003900b601686b2805f006c03380050e12002c39d80130a260044045820d000e0b5c17386b70d660204016c04f0061006e00985130016004400d84a3103a011c800804c8037004c00380050e12002c39d85130022022c106800100f2006c00fc0810b2201a200dd2e31e2a1ada008c73b0026005c002870900824d2400f400b8026144c39d800d002e0014316800b002201fc020802d0982127c03340118026002c5b1873b0a260014384808b00d9002e009800d0e76144c00287090c021824833843925ba44c48f5806c800f00640094005800e063c005805d0009002e003851f08b213bc0c783c9003200ac98e8018800f002c003800d012231d2005c00700220182003c01b000e002a00ec2d50622010c2e8400b803a006c006851f079213cc0058459003e4d24013c6b71c0a47a404a401f803e08341d483a701161cac02c85e500fe0394833401d803600342698032803703ec258852308f1001e0068007001f000400e8c6c80171bf427184ed0122003c65c8479001a011404283c90bfa002c9178ddb209e0d02007c00f0122138c03f84ed0e061bf407d800d008a02141e485e70bfa002c6ed915b05aa0b4c188802700a2016422c9024801f138c03f84ed0dfa00bc00d91e92466003a017c4e300fe13b437e80fb001a011404283c90bfa47a4919800a8037144c08a400b89da003c00580350dfa37ac38186f3007a00bc025801b1f620132025d1e922ea086402b4035809600d48428ed70606015a00dc00f0dfa37ac301800b007a179c8318703009a014402985270032116427491850056283c00d84ef1b762b3469c4053a30a0d02028c2d9032e01ca01ec00d0a4e00f41a09185060647a476b808c80171c0c005800d0a4e0b2c2768341007b38547b6805b004201d2005c00f0dfa37ac01e90630de614b427684591576002c93a83411c2a0ca47b68fa500a20084026400b801632e201ec03d005f0064296400f80be004c0008017001a001c28f851300820f2402984390bce00bc27480850bfa13b42eb829506c6019c24c8e8b1d1a212c9028069079200041219185068232e45078d3709de003a017c01300be147c289800d0792014c00b80410116134c037802f00ce3a2c03e85fb04ea00fc2eb407d80be134c0098001001a001c28f80170082144c04583c900a601bc2f390f300d101be1e4820d0a0a32e42f385a70be20a5463e856b0bf60eb40378ae115c62b4c572866d20061aec6b24053802e01040458083008a08343008bad2189004e029801280bf1164009845900a7148c030404180fe42c404340138026017a019cc7d0a3e31ca00ec041001f00ec0478c69003a31dc31a8c79006601fc2f28b7318ea005c007807d1ece06b4029407d8c6a31e403f84c109862dcc8878b6d18cd003e03f84b30bca005c639807d26ca2db436b8c6720ce41c45ac857504e6003c43d403398f60c5400ec01518f631a40478c7502f231cc28f8032802f0064044800d0a3e0b6c28986610e6a0b4416f81170796194c3598017177e041400e401780020224006851f05b6144c3308735012e00ec16882df022e0f2c32986b31c96041c00e8cf51fa6005c5f9401d88b2007204bc2d105be045c16d83cb0ca61acc5dc8bed020e0ecc50d8743143102260008ad1001a0064044845905a20b7c08b8a1d020e2dc2044c00108f611dc5ef4055811200640448001111640c43fb877d001a01541518ece812b16dc14e829f1559024e0c780610032041c030801900021214852802b0b8d01a6024806880c30174030409180c6023c048806080e301c4289809180c6017200dc0850bfa006a038c06300d70064030c00509610126038804880bb01c405e405780e20942027c071049100f6038824c80070f6c0014035807a000a00fc73b003d00c682b8344801f0174007402d80c201aa003c035000d008e0279049091100765098a250e8a288200cc0350005005e22c8066802b104c02b401180c6116a000c459006a00640018001257a093401880168003005c01a8003020e005477a87730ff200442bb86350c7a33fc28c8cf10002390c6694015803200540008cd0802b005400c8ce7006a000c01181e919dd005600080350006006466890650a2633ba000c019002a0002004c009003900060168000805300a4000406180120182046d10d0001022e0048176810f12f40004085801206a2041c009086d01fe21a800080f30e1400040759ee60002034d1250001019e872800080cb0384000405da332000202dd09d0001016642c800080af) (ReplayFast.packedGroup 3 0xc0028007001e0002003c00d0003000403180608003000407f8170800b024c000c011000600041d280070003001400480010a3e02e46624007800e000c004800f020e00ac22c92590012001402a8007000600ac22c89fd04f2075c0098331001604942628017000241d401184e91446005475b868b0d021a3c50f8a21142216cc3a48188802b032c963812b06b600dc01c803f0129004e00380030056001402a800904f611644fe40118006001c00780088017001c00180090002002c0078c55004a144c660400b800e000c0048105001e002c03885a5000600ec002802508f6318462b83e30c6a18a42dc8c5f002a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29429 : (runProg 6 (evenMask 217) (s29429,get4 s29429 0) p29429).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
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
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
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
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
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
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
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
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4253 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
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
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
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
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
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
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h6 h8 h10 h24 h36 h38 h44 h56 h70 h72 h74 h85 h102 h103 h108 h112
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u88 := (R u24 Z1201 24)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u48 := (R u112 Z2435 112)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s29429 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3651,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z929,Z4958,Z929,Z929⟩,⟨Z1811,Z6700,Z1811,Z1811⟩,(R (R Z2800 u102 102) u120 120)⟩,⟨⟨(R u72 Z174 72),Z4050,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R u24 Z1152 24),(R Z5154 u36 36),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z2160,(R (R Z6948 u6 6) u70 70),Z2160,Z2160⟩,(R u121 Z2975 121)⟩,⟨⟨(R u10 Z576 10),(R Z4274 u36 36),(R u10 Z576 10),(R u10 Z576 10)⟩,⟨(R u91 Z1421 91),Z5596,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u112 Z2411 112),(R (R Z7036 u6 6) u70 70),(R u112 Z2411 112),(R u112 Z2411 112)⟩,Z3200⟩,⟨⟨Z770,Z4542,Z770,Z770⟩,⟨Z1549,(R (R Z6063 u6 6) u70 70),Z1549,Z1549⟩,⟨Z2591,Z7761,Z2591,Z2591⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3729,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z977 91),(R Z5018 u36 36),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R Z1865 u108 108),Z6745,(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R (R Z2857 u103 103) u120 120)⟩,⟨⟨(R Z324 u8 8),Z4098,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u24 Z1212 24),Z5315,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R Z2220 u108 108),(R (R (R Z6967 u6 6) u70 70) u85 85),(R Z2220 u108 108),(R Z2220 u108 108)⟩,Z3052⟩,⟨⟨Z643,(R Z4330 u36 36),Z643,Z643⟩,⟨Z1476,Z5750,Z1476,Z1476⟩,⟨(R u112 Z2476 112),Z7352,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3239⟩,⟨⟨(R (R Z802 u8 8) u48 48),(R Z4584 u36 36),(R (R Z802 u8 8) u48 48),(R (R Z802 u8 8) u48 48)⟩,⟨(R u91 Z1591 91),(R (R Z6090 u6 6) u70 70),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2642,Z7793,Z2642,Z2642⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3776,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1029,Z5089,Z1029,Z1029⟩,⟨(R u37 Z1959 37),(R (R Z6892 u6 6) u70 70),(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u56 (R u24 Z2879 24) 56)⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z4148,(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨Z1351,(R Z5380 u36 36),Z1351,Z1351⟩,⟨(R u101 Z2307 101),(R (R Z6996 u6 6) u70 70),(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u57 Z3118 57)⟩,⟨⟨(R u10 Z683 10),Z4412,(R u10 Z683 10),(R u10 Z683 10)⟩,⟨Z1508,Z5829,Z1508,Z1508⟩,⟨(R u121 Z2529 121),Z7463,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3268⟩,⟨⟨(R u72 Z820 72),Z4684,(R u72 Z820 72),(R u72 Z820 72)⟩,⟨Z1651,Z6362,Z1651,Z1651⟩,Z2681,Z3524⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3861,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1095,(R Z5117 u36 36),Z1095,Z1095⟩,⟨(R u121 Z2096 121),(R (R Z6929 u6 6) u70 70),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u121 Z2941 121)⟩,⟨⟨(R u10 Z483 10),Z4210,(R u10 Z483 10),(R u10 Z483 10)⟩,⟨(R u91 Z1387 91),Z5461,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u112 Z2356 112),(R (R Z7014 u6 6) u70 70),(R u112 Z2356 112),(R u112 Z2356 112)⟩,Z3178⟩,⟨⟨Z728,Z4468,Z728,Z728⟩,⟨Z1532,Z6022,Z1532,Z1532⟩,⟨Z2573,Z7693,Z2573,Z2573⟩,(R u112 Z3306 112)⟩,⟨⟨Z904,Z4912,Z904,Z904⟩,⟨(R (R Z1733 u36 36) u38 38),Z6554,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,(R u37 Z2719 37),Z3599⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3666,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z933,Z4965,Z933,Z933⟩,⟨Z1815,(R (R Z6717 u6 6) u70 70),Z1815,Z1815⟩,(R (R Z2805 u102 102) u120 120)⟩,⟨⟨(R u72 Z185 72),Z4064,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1194,Z5197,Z1194,Z1194⟩,⟨(R (R Z2167 u74 74) u108 108),(R (R Z6953 u6 6) u70 70),(R (R Z2167 u74 74) u108 108),(R (R Z2167 u74 74) u108 108)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u44 Z584 44),Z4290,(R u44 Z584 44),(R u44 Z584 44)⟩,⟨(R u91 Z1425 91),(R Z5616 u36 36),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u112 Z2418 112),Z7127,(R u112 Z2418 112),(R u112 Z2418 112)⟩,Z3204⟩,⟨⟨Z774,Z4552,Z774,Z774⟩,⟨(R u27 Z1554 27),(R (R Z6069 u6 6) u70 70),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2600,Z7765,Z2600,Z2600⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3745,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z985,Z5064,Z985,Z985⟩,⟨(R Z1870 u108 108),Z6800,(R Z1870 u108 108),(R Z1870 u108 108)⟩,(R u56 (R u24 Z2863 24) 56)⟩,⟨⟨(R Z352 u103 103),Z4112,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u24 (R Z1222 u8 8) 24),(R Z5342 u36 36),(R u24 (R Z1222 u8 8) 24),(R u24 (R Z1222 u8 8) 24)⟩,⟨(R u44 Z2233 44),(R (R Z6982 u6 6) u70 70),(R u44 Z2233 44),(R u44 Z2233 44)⟩,Z3089⟩,⟨⟨Z665,Z4346,Z665,Z665⟩,⟨(R Z1495 u85 85),(R Z5760 u36 36),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u112 (R Z2483 u108 108) 112),Z7373,(R u112 (R Z2483 u108 108) 112),(R u112 (R Z2483 u108 108) 112)⟩,Z3251⟩,⟨⟨(R u112 Z807 112),Z4600,(R u112 Z807 112),(R u112 Z807 112)⟩,⟨(R u91 Z1598 91),(R (R Z6096 u6 6) u70 70),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u56 Z2648 56),Z7810,(R u56 Z2648 56),(R u56 Z2648 56)⟩,Z3472⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u74 74),Z3786,(R (R Z87 u70 70) u74 74),(R (R Z87 u70 70) u74 74)⟩,⟨(R Z1036 u88 88),Z5093,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u37 Z1969 37),(R (R Z6897 u6 6) u70 70),(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u57 Z2929 57)⟩,⟨⟨(R u65 Z447 65),Z4156,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1357 u74 74),Z5403,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u101 Z2316 101),(R (R Z7000 u6 6) u70 70),(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u121 Z3138 121)⟩,⟨⟨(R Z695 u6 6),Z4424,(R Z695 u6 6),(R Z695 u6 6)⟩,⟨Z1512,(R (R Z5954 u6 6) u70 70),Z1512,Z1512⟩,⟨Z2551,Z7525,Z2551,Z2551⟩,(R u56 Z3275 56)⟩,⟨⟨Z830,Z4692,Z830,Z830⟩,⟨(R Z1656 u88 88),Z6394,(R Z1656 u88 88),(R Z1656 u88 88)⟩,Z2689,Z3563⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3868,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1100,Z5127,Z1100,Z1100⟩,⟨(R u121 Z2109 121),(R (R (R Z6933 u6 6) u70 70) u85 85),(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u121 Z2945 121)⟩,⟨⟨(R u91 Z541 91),Z4220,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1391 91),(R Z5470 u36 36),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u112 Z2367 112),(R (R Z7024 u6 6) u70 70),(R u112 Z2367 112),(R u112 Z2367 112)⟩,Z3182⟩,⟨⟨Z745,(R Z4476 u36 36),Z745,Z745⟩,⟨Z1536,(R (R Z6031 u6 6) u70 70),Z1536,Z1536⟩,⟨Z2579,Z7733,Z2579,Z2579⟩,Z3319⟩,⟨⟨Z913,Z4937,Z913,Z913⟩,⟨Z1752,Z6562,Z1752,Z1752⟩,(R u101 Z2734 101),Z3619⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3691,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u27 Z941 27),(R Z4981 u36 36),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1848,(R (R Z6722 u6 6) u70 70),Z1848,Z1848⟩,(R u56 Z2815 56)⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z4076,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R (R Z1198 u85 85) u88 88),Z5214,(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨(R u44 Z2175 44),(R (R Z6957 u6 6) u70 70),(R u44 Z2175 44),(R u44 Z2175 44)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R (R Z613 u74 74) u108 108),Z4308,(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨(R u91 Z1429 91),(R Z5708 u36 36),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2434 u103 103),Z7149,(R Z2434 u103 103),(R Z2434 u103 103)⟩,Z3208⟩,⟨⟨Z778,(R Z4560 u36 36),Z778,Z778⟩,⟨(R u27 Z1566 27),(R (R Z6078 u6 6) u70 70),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2623,Z7773,Z2623,Z2623⟩,Z3418⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3750,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u24 Z1001 24),Z5075,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u37 Z1885 37),Z6860,(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u56 (R u24 Z2869 24) 56)⟩,⟨⟨(R u72 Z397 72),Z4126,(R u72 Z397 72),(R u72 Z397 72)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5365,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R (R u44 (R Z2249 u36 36) 44) u48 48),(R (R Z6987 u6 6) u70 70),(R (R u44 (R Z2249 u36 36) 44) u48 48),(R (R u44 (R Z2249 u36 36) 44) u48 48)⟩,Z3100⟩,⟨⟨Z670,Z4368,Z670,Z670⟩,⟨Z1500,(R Z5774 u36 36),Z1500,Z1500⟩,⟨(R u57 Z2490 57),Z7390,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3258⟩,⟨⟨(R u72 Z811 72),Z4620,(R u72 Z811 72),(R u72 Z811 72)⟩,⟨Z1622,Z6138,Z1622,Z1622⟩,⟨Z2656,Z7816,Z2656,Z2656⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3830,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1040 u88 88),Z5099,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u37 Z1973 37),(R (R Z6917 u6 6) u70 70),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u121 Z2933 121)⟩,⟨⟨(R u10 Z465 10),Z4168,(R u10 Z465 10),(R u10 Z465 10)⟩,⟨(R u91 Z1378 91),Z5431,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2325,(R (R Z7005 u6 6) u70 70),Z2325,Z2325⟩,(R u121 Z3149 121)⟩,⟨⟨Z713,(R Z4432 u36 36),Z713,Z713⟩,⟨Z1516,Z5974,Z1516,Z1516⟩,⟨Z2561,(R Z7591 u85 85),Z2561,Z2561⟩,Z3291⟩,⟨⟨(R u65 Z859 65),Z4724,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z6418 u85 85),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R Z2696 u120 120),Z3570⟩⟩,⟨⟨⟨Z141,Z3876,Z141,Z141⟩,⟨(R u24 Z1110 24),Z5139,(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨(R u44 Z2119 44),(R (R Z6938 u6 6) u70 70),(R u44 Z2119 44),(R u44 Z2119 44)⟩,(R u57 Z2949 57)⟩,⟨⟨(R u91 Z550 91),Z4254,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1395 27),Z5506,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2380 u102 102),(R (R Z7028 u6 6) u70 70),(R Z2380 u102 102),(R Z2380 u102 102)⟩,Z3188⟩,⟨⟨Z753,Z4512,Z753,Z753⟩,⟨Z1541,(R (R Z6042 u6 6) u70 70),Z1541,Z1541⟩,⟨Z2583,Z7743,Z2583,Z2583⟩,Z3341⟩,⟨⟨Z920,Z4943,Z920,Z920⟩,⟨(R Z1761 u102 102),Z6586,(R Z1761 u102 102),(R Z1761 u102 102)⟩,Z2753,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3697,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z967 91),Z5009,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1856,(R (R Z6727 u6 6) u70 70),Z1856,Z1856⟩,Z2850⟩,⟨⟨(R u101 (R u65 Z238 65) 101),(R Z4084 u36 36),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u56 (R u24 Z1205 24) 56),Z5277,(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨Z2211,(R (R (R Z6962 u6 6) u70 70) u85 85),Z2211,Z2211⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R (R Z617 u74 74) u108 108),Z4320,(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨Z1455,Z5727,Z1455,Z1455⟩,⟨(R u112 Z2469 112),Z7312,(R u112 Z2469 112),(R u112 Z2469 112)⟩,Z3219⟩,⟨⟨(R Z798 u8 8),(R Z4572 u36 36),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u91 Z1584 91),(R (R Z6085 u6 6) u70 70),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2632,Z7785,Z2632,Z2632⟩,Z3446⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3757,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1013,Z5082,Z1013,Z1013⟩,⟨(R u101 Z1901 101),(R (R Z6887 u6 6) u70 70),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u56 (R u24 Z2874 24) 56)⟩,⟨⟨(R (R u72 (R Z403 u70 70) 72) u88 88),Z4138,(R (R u72 (R Z403 u70 70) 72) u88 88),(R (R u72 (R Z403 u70 70) 72) u88 88)⟩,⟨(R u10 Z1324 10),(R Z5374 u36 36),(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R u37 Z2284 37),(R (R Z6991 u6 6) u70 70),(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3105⟩,⟨⟨Z675,(R Z4384 u36 36),Z675,Z675⟩,⟨Z1504,(R Z5782 u36 36),Z1504,Z1504⟩,⟨(R u121 Z2516 121),Z7440,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3263⟩,⟨⟨(R u112 Z816 112),Z4644,(R u112 Z816 112),(R u112 Z816 112)⟩,⟨Z1636,Z6310,Z1636,Z1636⟩,(R u56 Z2665 56),Z3517⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3854,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1065,Z5112,Z1065,Z1065⟩,⟨(R u112 (R u72 Z2055 72) 112),(R (R Z6924 u6 6) u70 70),(R u112 (R u72 Z2055 72) 112),(R u112 (R u72 Z2055 72) 112)⟩,(R u121 Z2937 121)⟩,⟨⟨(R u10 Z478 10),Z4184,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R u91 Z1382 91),(R Z5444 u36 36),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R (R Z2351 u38 38) u48 48),(R (R Z7010 u6 6) u70 70),(R (R Z2351 u38 38) u48 48),(R (R Z2351 u38 38) u48 48)⟩,Z3172⟩,⟨⟨(R (R Z722 u70 70) u74 74),Z4448,(R (R Z722 u70 70) u74 74),(R (R Z722 u70 70) u74 74)⟩,⟨Z1524,Z6006,Z1524,Z1524⟩,⟨Z2567,(R Z7608 u85 85),Z2567,Z2567⟩,Z3297⟩,⟨⟨Z894,Z4905,Z894,Z894⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6526,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,Z2700,Z3579⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3882,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R (R (R Z1144 u70 70) u85 85) u88 88),(R Z5148 u36 36),(R (R (R Z1144 u70 70) u85 85) u88 88),(R (R (R Z1144 u70 70) u85 85) u88 88)⟩,⟨(R u44 Z2131 44),(R (R Z6943 u6 6) u70 70),(R u44 Z2131 44),(R u44 Z2131 44)⟩,(R u57 Z2955 57)⟩,⟨⟨(R u91 Z558 91),Z4264,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1400 27),Z5533,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R Z2404 u48 48),(R (R Z7032 u6 6) u70 70),(R Z2404 u48 48),(R Z2404 u48 48)⟩,Z3195⟩,⟨⟨Z759,Z4524,Z759,Z759⟩,⟨Z1545,(R (R (R Z6052 u6 6) u70 70) u85 85),Z1545,Z1545⟩,⟨Z2587,Z7755,Z2587,Z2587⟩,Z3355⟩,⟨⟨Z925,Z4953,Z925,Z925⟩,⟨(R Z1786 u36 36),Z6618,(R Z1786 u36 36),(R Z1786 u36 36)⟩,Z2784,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3661,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z930,Z4960,Z930,Z930⟩,⟨(R Z1812 u103 103),(R (R Z6713 u6 6) u70 70),(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R (R Z2802 u102 102) u120 120)⟩,⟨⟨(R u72 Z179 72),Z4052,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R u24 Z1158 24),(R Z5156 u36 36),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R Z2164 u108 108),(R (R Z6949 u6 6) u70 70),(R Z2164 u108 108),(R Z2164 u108 108)⟩,(R u121 Z2976 121)⟩,⟨⟨(R u44 (R u10 Z578 10) 44),(R Z4276 u36 36),(R u44 (R u10 Z578 10) 44),(R u44 (R u10 Z578 10) 44)⟩,⟨(R u91 Z1422 91),Z5599,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u112 Z2412 112),Z7065,(R u112 Z2412 112),(R u112 Z2412 112)⟩,Z3201⟩,⟨⟨Z771,Z4544,Z771,Z771⟩,⟨Z1550,(R (R Z6064 u6 6) u70 70),Z1550,Z1550⟩,⟨Z2592,Z7762,Z2592,Z2592⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3732,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z979 91),(R Z5019 u36 36),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R Z1866 u108 108),Z6790,(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R Z2858 u103 103)⟩,⟨⟨(R u72 Z331 72),Z4100,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u56 (R u24 Z1214 24) 56),(R Z5317 u36 36),(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨(R Z2221 u108 108),(R (R (R Z6968 u6 6) u70 70) u85 85),(R Z2221 u108 108),(R Z2221 u108 108)⟩,(R u44 Z3066 44)⟩,⟨⟨Z644,(R Z4332 u36 36),Z644,Z644⟩,⟨Z1483,Z5751,Z1483,Z1483⟩,⟨(R u112 Z2477 112),Z7359,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3241⟩,⟨⟨(R (R Z803 u8 8) u48 48),(R Z4586 u36 36),(R (R Z803 u8 8) u48 48),(R (R Z803 u8 8) u48 48)⟩,⟨(R u91 Z1592 91),(R (R Z6092 u6 6) u70 70),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2644,Z7794,Z2644,Z2644⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3780,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1030,Z5090,Z1030,Z1030⟩,⟨(R u37 Z1960 37),(R (R Z6893 u6 6) u70 70),(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u56 Z2880 56)⟩,⟨⟨(R u10 (R u1 Z411 1) 10),(R Z4150 u36 36),(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨(R Z1354 u74 74),(R Z5381 u36 36),(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R u101 Z2310 101),(R (R Z6997 u6 6) u70 70),(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u121 Z3132 121)⟩,⟨⟨(R u10 Z684 10),Z4416,(R u10 Z684 10),(R u10 Z684 10)⟩,⟨Z1509,Z5854,Z1509,Z1509⟩,⟨(R u121 Z2532 121),Z7464,(R u121 Z2532 121),(R u121 Z2532 121)⟩,(R u56 Z3269 56)⟩,⟨⟨(R u112 (R u72 Z821 72) 112),Z4686,(R u112 (R u72 Z821 72) 112),(R u112 (R u72 Z821 72) 112)⟩,⟨(R Z1653 u88 88),Z6364,(R Z1653 u88 88),(R Z1653 u88 88)⟩,Z2682,Z3525⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3862,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u24 Z1096 24),Z5118,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R u121 Z2100 121),(R (R Z6930 u6 6) u70 70),(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u121 Z2942 121)⟩,⟨⟨(R u10 Z484 10),Z4212,(R u10 Z484 10),(R u10 Z484 10)⟩,⟨(R u91 Z1388 91),Z5462,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u112 Z2358 112),(R (R Z7015 u6 6) u70 70),(R u112 Z2358 112),(R u112 Z2358 112)⟩,Z3179⟩,⟨⟨Z732,Z4470,Z732,Z732⟩,⟨Z1533,Z6026,Z1533,Z1533⟩,⟨Z2574,Z7695,Z2574,Z2574⟩,(R u112 Z3309 112)⟩,⟨⟨Z906,Z4913,Z906,Z906⟩,⟨(R (R Z1734 u36 36) u38 38),Z6556,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,(R u37 Z2720 37),Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3670,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z934,(R Z4969 u36 36),Z934,Z934⟩,⟨(R Z1817 u103 103),(R (R (R Z6718 u6 6) u70 70) u85 85),(R Z1817 u103 103),(R Z1817 u103 103)⟩,Z2806⟩,⟨⟨(R u72 Z186 72),Z4068,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R (R Z1195 u85 85) u88 88),(R Z5198 u36 36),(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R Z2168 u74 74),(R (R Z6954 u6 6) u70 70),(R Z2168 u74 74),(R Z2168 u74 74)⟩,(R u121 Z2980 121)⟩,⟨⟨Z596,Z4292,Z596,Z596⟩,⟨(R u91 Z1426 91),Z5655,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2420,Z7134,Z2420,Z2420⟩,Z3205⟩,⟨⟨Z775,(R Z4554 u36 36),Z775,Z775⟩,⟨(R u27 Z1559 27),(R (R Z6070 u6 6) u70 70),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2604,Z7766,Z2604,Z2604⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3746,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z989,Z5070,Z989,Z989⟩,⟨(R u37 Z1879 37),(R Z6812 u85 85),(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u56 (R u24 Z2866 24) 56)⟩,⟨⟨(R u72 Z384 72),Z4114,(R u72 Z384 72),(R u72 Z384 72)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5353 u36 36),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u44 Z2239 44),(R (R Z6983 u6 6) u70 70),(R u44 Z2239 44),(R u44 Z2239 44)⟩,Z3093⟩,⟨⟨Z666,Z4348,Z666,Z666⟩,⟨Z1496,(R Z5763 u36 36),Z1496,Z1496⟩,⟨(R u112 (R Z2484 u108 108) 112),Z7376,(R u112 (R Z2484 u108 108) 112),(R u112 (R Z2484 u108 108) 112)⟩,Z3252⟩,⟨⟨(R u72 Z808 72),Z4604,(R u72 Z808 72),(R u72 Z808 72)⟩,⟨Z1606,(R (R Z6098 u6 6) u70 70),Z1606,Z1606⟩,⟨Z2651,Z7812,Z2651,Z2651⟩,Z3475⟩⟩,⟨⟨⟨Z88,Z3787,Z88,Z88⟩,⟨(R Z1037 u88 88),Z5094,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u37 Z1970 37),(R (R Z6898 u6 6) u70 70),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u121 Z2930 121)⟩,⟨⟨(R u65 Z450 65),Z4158,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1358 u74 74),Z5405,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u101 Z2317 101),(R (R Z7001 u6 6) u70 70),(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u121 Z3142 121)⟩,⟨⟨Z700,Z4426,Z700,Z700⟩,⟨Z1513,(R (R Z5955 u6 6) u70 70),Z1513,Z1513⟩,⟨Z2554,Z7528,Z2554,Z2554⟩,Z3277⟩,⟨⟨(R u1 Z836 1),Z4700,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R Z1657 u88 88),Z6398,(R Z1657 u88 88),(R Z1657 u88 88)⟩,Z2693,Z3564⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3873,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1102,(R Z5128 u36 36),Z1102,Z1102⟩,⟨Z2112,(R (R Z6935 u6 6) u70 70),Z2112,Z2112⟩,Z2946⟩,⟨⟨(R u91 Z544 91),Z4230,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1392 91),Z5473,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u112 Z2368 112),(R (R Z7025 u6 6) u70 70),(R u112 Z2368 112),(R u112 Z2368 112)⟩,Z3184⟩,⟨⟨Z749,Z4480,Z749,Z749⟩,⟨Z1537,(R (R Z6032 u6 6) u70 70),Z1537,Z1537⟩,⟨Z2580,Z7738,Z2580,Z2580⟩,Z3321⟩,⟨⟨Z914,Z4938,Z914,Z914⟩,⟨Z1754,Z6564,Z1754,Z1754⟩,(R u101 Z2738 101),Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3692,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u27 Z945 27),(R Z5002 u36 36),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1850,(R (R Z6723 u6 6) u70 70),Z1850,Z1850⟩,Z2824⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z4078,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R Z1199 u88 88),Z5224,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2196,(R (R Z6958 u6 6) u70 70),Z2196,Z2196⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z4312,(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨(R u91 Z1430 91),(R Z5714 u36 36),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u112 Z2463 112),Z7160,(R u112 Z2463 112),(R u112 Z2463 112)⟩,Z3209⟩,⟨⟨Z780,(R Z4566 u36 36),Z780,Z780⟩,⟨(R u27 Z1571 27),(R (R Z6080 u6 6) u70 70),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2626,Z7774,Z2626,Z2626⟩,Z3420⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3752,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u24 Z1002 24),Z5076,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R (R u37 Z1888 37) u38 38),Z6870,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,(R u56 Z2870 56)⟩,⟨⟨(R (R u72 (R Z400 u70 70) 72) u88 88),Z4128,(R (R u72 (R Z400 u70 70) 72) u88 88),(R (R u72 (R Z400 u70 70) 72) u88 88)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5367,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2276,(R (R Z6988 u6 6) u70 70),Z2276,Z2276⟩,(R Z3101 u108 108)⟩,⟨⟨Z671,Z4372,Z671,Z671⟩,⟨Z1501,(R Z5776 u36 36),Z1501,Z1501⟩,⟨(R u57 Z2493 57),Z7394,(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3259⟩,⟨⟨(R u112 (R u72 Z812 72) 112),Z4628,(R u112 (R u72 Z812 72) 112),(R u112 (R u72 Z812 72) 112)⟩,⟨(R u24 Z1626 24),Z6154,(R u24 Z1626 24),(R u24 Z1626 24)⟩,⟨(R u56 Z2658 56),Z7849,(R u56 Z2658 56),(R u56 Z2658 56)⟩,Z3493⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3835,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1041 u88 88),Z5100,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u37 Z1974 37),(R (R Z6921 u6 6) u70 70),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u121 Z2934 121)⟩,⟨⟨(R u10 Z471 10),Z4178,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R u91 Z1379 91),Z5432,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2329,(R (R Z7006 u6 6) u70 70),Z2329,Z2329⟩,(R u121 Z3150 121)⟩,⟨⟨(R (R Z718 u70 70) u74 74),Z4436,(R (R Z718 u70 70) u74 74),(R (R Z718 u70 70) u74 74)⟩,⟨Z1517,Z5990,Z1517,Z1517⟩,⟨Z2562,(R Z7593 u85 85),Z2562,Z2562⟩,(R u112 Z3293 112)⟩,⟨⟨(R u65 Z866 65),Z4728,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z6442 u85 85),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,Z2697,Z3572⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3879,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1139,Z5140,Z1139,Z1139⟩,⟨(R u44 Z2128 44),(R (R Z6940 u6 6) u70 70),(R u44 Z2128 44),(R u44 Z2128 44)⟩,(R u57 Z2950 57)⟩,⟨⟨(R u91 Z554 91),Z4256,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1396 27),Z5507,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2382,(R (R Z7029 u6 6) u70 70),Z2382,Z2382⟩,Z3192⟩,⟨⟨Z754,(R Z4514 u36 36),Z754,Z754⟩,⟨Z1542,(R (R Z6044 u6 6) u70 70),Z1542,Z1542⟩,⟨Z2584,Z7744,Z2584,Z2584⟩,Z3351⟩,⟨⟨Z921,Z4944,Z921,Z921⟩,⟨Z1762,Z6598,Z1762,Z1762⟩,(R u56 Z2764 56),Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3718,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z970 91),Z5011,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1857,(R (R Z6728 u6 6) u70 70),Z1857,Z1857⟩,(R (R Z2853 u103 103) u120 120)⟩,⟨⟨Z300,Z4087,Z300,Z300⟩,⟨(R u24 Z1206 24),Z5282,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2214,(R (R (R Z6963 u6 6) u70 70) u85 85),Z2214,Z2214⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z618,Z4324,Z618,Z618⟩,⟨Z1461,Z5729,Z1461,Z1461⟩,⟨(R u112 Z2470 112),(R Z7323 u85 85),(R u112 Z2470 112),(R u112 Z2470 112)⟩,Z3232⟩,⟨⟨(R (R Z799 u8 8) u48 48),(R Z4578 u36 36),(R (R Z799 u8 8) u48 48),(R (R Z799 u8 8) u48 48)⟩,⟨(R u91 Z1585 91),(R (R Z6086 u6 6) u70 70),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2633,Z7789,Z2633,Z2633⟩,Z3447⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3763,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1018,Z5085,Z1018,Z1018⟩,⟨(R u101 Z1902 101),(R (R (R Z6888 u6 6) u70 70) u85 85),(R u101 Z1902 101),(R u101 Z1902 101)⟩,(R u56 (R u24 Z2875 24) 56)⟩,⟨⟨(R (R u72 Z404 72) u88 88),Z4140,(R (R u72 Z404 72) u88 88),(R (R u72 Z404 72) u88 88)⟩,⟨Z1329,(R Z5376 u36 36),Z1329,Z1329⟩,⟨(R u37 Z2285 37),(R (R Z6992 u6 6) u70 70),(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u57 Z3106 57)⟩,⟨⟨(R u10 Z677 10),Z4388,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨Z1505,(R Z5786 u36 36),Z1505,Z1505⟩,⟨(R u121 Z2519 121),Z7445,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3264⟩,⟨⟨(R u72 Z817 72),Z4648,(R u72 Z817 72),(R u72 Z817 72)⟩,⟨Z1642,Z6317,Z1642,Z1642⟩,Z2675,Z3519⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3858,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1066,Z5113,Z1066,Z1066⟩,⟨(R u57 Z2067 57),(R (R Z6926 u6 6) u70 70),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u121 Z2938 121)⟩,⟨⟨(R u10 Z480 10),Z4188,(R u10 Z480 10),(R u10 Z480 10)⟩,⟨(R u91 Z1383 91),Z5452,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R (R Z2353 u38 38) u48 48),(R (R Z7011 u6 6) u70 70),(R (R Z2353 u38 38) u48 48),(R (R Z2353 u38 38) u48 48)⟩,Z3173⟩,⟨⟨(R (R Z723 u70 70) u74 74),Z4452,(R (R Z723 u70 70) u74 74),(R (R Z723 u70 70) u74 74)⟩,⟨Z1528,Z6010,Z1528,Z1528⟩,⟨Z2568,(R Z7611 u85 85),Z2568,Z2568⟩,(R u112 Z3300 112)⟩,⟨⟨Z896,Z4906,Z896,Z896⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6536,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R u37 Z2703 37),Z3589⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3883,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R (R (R Z1145 u70 70) u85 85) u88 88),(R Z5149 u36 36),(R (R (R Z1145 u70 70) u85 85) u88 88),(R (R (R Z1145 u70 70) u85 85) u88 88)⟩,⟨(R u44 (R u10 Z2132 10) 44),(R (R Z6944 u6 6) u70 70),(R u44 (R u10 Z2132 10) 44),(R u44 (R u10 Z2132 10) 44)⟩,(R u57 Z2956 57)⟩,⟨⟨Z560,Z4266,Z560,Z560⟩,⟨(R u27 Z1401 27),(R Z5542 u36 36),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R Z2406 u48 48),(R (R Z7033 u6 6) u70 70),(R Z2406 u48 48),(R Z2406 u48 48)⟩,Z3197⟩,⟨⟨Z764,Z4530,Z764,Z764⟩,⟨Z1546,(R (R Z6058 u6 6) u70 70),Z1546,Z1546⟩,⟨Z2588,Z7756,Z2588,Z2588⟩,Z3357⟩,⟨⟨Z926,Z4955,Z926,Z926⟩,⟨(R Z1787 u36 36),Z6666,(R Z1787 u36 36),(R Z1787 u36 36)⟩,Z2786,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3663,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z931,Z4963,Z931,Z931⟩,⟨(R Z1813 u103 103),(R (R Z6715 u6 6) u70 70),(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R (R Z2803 u102 102) u120 120)⟩,⟨⟨(R u72 Z180 72),Z4054,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1164,Z5180,Z1164,Z1164⟩,⟨(R (R Z2165 u74 74) u108 108),(R (R Z6950 u6 6) u70 70),(R (R Z2165 u74 74) u108 108),(R (R Z2165 u74 74) u108 108)⟩,(R u121 Z2977 121)⟩,⟨⟨(R u44 (R u10 Z580 10) 44),Z4280,(R u44 (R u10 Z580 10) 44),(R u44 (R u10 Z580 10) 44)⟩,⟨(R u91 Z1423 91),Z5600,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u112 Z2414 112),Z7067,(R u112 Z2414 112),(R u112 Z2414 112)⟩,Z3202⟩,⟨⟨Z772,Z4546,Z772,Z772⟩,⟨Z1551,(R (R Z6066 u6 6) u70 70),Z1551,Z1551⟩,⟨Z2593,Z7763,Z2593,Z2593⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3742,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u91 Z980 91),(R Z5020 u36 36),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z1868 u108 108),Z6792,(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R u56 Z2860 56)⟩,⟨⟨(R u72 Z332 72),Z4104,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u56 (R u24 Z1216 24) 56),Z5318,(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨(R u44 Z2226 44),(R (R (R Z6969 u6 6) u70 70) u85 85),(R u44 Z2226 44),(R u44 Z2226 44)⟩,(R u44 Z3069 44)⟩,⟨⟨Z647,Z4336,Z647,Z647⟩,⟨Z1489,Z5752,Z1489,Z1489⟩,⟨(R u112 Z2481 112),Z7362,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3245⟩,⟨⟨(R u72 Z805 72),(R Z4588 u36 36),(R u72 Z805 72),(R u72 Z805 72)⟩,⟨(R u91 Z1596 91),(R (R Z6093 u6 6) u70 70),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2646,Z7805,Z2646,Z2646⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3783,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1031,Z5091,Z1031,Z1031⟩,⟨(R u37 Z1961 37),(R (R Z6895 u6 6) u70 70),(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u57 Z2915 57)⟩,⟨⟨(R u1 Z417 1),(R Z4152 u36 36),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1355,Z5392,Z1355,Z1355⟩,⟨(R u101 Z2311 101),(R (R Z6998 u6 6) u70 70),(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u121 Z3136 121)⟩,⟨⟨Z687,Z4420,Z687,Z687⟩,⟨Z1510,Z5872,Z1510,Z1510⟩,⟨Z2537,Z7465,Z2537,Z2537⟩,Z3271⟩,⟨⟨(R u112 Z822 112),Z4688,(R u112 Z822 112),(R u112 Z822 112)⟩,⟨(R Z1654 u88 88),Z6370,(R Z1654 u88 88),(R Z1654 u88 88)⟩,Z2687,Z3545⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3864,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u24 Z1097 24),Z5124,(R u24 Z1097 24),(R u24 Z1097 24)⟩,⟨(R u121 Z2102 121),(R (R Z6931 u6 6) u70 70),(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u121 Z2943 121)⟩,⟨⟨(R u10 Z485 10),(R Z4214 u36 36),(R u10 Z485 10),(R u10 Z485 10)⟩,⟨(R u91 Z1389 91),Z5463,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u112 Z2359 112),(R (R Z7022 u6 6) u70 70),(R u112 Z2359 112),(R u112 Z2359 112)⟩,Z3180⟩,⟨⟨Z733,Z4472,Z733,Z733⟩,⟨Z1534,(R (R Z6029 u6 6) u70 70),Z1534,Z1534⟩,⟨Z2577,Z7696,Z2577,Z2577⟩,(R Z3312 u120 120)⟩,⟨⟨Z908,Z4915,Z908,Z908⟩,⟨(R (R Z1735 u36 36) u38 38),Z6558,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,(R u101 Z2729 101),Z3615⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3689,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z935,Z4970,Z935,Z935⟩,⟨Z1845,(R (R Z6720 u6 6) u70 70),Z1845,Z1845⟩,(R u56 Z2811 56)⟩,⟨⟨Z187,Z4072,Z187,Z187⟩,⟨(R (R Z1196 u85 85) u88 88),Z5208,(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R (R Z2169 u74 74) u108 108),(R (R Z6955 u6 6) u70 70),(R (R Z2169 u74 74) u108 108),(R (R Z2169 u74 74) u108 108)⟩,(R u121 Z2981 121)⟩,⟨⟨Z608,Z4296,Z608,Z608⟩,⟨(R u91 Z1427 91),Z5661,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2421,Z7135,Z2421,Z2421⟩,Z3206⟩,⟨⟨Z776,(R Z4556 u36 36),Z776,Z776⟩,⟨(R u27 Z1560 27),(R (R Z6071 u6 6) u70 70),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2616,Z7767,Z2616,Z2616⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3747,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u24 Z990 24),Z5073,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u37 Z1880 37),Z6844,(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u56 Z2867 56)⟩,⟨⟨(R u72 Z386 72),Z4116,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5363 u36 36),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R (R u44 (R Z2244 u36 36) 44) u48 48),(R (R Z6984 u6 6) u70 70),(R (R u44 (R Z2244 u36 36) 44) u48 48),(R (R u44 (R Z2244 u36 36) 44) u48 48)⟩,Z3096⟩,⟨⟨Z668,Z4360,Z668,Z668⟩,⟨(R Z1498 u85 85),(R Z5765 u36 36),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u112 (R Z2486 u108 108) 112),Z7388,(R u112 (R Z2486 u108 108) 112),(R u112 (R Z2486 u108 108) 112)⟩,Z3253⟩,⟨⟨Z809,Z4612,Z809,Z809⟩,⟨(R u24 Z1620 24),(R (R Z6100 u6 6) u70 70),(R u24 Z1620 24),(R u24 Z1620 24)⟩,⟨(R u56 Z2652 56),Z7813,(R u56 Z2652 56),(R u56 Z2652 56)⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3823,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1038 u88 88),Z5096,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u37 Z1971 37),(R (R Z6899 u6 6) u70 70),(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u121 Z2931 121)⟩,⟨⟨(R Z455 u74 74),Z4160,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u27 Z1368 27),Z5409,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u101 Z2320 101),(R (R Z7003 u6 6) u70 70),(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u121 Z3143 121)⟩,⟨⟨Z701,Z4428,Z701,Z701⟩,⟨Z1514,(R (R Z5956 u6 6) u70 70),Z1514,Z1514⟩,⟨Z2557,Z7531,Z2557,Z2557⟩,(R u56 Z3279 56)⟩,⟨⟨(R u1 Z842 1),Z4708,(R u1 Z842 1),(R u1 Z842 1)⟩,⟨(R Z1658 u88 88),(R Z6410 u85 85),(R Z1658 u88 88),(R Z1658 u88 88)⟩,(R Z2694 u120 120),Z3566⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3874,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u24 Z1106 24),Z5136,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨Z2117,(R (R Z6936 u6 6) u70 70),Z2117,Z2117⟩,(R u57 Z2947 57)⟩,⟨⟨(R u91 Z546 91),Z4242,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1393 91),Z5478,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u112 Z2371 112),(R (R Z7026 u6 6) u70 70),(R u112 Z2371 112),(R u112 Z2371 112)⟩,Z3186⟩,⟨⟨Z751,Z4490,Z751,Z751⟩,⟨Z1539,(R (R Z6038 u6 6) u70 70),Z1539,Z1539⟩,⟨Z2581,Z7739,Z2581,Z2581⟩,Z3326⟩,⟨⟨Z916,Z4941,Z916,Z916⟩,⟨(R Z1759 u102 102),Z6566,(R Z1759 u102 102),(R Z1759 u102 102)⟩,(R u101 Z2740 101),Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3694,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u27 Z954 27),Z5003,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1851,(R (R Z6725 u6 6) u70 70),Z1851,Z1851⟩,Z2845⟩,⟨⟨(R u37 (R u1 Z213 1) 37),Z4080,(R u37 (R u1 Z213 1) 37),(R u37 (R u1 Z213 1) 37)⟩,⟨(R u24 Z1202 24),(R Z5274 u36 36),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2207,(R (R (R Z6960 u6 6) u70 70) u85 85),Z2207,Z2207⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z4314,(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨Z1446,(R Z5716 u36 36),Z1446,Z1446⟩,⟨(R u112 Z2464 112),Z7164,(R u112 Z2464 112),(R u112 Z2464 112)⟩,Z3210⟩,⟨⟨Z783,(R Z4568 u36 36),Z783,Z783⟩,⟨(R u27 Z1572 27),(R (R Z6082 u6 6) u70 70),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2627,Z7775,Z2627,Z2627⟩,Z3441⟩⟩,⟨⟨⟨Z35,Z3754,Z35,Z35⟩,⟨Z1005,Z5077,Z1005,Z1005⟩,⟨(R u101 Z1898 101),(R (R Z6885 u6 6) u70 70),(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u56 (R u24 Z2872 24) 56)⟩,⟨⟨(R u72 (R Z401 u70 70) 72),Z4130,(R u72 (R Z401 u70 70) 72),(R u72 (R Z401 u70 70) 72)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5370,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u37 Z2278 37),(R (R Z6989 u6 6) u70 70),(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R Z3102 u108 108)⟩,⟨⟨(R u10 Z672 10),Z4380,(R u10 Z672 10),(R u10 Z672 10)⟩,⟨Z1502,(R Z5778 u36 36),Z1502,Z1502⟩,⟨(R u57 Z2499 57),Z7403,(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3260⟩,⟨⟨(R u72 Z814 72),Z4632,(R u72 Z814 72),(R u72 Z814 72)⟩,⟨Z1629,Z6158,Z1629,Z1629⟩,⟨(R u56 Z2660 56),Z7851,(R u56 Z2660 56),(R u56 Z2660 56)⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3837,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1053,Z5104,Z1053,Z1053⟩,⟨Z2011,(R (R Z6922 u6 6) u70 70),Z2011,Z2011⟩,(R u121 Z2935 121)⟩,⟨⟨(R u10 Z472 10),Z4180,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R u91 Z1380 91),Z5441,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2348,(R (R Z7007 u6 6) u70 70),Z2348,Z2348⟩,Z3155⟩,⟨⟨(R (R Z719 u70 70) u74 74),Z4440,(R (R Z719 u70 70) u74 74),(R (R Z719 u70 70) u74 74)⟩,⟨Z1518,Z5992,Z1518,Z1518⟩,⟨Z2563,(R Z7594 u85 85),Z2563,Z2563⟩,Z3294⟩,⟨⟨(R Z878 u85 85),Z4732,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6494,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,(R Z2698 u120 120),Z3574⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3880,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R (R (R Z1142 u70 70) u85 85) u88 88),Z5145,(R (R (R Z1142 u70 70) u85 85) u88 88),(R (R (R Z1142 u70 70) u85 85) u88 88)⟩,⟨(R u44 Z2129 44),(R (R Z6941 u6 6) u70 70),(R u44 Z2129 44),(R u44 Z2129 44)⟩,(R u57 Z2951 57)⟩,⟨⟨(R u91 Z555 91),Z4258,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u27 Z1397 27),Z5508,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2401,(R (R Z7030 u6 6) u70 70),Z2401,Z2401⟩,Z3193⟩,⟨⟨Z755,(R Z4516 u36 36),Z755,Z755⟩,⟨Z1543,(R (R Z6046 u6 6) u70 70),Z1543,Z1543⟩,⟨Z2585,Z7745,Z2585,Z2585⟩,Z3352⟩,⟨⟨Z922,Z4949,Z922,Z922⟩,⟨(R Z1763 u102 102),Z6606,(R Z1763 u102 102),(R Z1763 u102 102)⟩,(R u56 Z2766 56),Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3726,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u91 Z971 91),(R Z5012 u36 36),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1860,(R (R Z6729 u6 6) u70 70),Z1860,Z1860⟩,(R (R Z2855 u103 103) u120 120)⟩,⟨⟨(R Z322 u8 8),Z4088,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u56 (R u24 Z1208 24) 56),Z5289,(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨(R Z2217 u108 108),(R (R (R Z6965 u6 6) u70 70) u85 85),(R Z2217 u108 108),(R Z2217 u108 108)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z621,Z4326,Z621,Z621⟩,⟨Z1469,Z5730,Z1469,Z1469⟩,⟨(R u112 Z2471 112),(R Z7331 u85 85),(R u112 Z2471 112),(R u112 Z2471 112)⟩,Z3233⟩,⟨⟨(R Z800 u48 48),(R Z4580 u36 36),(R Z800 u48 48),(R Z800 u48 48)⟩,⟨(R u91 Z1586 91),(R (R Z6087 u6 6) u70 70),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2639,Z7790,Z2639,Z2639⟩,Z3449⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3773,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨Z1019,Z5086,Z1019,Z1019⟩,⟨(R u101 Z1903 101),(R (R Z6890 u6 6) u70 70),(R u101 Z1903 101),(R u101 Z1903 101)⟩,(R u56 (R u24 Z2877 24) 56)⟩,⟨⟨(R (R u72 (R Z405 u70 70) 72) u88 88),Z4142,(R (R u72 (R Z405 u70 70) 72) u88 88),(R (R u72 (R Z405 u70 70) 72) u88 88)⟩,⟨Z1344,(R Z5377 u36 36),Z1344,Z1344⟩,⟨(R u37 Z2291 37),(R (R Z6993 u6 6) u70 70),(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u57 Z3110 57)⟩,⟨⟨(R u10 Z678 10),Z4398,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨Z1506,(R Z5787 u36 36),Z1506,Z1506⟩,⟨(R u121 Z2523 121),Z7450,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3265⟩,⟨⟨(R u112 (R u72 Z818 72) 112),Z4676,(R u112 (R u72 Z818 72) 112),(R u112 (R u72 Z818 72) 112)⟩,⟨Z1644,Z6319,Z1644,Z1644⟩,Z2676,Z3521⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3859,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1067,Z5115,Z1067,Z1067⟩,⟨Z2086,(R (R Z6927 u6 6) u70 70),Z2086,Z2086⟩,(R u121 Z2939 121)⟩,⟨⟨(R u10 Z481 10),Z4198,(R u10 Z481 10),(R u10 Z481 10)⟩,⟨(R u91 Z1384 91),(R Z5454 u36 36),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2354 u38 38),(R (R Z7012 u6 6) u70 70),(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3174⟩,⟨⟨Z724,Z4460,Z724,Z724⟩,⟨Z1529,Z6014,Z1529,Z1529⟩,⟨Z2570,(R Z7629 u85 85),Z2570,Z2570⟩,(R u112 Z3302 112)⟩,⟨⟨Z898,Z4910,Z898,Z898⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6538,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R u37 Z2710 37),Z3591⟩⟩,⟨⟨⟨(R u72 Z172 72),Z3884,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1148,(R Z5151 u36 36),Z1148,Z1148⟩,⟨(R u10 Z2135 10),(R (R Z6945 u6 6) u70 70),(R u10 Z2135 10),(R u10 Z2135 10)⟩,(R u121 Z2973 121)⟩,⟨⟨Z565,Z4270,Z565,Z565⟩,⟨(R u27 Z1403 27),(R Z5550 u36 36),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R Z2407 u48 48),(R (R Z7034 u6 6) u70 70),(R Z2407 u48 48),(R Z2407 u48 48)⟩,Z3198⟩,⟨⟨Z765,Z4532,Z765,Z765⟩,⟨Z1547,(R (R Z6061 u6 6) u70 70),Z1547,Z1547⟩,⟨Z2589,Z7757,Z2589,Z2589⟩,Z3359⟩,⟨⟨Z927,(R Z4956 u36 36),Z927,Z927⟩,⟨(R Z1788 u36 36),Z6670,(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z2788,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3665,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z932,Z4964,Z932,Z932⟩,⟨(R Z1814 u103 103),(R (R Z6716 u6 6) u70 70),(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R Z2804 u102 102)⟩,⟨⟨(R u72 Z184 72),Z4060,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨Z1193,Z5194,Z1193,Z1193⟩,⟨(R (R Z2166 u74 74) u108 108),(R (R Z6951 u6 6) u70 70),(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,(R u121 Z2978 121)⟩,⟨⟨(R u44 Z583 44),Z4284,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u91 Z1424 91),Z5606,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u112 Z2415 112),(R Z7097 u85 85),(R u112 Z2415 112),(R u112 Z2415 112)⟩,Z3203⟩,⟨⟨Z773,Z4548,Z773,Z773⟩,⟨Z1552,(R (R Z6068 u6 6) u70 70),Z1552,Z1552⟩,⟨Z2594,Z7764,Z2594,Z2594⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3743,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u91 Z982 91),(R Z5063 u36 36),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R Z1869 u108 108),Z6798,(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R u56 Z2862 56)⟩,⟨⟨(R u72 Z334 72),Z4110,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u56 (R u24 Z1219 24) 56),(R Z5330 u36 36),(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,⟨(R u44 Z2227 44),(R (R (R Z6970 u6 6) u70 70) u85 85),(R u44 Z2227 44),(R u44 Z2227 44)⟩,Z3074⟩,⟨⟨Z660,Z4340,Z660,Z660⟩,⟨(R Z1494 u85 85),(R Z5758 u36 36),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u112 (R Z2482 u108 108) 112),Z7372,(R u112 (R Z2482 u108 108) 112),(R u112 (R Z2482 u108 108) 112)⟩,Z3246⟩,⟨⟨Z806,Z4598,Z806,Z806⟩,⟨(R u91 Z1597 91),(R (R Z6094 u6 6) u70 70),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2647,Z7808,Z2647,Z2647⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3784,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1035,(R Z5092 u36 36),Z1035,Z1035⟩,⟨(R u37 Z1962 37),(R (R Z6896 u6 6) u70 70),(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u57 Z2916 57)⟩,⟨⟨(R u65 Z443 65),Z4154,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1356 u74 74),Z5394,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u101 Z2313 101),(R (R Z6999 u6 6) u70 70),(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u121 Z3137 121)⟩,⟨⟨(R u10 Z690 10),Z4422,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨Z1511,(R (R Z5953 u6 6) u70 70),Z1511,Z1511⟩,⟨Z2541,Z7466,Z2541,Z2541⟩,(R u56 Z3273 56)⟩,⟨⟨(R u112 (R u72 Z823 72) 112),Z4690,(R u112 (R u72 Z823 72) 112),(R u112 (R u72 Z823 72) 112)⟩,⟨Z1655,Z6372,Z1655,Z1655⟩,Z2688,Z3550⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3866,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 Z1099 24),Z5125,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R u121 Z2106 121),(R (R Z6932 u6 6) u70 70),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 Z2944 121)⟩,⟨⟨(R u27 Z518 27),(R Z4216 u36 36),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1390 91),(R Z5465 u36 36),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2361,(R (R Z7023 u6 6) u70 70),Z2361,Z2361⟩,Z3181⟩,⟨⟨Z739,(R Z4474 u36 36),Z739,Z739⟩,⟨Z1535,(R (R Z6030 u6 6) u70 70),Z1535,Z1535⟩,⟨Z2578,Z7728,Z2578,Z2578⟩,Z3317⟩,⟨⟨Z910,Z4919,Z910,Z910⟩,⟨(R Z1737 u38 38),Z6560,(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R u101 Z2732 101),Z3616⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3690,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z936,Z4980,Z936,Z936⟩,⟨Z1847,(R (R Z6721 u6 6) u70 70),Z1847,Z1847⟩,(R u56 Z2813 56)⟩,⟨⟨Z191,Z4074,Z191,Z191⟩,⟨(R (R Z1197 u85 85) u88 88),(R Z5212 u36 36),(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨Z2170,(R (R Z6956 u6 6) u70 70),Z2170,Z2170⟩,(R u121 Z2982 121)⟩,⟨⟨(R Z612 u74 74),Z4304,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u91 Z1428 91),(R Z5671 u36 36),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2424,Z7142,Z2424,Z2424⟩,Z3207⟩,⟨⟨Z777,(R Z4558 u36 36),Z777,Z777⟩,⟨(R u27 Z1565 27),(R (R Z6072 u6 6) u70 70),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2621,Z7772,Z2621,Z2621⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3749,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u24 Z996 24),Z5074,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R u37 Z1881 37),Z6859,(R u37 Z1881 37),(R u37 Z1881 37)⟩,(R u56 (R u24 Z2868 24) 56)⟩,⟨⟨(R u72 Z388 72),Z4120,(R u72 Z388 72),(R u72 Z388 72)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5364,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R (R u44 (R Z2245 u36 36) 44) u48 48),(R (R Z6986 u6 6) u70 70),(R (R u44 (R Z2245 u36 36) 44) u48 48),(R (R u44 (R Z2245 u36 36) 44) u48 48)⟩,(R Z3099 u108 108)⟩,⟨⟨Z669,Z4364,Z669,Z669⟩,⟨(R Z1499 u85 85),(R Z5767 u36 36),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u112 (R Z2487 u108 108) 112),Z7389,(R u112 (R Z2487 u108 108) 112),(R u112 (R Z2487 u108 108) 112)⟩,Z3257⟩,⟨⟨(R u112 Z810 112),Z4616,(R u112 Z810 112),(R u112 Z810 112)⟩,⟨(R u24 Z1621 24),Z6130,(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨(R u56 Z2654 56),Z7814,(R u56 Z2654 56),(R u56 Z2654 56)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3829,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1039,Z5097,Z1039,Z1039⟩,⟨(R u37 Z1972 37),(R (R Z6900 u6 6) u70 70),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u121 Z2932 121)⟩,⟨⟨(R u10 Z462 10),Z4166,(R u10 Z462 10),(R u10 Z462 10)⟩,⟨(R u27 Z1377 27),(R Z5421 u36 36),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u101 Z2322 101),(R (R Z7004 u6 6) u70 70),(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u121 Z3144 121)⟩,⟨⟨Z707,(R Z4430 u36 36),Z707,Z707⟩,⟨Z1515,Z5958,Z1515,Z1515⟩,⟨Z2560,Z7540,Z2560,Z2560⟩,(R u56 Z3282 56)⟩,⟨⟨(R u1 Z849 1),Z4722,(R u1 Z849 1),(R u1 Z849 1)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z6412 u85 85),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,(R Z2695 u120 120),Z3568⟩⟩,⟨⟨⟨Z139,Z3875,Z139,Z139⟩,⟨(R u24 Z1108 24),(R Z5138 u36 36),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u44 Z2118 44),(R (R Z6937 u6 6) u70 70),(R u44 Z2118 44),(R u44 Z2118 44)⟩,(R u57 Z2948 57)⟩,⟨⟨(R u91 Z548 91),Z4253,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1394,Z5485,Z1394,Z1394⟩,⟨Z2374,(R (R Z7027 u6 6) u70 70),Z2374,Z2374⟩,Z3187⟩,⟨⟨Z752,Z4506,Z752,Z752⟩,⟨Z1540,(R (R Z6040 u6 6) u70 70),Z1540,Z1540⟩,⟨Z2582,Z7740,Z2582,Z2582⟩,Z3339⟩,⟨⟨Z918,(R Z4942 u36 36),Z918,Z918⟩,⟨(R Z1760 u102 102),Z6570,(R Z1760 u102 102),(R Z1760 u102 102)⟩,(R Z2748 u85 85),Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3696,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u91 Z964 91),Z5004,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1854,(R (R Z6726 u6 6) u70 70),Z1854,Z1854⟩,Z2847⟩,⟨⟨(R u101 (R u65 Z233 65) 101),(R Z4082 u36 36),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u24 Z1203 24),(R Z5276 u36 36),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2209,(R (R (R Z6961 u6 6) u70 70) u85 85),Z2209,Z2209⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R Z616 u108 108),Z4316,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1447,Z5717,Z1447,Z1447⟩,⟨(R u112 Z2465 112),Z7171,(R u112 Z2465 112),(R u112 Z2465 112)⟩,Z3211⟩,⟨⟨Z789,(R Z4570 u36 36),Z789,Z789⟩,⟨(R u91 Z1580 91),(R (R Z6084 u6 6) u70 70),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2630,Z7784,Z2630,Z2630⟩,Z3443⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3756,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨(R u24 Z1008 24),(R Z5078 u36 36),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u101 Z1899 101),(R (R Z6886 u6 6) u70 70),(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u56 Z2873 56)⟩,⟨⟨(R (R u72 (R Z402 u70 70) 72) u88 88),Z4132,(R (R u72 (R Z402 u70 70) 72) u88 88),(R (R u72 (R Z402 u70 70) 72) u88 88)⟩,⟨Z1307,(R Z5373 u36 36),Z1307,Z1307⟩,⟨(R u37 Z2281 37),(R (R Z6990 u6 6) u70 70),(R u37 Z2281 37),(R u37 Z2281 37)⟩,(R Z3103 u108 108)⟩,⟨⟨Z674,(R Z4382 u36 36),Z674,Z674⟩,⟨Z1503,(R Z5780 u36 36),Z1503,Z1503⟩,⟨Z2511,Z7434,Z2511,Z2511⟩,Z3262⟩,⟨⟨Z815,Z4640,Z815,Z815⟩,⟨Z1635,Z6262,Z1635,Z1635⟩,Z2662,Z3512⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3841,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1063,Z5106,Z1063,Z1063⟩,⟨(R (R (R (R Z2033 u8 8) u36 36) u38 38) u48 48),(R (R Z6923 u6 6) u70 70),(R (R (R (R Z2033 u8 8) u36 36) u38 38) u48 48),(R (R (R (R Z2033 u8 8) u36 36) u38 38) u48 48)⟩,(R u121 Z2936 121)⟩,⟨⟨(R u10 Z475 10),Z4182,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u91 Z1381 91),Z5443,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R (R Z2350 u38 38) u48 48),(R (R Z7008 u6 6) u70 70),(R (R Z2350 u38 38) u48 48),(R (R Z2350 u38 38) u48 48)⟩,Z3158⟩,⟨⟨(R Z721 u70 70),Z4446,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨Z1519,Z5994,Z1519,Z1519⟩,⟨Z2564,(R Z7595 u85 85),Z2564,Z2564⟩,(R u112 Z3296 112)⟩,⟨⟨Z883,Z4904,Z883,Z883⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6496,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,(R Z2699 u120 120),Z3575⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3881,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R (R Z1143 u85 85) u88 88),Z5146,(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,⟨(R u44 (R u10 Z2130 10) 44),(R (R Z6942 u6 6) u70 70),(R u44 (R u10 Z2130 10) 44),(R u44 (R u10 Z2130 10) 44)⟩,(R u57 Z2953 57)⟩,⟨⟨(R u91 Z557 91),Z4260,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1398 27),(R Z5532 u36 36),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2403 u48 48),(R (R Z7031 u6 6) u70 70),(R Z2403 u48 48),(R Z2403 u48 48)⟩,Z3194⟩,⟨⟨Z758,Z4520,Z758,Z758⟩,⟨Z1544,(R (R (R Z6050 u6 6) u70 70) u85 85),Z1544,Z1544⟩,⟨Z2586,Z7746,Z2586,Z2586⟩,Z3353⟩,⟨⟨Z924,Z4952,Z924,Z924⟩,⟨Z1765,Z6610,Z1765,Z1765⟩,(R u56 Z2768 56),Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3727,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u91 Z973 91),(R Z5015 u36 36),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1863,(R (R Z6730 u6 6) u70 70),Z1863,Z1863⟩,(R (R Z2856 u103 103) u120 120)⟩,⟨⟨(R Z323 u8 8),Z4092,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u56 (R u24 Z1210 24) 56),Z5314,(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨(R Z2219 u108 108),(R (R (R Z6966 u6 6) u70 70) u85 85),(R Z2219 u108 108),(R Z2219 u108 108)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z640,Z4328,Z640,Z640⟩,⟨Z1470,Z5731,Z1470,Z1470⟩,⟨(R u112 Z2475 112),Z7343,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3234⟩,⟨⟨(R (R Z801 u8 8) u48 48),(R Z4582 u36 36),(R (R Z801 u8 8) u48 48),(R (R Z801 u8 8) u48 48)⟩,⟨(R u91 Z1590 91),(R (R Z6088 u6 6) u70 70),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2641,Z7792,Z2641,Z2641⟩,Z3456⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z3775,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,⟨Z1025,Z5088,Z1025,Z1025⟩,⟨(R (R (R u101 Z1904 101) u102 102) u103 103),(R (R Z6891 u6 6) u70 70),(R (R (R u101 Z1904 101) u102 102) u103 103),(R (R (R u101 Z1904 101) u102 102) u103 103)⟩,(R u56 (R u24 Z2878 24) 56)⟩,⟨⟨Z406,Z4146,Z406,Z406⟩,⟨Z1348,(R Z5379 u36 36),Z1348,Z1348⟩,⟨(R u101 Z2304 101),(R (R Z6995 u6 6) u70 70),(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R u57 Z3112 57)⟩,⟨⟨Z681,Z4404,Z681,Z681⟩,⟨Z1507,(R Z5788 u36 36),Z1507,Z1507⟩,⟨(R u121 Z2525 121),Z7453,(R u121 Z2525 121),(R u121 Z2525 121)⟩,(R u56 Z3266 56)⟩,⟨⟨(R u112 Z819 112),Z4682,(R u112 Z819 112),(R u112 Z819 112)⟩,⟨Z1648,Z6346,Z1648,Z1648⟩,Z2677,Z3522⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3860,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1068,Z5116,Z1068,Z1068⟩,⟨(R u121 Z2093 121),(R (R Z6928 u6 6) u70 70),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z2940 121)⟩,⟨⟨(R u10 Z482 10),Z4204,(R u10 Z482 10),(R u10 Z482 10)⟩,⟨(R u91 Z1385 91),Z5455,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R (R Z2355 u38 38) u48 48),(R (R Z7013 u6 6) u70 70),(R (R Z2355 u38 38) u48 48),(R (R Z2355 u38 38) u48 48)⟩,Z3177⟩,⟨⟨Z726,Z4464,Z726,Z726⟩,⟨Z1531,Z6016,Z1531,Z1531⟩,⟨Z2571,Z7691,Z2571,Z2571⟩,Z3303⟩,⟨⟨Z901,(R Z4911 u36 36),Z901,Z901⟩,⟨Z1712,Z6546,Z1712,Z1712⟩,(R u37 Z2716 37),Z3595⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3886,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R u24 Z1151 24),(R Z5152 u36 36),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z2148,(R (R (R Z6946 u6 6) u70 70) u85 85),Z2148,Z2148⟩,(R u121 Z2974 121)⟩,⟨⟨(R u44 Z572 44),Z4272,(R u44 Z572 44),(R u44 Z572 44)⟩,⟨(R u27 Z1404 27),Z5587,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u112 Z2409 112),(R (R Z7035 u6 6) u70 70),(R u112 Z2409 112),(R u112 Z2409 112)⟩,Z3199⟩,⟨⟨Z768,Z4536,Z768,Z768⟩,⟨Z1548,(R (R Z6062 u6 6) u70 70),Z1548,Z1548⟩,⟨Z2590,Z7760,Z2590,Z2590⟩,Z3382⟩,⟨⟨Z928,Z4957,Z928,Z928⟩,⟨Z1799,Z6698,Z1799,Z1799⟩,Z2797,Z3647⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29429 ok29429)
